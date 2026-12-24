//! `crate_classes`: every crate of the workspace is in exactly one class.
//!
//! A workspace that mixes verified and plain Rust has four kinds of crate, and which one a crate is decides what may
//! be believed about its code:
//!
//! * **verified**: Verus checks it. Read from the manifest (`[package.metadata.verus] verify = true`), so it is
//!   written once, and a new verified crate is in the class from its first commit;
//! * **proposer** (`proposer`, globs of crate directories): plain Rust whose output is data a verified check judges;
//! * **trusted** (`trusted`, globs of crate directories): plain Rust that is taken on trust;
//! * **shell** (`shell`, globs of crate directories): plain Rust that runs outside what is claimed (a server's front, a
//!   tool, a test harness).
//!
//! A trusted crate may hold verified files too: name it in `trusted_verified` (exact directories), and its class stays
//! trusted although its manifest says `verify = true`.
//!
//! Findings: a crate in no class, a crate in two, and an entry that decides nothing (a glob that matches no crate, a
//! `trusted_verified` directory that is not both). Every crate of the workspace is judged: `include`, `exclude` and
//! `tests` do not narrow it, so no crate is left out unsaid.
//!
//! ```toml
//! [ast.rules.crate-classes]
//! kind = "crate_classes"
//! proposer = ["models/*"]
//! trusted = ["tcb/*"]
//! shell = ["server"]
//! trusted_verified = ["tcb/records"]
//! ```

use crate::diag::Diagnostic;
use crate::registry::{AstRule, Scope, params};
use crate::workspace::{CrateInfo, WorkspaceCtx, globset};
use anyhow::{Result, anyhow};
use globset::GlobSet;
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "crate_classes";
/// One-line summary.
pub const SUMMARY: &str = "every crate is verified, a proposer, trusted or shell (exactly one)";

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default)]
    proposer: Vec<String>,
    #[serde(default)]
    trusted: Vec<String>,
    #[serde(default)]
    shell: Vec<String>,
    #[serde(default)]
    trusted_verified: Vec<String>,
    help: Option<String>,
}

struct Rule {
    p: Params,
    proposer: GlobSet,
    trusted: GlobSet,
    shell: GlobSet,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, or a bad glob.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    Ok(Box::new(build(t)?))
}

fn build(t: &toml::Table) -> Result<Rule> {
    let p: Params = params(ID, t)?;
    let proposer = globset(&p.proposer).map_err(|e| anyhow!("rule `{ID}`: proposer: {e}"))?;
    let trusted = globset(&p.trusted).map_err(|e| anyhow!("rule `{ID}`: trusted: {e}"))?;
    let shell = globset(&p.shell).map_err(|e| anyhow!("rule `{ID}`: shell: {e}"))?;
    Ok(Rule {
        p,
        proposer,
        trusted,
        shell,
    })
}

/// The classes a config file gives, for a rule that judges by class: the file's one instance of this rule.
pub(crate) struct Classes(Rule);

impl Classes {
    /// The names a crate's class can have.
    pub const ALL: [&'static str; 4] = ["verified", "proposer", "trusted", "shell"];

    /// Read `file` (workspace-relative).
    pub fn read(ctx: &WorkspaceCtx<'_>, file: &str) -> Result<Self> {
        let text = ctx
            .read(file)
            .ok_or_else(|| anyhow!("`{file}` cannot be read"))?;
        let doc: toml::Table = toml::from_str(&text).map_err(|e| anyhow!("`{file}`: {e}"))?;
        let rules = doc
            .get("ast")
            .and_then(|a| a.get("rules")?.as_table())
            .into_iter()
            .flatten();
        let mut found = rules.filter(|(id, t)| {
            let kind = t.get("kind").and_then(toml::Value::as_str);
            kind.unwrap_or(id) == ID
        });
        let (Some((_, t)), None) = (found.next(), found.next()) else {
            return Err(anyhow!("`{file}` holds no single instance of rule `{ID}`"));
        };
        // Only the lists: the other keys are the runner's.
        let lists = ["proposer", "trusted", "shell", "trusted_verified"];
        let own = t.as_table().into_iter().flatten();
        let own: toml::Table = own
            .filter(|(k, _)| lists.contains(&k.as_str()))
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        Ok(Self(build(&own)?))
    }

    /// The one class of `c`; `None` when it is in none or in several.
    pub fn of(&self, c: &CrateInfo) -> Option<&'static str> {
        let [one] = self.0.classes(c)[..] else {
            return None;
        };
        Self::ALL.into_iter().find(|n| one.starts_with(n))
    }
}

impl Rule {
    /// The classes `c` is in, as the config and its manifest say.
    fn classes(&self, c: &CrateInfo) -> Vec<&'static str> {
        let trusted = self.trusted.is_match(&c.dir);
        let mut out = Vec::new();
        if c.verified && !(trusted && self.p.trusted_verified.contains(&c.dir)) {
            out.push("verified (its manifest sets verify = true)");
        }
        if self.proposer.is_match(&c.dir) {
            out.push("proposer");
        }
        if trusted {
            out.push("trusted");
        }
        if self.shell.is_match(&c.dir) {
            out.push("shell");
        }
        out
    }

    /// One finding per config entry that decides nothing.
    fn stale(&self, crates: &[CrateInfo], out: &mut Vec<Diagnostic>) {
        for (key, set, globs) in [
            ("proposer", &self.proposer, &self.p.proposer),
            ("trusted", &self.trusted, &self.p.trusted),
            ("shell", &self.shell, &self.p.shell),
        ] {
            let mut live = vec![false; globs.len()];
            for i in crates.iter().flat_map(|c| set.matches(&c.dir)) {
                live[i] = true;
            }
            for (g, _) in globs.iter().zip(live).filter(|(_, live)| !live) {
                out.push(
                    Diagnostic::workspace(format!("{key} entry `{g}`: matches no crate"))
                        .help("delete the entry, or correct the directory"),
                );
            }
        }
        for d in &self.p.trusted_verified {
            let live = crates
                .iter()
                .any(|c| c.dir == *d && c.verified && self.trusted.is_match(d));
            if !live {
                out.push(
                    Diagnostic::workspace(format!(
                        "trusted_verified entry `{d}`: not a crate that is both in `trusted` and verified by its manifest"
                    ))
                    .help("delete the entry, or correct the directory"),
                );
            }
        }
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn scope(&self) -> Scope {
        Scope::Workspace
    }

    fn check_workspace(&self, ctx: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        for c in ctx.crates() {
            let classes = self.classes(c);
            let wrong = match classes.len() {
                0 => "in no class (verified, proposer, trusted or shell)".to_string(),
                1 => continue,
                _ => format!("in {} classes: {}", classes.len(), classes.join(", ")),
            };
            out.push(
                Diagnostic::workspace(format!("{}: crate `{}` is {wrong}", c.dir, c.name)).help(
                    self.p.help.clone().unwrap_or_else(|| {
                        "give the crate exactly one: verify = true in its manifest, or one entry in `proposer`, \
                         `trusted` or `shell` (a trusted crate with verified files also goes in `trusted_verified`)"
                            .into()
                    }),
                ),
            );
        }
        self.stale(ctx.crates(), out);
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const CFG: &str = "proposer = [\"models/*\"]\ntrusted = [\"tcb/*\"]\nshell = [\"server\"]\ntrusted_verified = [\"tcb/records\"]\n";
    const VERIFY: &str = "[package]\nname = \"v\"\n[package.metadata.verus]\nverify = true\n";
    const PLAIN: &str = "[package]\nname = \"p\"\n";

    const GOOD: [(&str, &str); 5] = [
        ("engine/Cargo.toml", VERIFY),
        ("models/lm/Cargo.toml", PLAIN),
        ("server/Cargo.toml", PLAIN),
        ("tcb/ffi/Cargo.toml", PLAIN),
        ("tcb/records/Cargo.toml", VERIFY),
    ];

    fn run(cfg: &str, files: &[(&str, &str)]) -> Vec<String> {
        check_snippet("crate_classes", cfg, files)
            .unwrap()
            .into_iter()
            .map(|d| d.message)
            .collect()
    }

    #[test]
    fn one_class_each_passes() {
        assert_eq!(run(CFG, &GOOD), Vec::<String>::new());
    }

    #[test]
    fn a_crate_with_no_class_is_named() {
        let files = [&GOOD[..], &[("tools/new/Cargo.toml", PLAIN)]].concat();
        assert_eq!(
            run(CFG, &files),
            ["tools/new: crate `p` is in no class (verified, proposer, trusted or shell)"]
        );
    }

    #[test]
    fn a_crate_in_two_classes_is_named() {
        let files = [
            &GOOD[..],
            &[
                ("models/checked/Cargo.toml", VERIFY),
                ("tcb/checked/Cargo.toml", VERIFY),
            ],
        ]
        .concat();
        let d = run(CFG, &files);
        assert_eq!(d.len(), 2, "{d:#?}");
        assert!(d[0].starts_with("models/checked: crate `v` is in 2 classes: verified"));
        assert!(d[0].ends_with(", proposer"), "{d:#?}");
        assert!(d[1].starts_with("tcb/checked: crate `v` is in 2 classes: verified"));
        let both = CFG.replace("\"tcb/*\"", "\"tcb/*\", \"models/lm\"");
        assert_eq!(
            run(&both, &GOOD),
            ["models/lm: crate `p` is in 2 classes: proposer, trusted"]
        );
        let both = CFG.replace("\"server\"", "\"server\", \"tcb/ffi\"");
        assert_eq!(
            run(&both, &GOOD),
            ["tcb/ffi: crate `p` is in 2 classes: trusted, shell"]
        );
    }

    #[test]
    fn an_entry_that_decides_nothing_is_named() {
        let cfg = CFG
            .replace("\"models/*\"", "\"models/*\", \"gone/*\"")
            .replace("\"server\"", "\"server\", \"old-server\"")
            .replace("\"tcb/records\"", "\"tcb/records\", \"tcb/ffi\"");
        let d = run(&cfg, &GOOD);
        assert_eq!(d.len(), 3, "{d:#?}");
        assert!(d.contains(&"shell entry `old-server`: matches no crate".to_string()));
        assert!(d.contains(&"proposer entry `gone/*`: matches no crate".to_string()));
        assert!(
            d.iter()
                .any(|m| m.starts_with("trusted_verified entry `tcb/ffi`: not a crate")),
            "{d:#?}"
        );
    }
}
