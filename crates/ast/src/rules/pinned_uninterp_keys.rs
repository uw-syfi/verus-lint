//! `pinned_uninterp_keys`: every integer key of an uninterpreted function that trusted code pins
//! names where it comes from.
//!
//! An `uninterp spec fn` is one function for the whole program: two calls with equal arguments
//! are equal. When a trusted declaration pins it to a value (`ensures sent(comm, step) == bytes`),
//! each integer argument is a key. A key the caller chooses, or one that repeats (two
//! communicators given one number, two runtimes issuing one registry id), lets a proof carry a
//! fact pinned for one key holder over to the other. This rule makes each key's origin explicit
//! in a ledger and refuses a caller-chosen one.
//!
//! * The uninterpreted functions read are those in the instance's files (`include`/`exclude`),
//!   outside test code: `uninterp`, or a `spec fn` with `external_body` ([`crate::unseen`]). One is integer-keyed when a parameter's type is in `int_types` (default
//!   the primitive integers and `nat`/`int`).
//! * A trusted declaration is a function, anywhere in the workspace outside test code, carrying
//!   one of `attributes` (default `verifier::external_body`), an `axiom fn`, or a trait method
//!   without a body (its `ensures` binds every implementation, the trusted ones too), whatever its
//!   mode (an `external_body` proof fn pins as an exec one does). It pins each integer-keyed
//!   function its `ensures` calls, with or without a turbofish (`named::<T>(comm, rank)`).
//! * Each pinned function needs exactly one key note in a `ledger` file (or directory of `.md`
//!   files), one line naming its parameters in order and, for every integer parameter, one
//!   origin: `minted by` an item (issued once per process and never reused; the item's last path
//!   segment must name a function of the workspace), `content` (the value itself is what is
//!   keyed), `index` (a position inside the keys before it), or `caller-chosen (open: ..)` (a
//!   known defect whose fix the note names, so it stays visible; without `(open: ..)` it is a
//!   finding). For example:
//!
//!   ```text
//!   Key `name(p1, p2)`: p1 minted by `Item`; p2 index.
//!   ```
//! * Findings: a pinned function without a note, two notes for one function, a note naming other
//!   parameters, an integer parameter with no or an unknown origin, `caller-chosen` without
//!   `(open: ..)`, `minted by` naming no function, and a note for a function nothing trusted pins.
//!
//! ```toml
//! [ast.rules.uninterp-keys]
//! kind = "pinned_uninterp_keys"
//! include = ["core/**"]
//! ledger = "tcb/TRUSTED.d"
//! ```

use crate::diag::Diagnostic;
use crate::ledger::logical_lines;
use crate::parse::{FnInfo, ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, Scope, params};
use crate::unseen;
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, anyhow};
use regex::Regex;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};

/// Rule id.
pub const ID: &str = "pinned_uninterp_keys";
/// One-line summary.
pub const SUMMARY: &str = "each integer key of an uninterpreted function trusted code pins has a ledger note naming its origin; a caller-chosen key is refused";

fn default_attrs() -> Vec<String> {
    vec!["verifier::external_body".into()]
}

fn default_ints() -> Vec<String> {
    [
        "nat", "int", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64",
        "i128", "isize",
    ]
    .iter()
    .map(|s| (*s).to_string())
    .collect()
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    ledger: String,
    #[serde(default = "default_attrs")]
    attributes: Vec<String>,
    #[serde(default = "default_ints")]
    int_types: Vec<String>,
}

struct Rule {
    p: Params,
    note: Regex,
    clause: Regex,
    minted: Regex,
    open: Regex,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    let re = |s: &str| Regex::new(s).map_err(|e| anyhow!("rule `{ID}`: {e}"));
    Ok(Box::new(Rule {
        p,
        note: re(r"^\s*(?:[-*]\s+)?Key\s+`(\w+)\(([^)]*)\)`\s*:\s*(.*)$")?,
        clause: re(r"^(\w+)\s+(.*)$")?,
        minted: re(r"^minted by `([\w:]+)`")?,
        open: re(r"\(open:[^)]+\)")?,
    }))
}

/// Each identifier in `toks` called: followed by `(`, or by a turbofish `::<..>` and then `(`.
fn called(toks: &[Tok]) -> BTreeSet<&str> {
    (0..toks.len())
        .filter(|&i| toks[i].kind == TokKind::Ident)
        .filter(|&i| {
            toks.get(after_turbofish(toks, i + 1))
                .is_some_and(|t| t.text == "(")
        })
        .map(|i| toks[i].text.as_str())
        .collect()
}

/// The index after a turbofish `::<..>` starting at `i` (angle brackets matched, nested ones
/// included), or `i` when none starts there.
fn after_turbofish(toks: &[Tok], i: usize) -> usize {
    let is = |k: usize, s: &str| toks.get(k).is_some_and(|t| t.text == s);
    if !(is(i, ":") && is(i + 1, ":") && is(i + 2, "<")) {
        return i;
    }
    let mut depth = 0usize;
    for (k, t) in toks.iter().enumerate().skip(i + 2) {
        match t.text.as_str() {
            "<" => depth += 1,
            ">" => {
                depth -= 1;
                if depth == 0 {
                    return k + 1;
                }
            }
            "(" | ")" | "{" | "}" | ";" => return i,
            _ => {}
        }
    }
    i
}

struct Note {
    path: String,
    line: u32,
    params: Vec<String>,
    rest: String,
}

impl Rule {
    fn trusted(&self, f: &FnInfo) -> bool {
        f.axiom
            || (f.in_trait && !f.has_body)
            || f.attrs.iter().any(|a| self.p.attributes.contains(a))
    }

    fn notes(&self, ctx: &WorkspaceCtx<'_>) -> BTreeMap<String, Vec<Note>> {
        let mut out: BTreeMap<String, Vec<Note>> = BTreeMap::new();
        let Some(ledger) = ctx.ledger(&self.p.ledger) else {
            return out;
        };
        for f in &ledger.files {
            for (line, text) in logical_lines(&f.text) {
                if let Some(c) = self.note.captures(&text) {
                    out.entry(c[1].to_string()).or_default().push(Note {
                        path: f.path.clone(),
                        line,
                        params: c[2]
                            .split(',')
                            .map(str::trim)
                            .filter(|s| !s.is_empty())
                            .map(String::from)
                            .collect(),
                        rest: c[3].trim().trim_end_matches('.').to_string(),
                    });
                }
            }
        }
        out
    }

    fn origins(&self, rest: &str) -> BTreeMap<String, String> {
        rest.split(';')
            .filter_map(|part| {
                let c = self.clause.captures(part.trim())?;
                Some((c[1].to_string(), c[2].trim().to_string()))
            })
            .collect()
    }

    fn check_origin(
        &self,
        name: &str,
        p: &str,
        origin: Option<&String>,
        fns: &BTreeSet<String>,
    ) -> Option<String> {
        let Some(o) = origin else {
            return Some(format!(
                "key `{p}` of `{name}` names no origin (one of: minted by `Item`, content, index, caller-chosen (open: ..))"
            ));
        };
        if o.starts_with("content") || o.starts_with("index") {
            return None;
        }
        if o.starts_with("caller-chosen") {
            return (!self.open.is_match(o)).then(|| {
                format!(
                    "key `{p}` of `{name}` is caller-chosen: two callers can give it one value, so a fact pinned for one is derivable for the other"
                )
            });
        }
        if let Some(c) = self.minted.captures(o) {
            let last = c[1].rsplit("::").next().unwrap_or_default();
            return (!fns.contains(last)).then(|| {
                format!("key `{p}` of `{name}` is `minted by `{}``, which names no function of the workspace", &c[1])
            });
        }
        Some(format!(
            "key `{p}` of `{name}` has origin `{o}`, not one of: minted by `Item`, content, index, caller-chosen (open: ..)"
        ))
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
        let ints: BTreeSet<&str> = self.p.int_types.iter().map(String::as_str).collect();
        let keyed = keyed(ctx, &ints);
        let (pinned, fns) = self.pinned(ctx, &keyed);
        let notes = self.notes(ctx);
        for (name, site) in &pinned {
            self.check_one(name, keyed[name], site, notes.get(*name), &ints, &fns, out);
        }
        for (name, mine) in &notes {
            if pinned.contains_key(name.as_str()) {
                continue;
            }
            let why = if keyed.contains_key(name.as_str()) {
                "no trusted declaration pins it"
            } else {
                "it is no integer-keyed uninterpreted function"
            };
            out.push(Diagnostic::at(
                &mine[0].path,
                mine[0].line,
                0,
                format!("stale key note for `{name}`: {why}"),
            ));
        }
    }
}

/// The integer-keyed uninterpreted functions of the instance's files: name -> (file, fn).
fn keyed<'a>(
    ctx: &WorkspaceCtx<'a>,
    ints: &BTreeSet<&str>,
) -> BTreeMap<&'a str, (&'a ParsedFile, &'a FnInfo)> {
    let mut keyed = BTreeMap::new();
    for f in ctx.files() {
        let names: BTreeSet<(u32, u32)> = unseen::sites(f)
            .iter()
            .map(|s| (f.tokens[s.name].line, f.tokens[s.name].col))
            .collect();
        // `col` is the column of the name; the name stands on the line of `fn`, as rustfmt has it, or on a later one.
        let is_unseen = |x: &FnInfo| {
            names
                .iter()
                .any(|(line, col)| *col == x.col && (x.line..=x.end_line).contains(line))
        };
        for func in f
            .fns
            .iter()
            .filter(|x| is_unseen(x) && !f.is_test_line(x.line))
        {
            if func.params.iter().any(|p| ints.contains(p.ty.as_str())) {
                keyed.entry(func.name.as_str()).or_insert((f, func));
            }
        }
    }
    keyed
}

/// A trusted pinning site: file, line, function.
type Site = (String, u32, String);

impl Rule {
    /// Each keyed function's first trusted pinning site over the whole workspace, and every
    /// function name of the workspace.
    fn pinned<'k>(
        &self,
        ctx: &WorkspaceCtx<'_>,
        keyed: &BTreeMap<&'k str, (&ParsedFile, &FnInfo)>,
    ) -> (BTreeMap<&'k str, Site>, BTreeSet<String>) {
        let mut pinned = BTreeMap::new();
        let mut fns = BTreeSet::new();
        for f in &ctx.ws.files {
            for func in &f.fns {
                fns.insert(func.name.clone());
                if f.is_test_line(func.line) || !self.trusted(func) {
                    continue;
                }
                for n in called(&func.ensures) {
                    if let Some((k, _)) = keyed.get_key_value(n) {
                        pinned
                            .entry(*k)
                            .or_insert_with(|| (f.path.clone(), func.line, func.name.clone()));
                    }
                }
            }
        }
        (pinned, fns)
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "one argument per fact the check reads"
    )]
    fn check_one(
        &self,
        name: &str,
        (file, func): (&ParsedFile, &FnInfo),
        (site_file, site_line, site_fn): &Site,
        notes: Option<&Vec<Note>>,
        ints: &BTreeSet<&str>,
        fns: &BTreeSet<String>,
        out: &mut Vec<Diagnostic>,
    ) {
        let want: Vec<String> = func
            .params
            .iter()
            .map(|p| p.name.clone().unwrap_or_else(|| "_".into()))
            .collect();
        let Some(mine) = notes else {
            out.push(
                Diagnostic::at(
                    &file.path,
                    func.line,
                    func.col,
                    format!(
                        "uninterpreted `{name}` is pinned by trusted `{site_fn}` ({site_file}:{site_line}) and keyed by integers, but {} has no key note for it",
                        self.p.ledger
                    ),
                )
                .help(format!(
                    "add `Key `{name}({})`: ..` to the row that pins it, naming each integer key's origin",
                    want.join(", ")
                )),
            );
            return;
        };
        if mine.len() > 1 {
            out.push(Diagnostic::at(
                &mine[1].path,
                mine[1].line,
                0,
                format!(
                    "`{name}` has {} key notes (first at {}:{}): keep one",
                    mine.len(),
                    mine[0].path,
                    mine[0].line
                ),
            ));
        }
        let n = &mine[0];
        if n.params != want {
            out.push(Diagnostic::at(
                &n.path,
                n.line,
                0,
                format!(
                    "the key note of `{name}` names ({}), its parameters are ({})",
                    n.params.join(", "),
                    want.join(", ")
                ),
            ));
            return;
        }
        let og = self.origins(&n.rest);
        for p in func.params.iter().filter(|p| ints.contains(p.ty.as_str())) {
            let pn = p.name.clone().unwrap_or_else(|| "_".into());
            if let Some(msg) = self.check_origin(name, &pn, og.get(&pn), fns) {
                out.push(Diagnostic::at(&n.path, n.line, 0, msg).help(
                    "key it by a minted identity, or name the open fix: `caller-chosen (open: owner, date)`",
                ));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const INST: &str = "include = [\"core/**\"]\nledger = \"tcb/TRUSTED.d\"";
    const SPEC: &str = "verus! {\npub uninterp spec fn sent(comm: nat, step: nat) -> Seq<u8>;\npub uninterp spec fn blob(b: Seq<u8>) -> nat;\n}\n";
    const TRUSTED: &str = "verus! {\n#[verifier::external_body]\npub fn send(comm: u64, step: u64, b: &[u8]) -> (r: bool)\n    ensures r ==> sent(comm as nat, step as nat) == b@,\n{ true }\npub fn open_comm() -> u64 { 7 }\n}\n";
    const ROW: &str = "| Row | File |\n| --- | --- |\n| `send` | `core/x/src/lib.rs` |\n";

    fn run(note: &str, trusted: &str) -> Vec<String> {
        let row = format!("{ROW}\n{note}\n");
        check_snippet(
            "pinned_uninterp_keys",
            INST,
            &[
                ("core/spec/src/lib.rs", SPEC),
                ("core/x/src/lib.rs", trusted),
                ("tcb/TRUSTED.d/send.md", &row),
            ],
        )
        .unwrap()
        .into_iter()
        .map(|d| d.message)
        .collect()
    }

    #[test]
    fn an_external_body_spec_fn_is_keyed_as_an_uninterp_one_is() {
        let spec = "verus! {\n#[verifier::external_body]\npub closed spec fn sent(comm: nat, step: nat) -> Seq<u8> {\n    arbitrary()\n}\n}\n";
        let run = |row: &str| {
            check_snippet(
                "pinned_uninterp_keys",
                INST,
                &[
                    ("core/spec/src/lib.rs", spec),
                    ("core/x/src/lib.rs", TRUSTED),
                    ("tcb/TRUSTED.d/send.md", row),
                ],
            )
            .unwrap()
        };
        let d = run(ROW);
        assert!(
            d.len() == 1
                && d[0]
                    .message
                    .contains("uninterpreted `sent` is pinned by trusted `send`"),
            "{d:#?}"
        );
        let note = "Key `sent(comm, step)`: comm minted by `open_comm`; step index.";
        let noted = run(&format!("{ROW}\n{note}\n"));
        assert_eq!(noted.len(), 0, "{noted:#?}");
    }

    #[test]
    fn an_external_body_proof_fn_pins_with_or_without_a_turbofish() {
        let spec = "verus! {\npub uninterp spec fn named<T>(comm: nat, rank: nat) -> T;\n\
                    pub uninterp spec fn acked(comm: nat, rank: nat) -> bool;\n}\n";
        let trusted = "verus! {\npub tracked struct Tok { ghost comm: nat, ghost rank: nat }\nimpl Tok {\n\
            #[verifier::external_body]\n    pub proof fn name<T>(tracked self, v: T)\n        ensures named::<T>(self.comm, self.rank) == v,\n    {}\n\
            #[verifier::external_body]\n    pub proof fn ack(tracked self)\n        ensures acked(self.comm, self.rank),\n    {}\n}\n}\n";
        let d: Vec<String> = check_snippet(
            "pinned_uninterp_keys",
            INST,
            &[
                ("core/spec/src/lib.rs", spec),
                ("core/x/src/lib.rs", trusted),
                ("tcb/TRUSTED.d/send.md", ROW),
            ],
        )
        .unwrap()
        .into_iter()
        .map(|d| d.message)
        .collect();
        assert_eq!(d.len(), 2, "{d:#?}");
        assert!(
            d.iter()
                .any(|m| m.contains("uninterpreted `named` is pinned by trusted `name`")),
            "the turbofish call pins: {d:#?}"
        );
        assert!(
            d.iter()
                .any(|m| m.contains("uninterpreted `acked` is pinned by trusted `ack`")),
            "an external_body proof fn pins: {d:#?}"
        );
    }

    #[test]
    fn turbofish_calls_are_calls() {
        let f = crate::parse::ParsedFile::parse(
            "x.rs",
            "fn f() { a::<T>(1); b::<Seq<Vec<u8>>>(2); Seq::<u8>::empty(); c(3); d::<T> + e; }"
                .to_string(),
            false,
        );
        let got: Vec<&str> = super::called(&f.tokens).into_iter().collect();
        // `f` is the definition's own `f(`; `Seq` and `d` are not called.
        assert_eq!(got, vec!["a", "b", "c", "empty", "f"], "{got:?}");
    }

    #[test]
    fn a_minted_key_passes() {
        let d = run(
            "Key `sent(comm, step)`: comm minted by `open_comm`; step index.",
            TRUSTED,
        );
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn a_pinned_function_without_a_note_is_refused() {
        let d = run("", TRUSTED);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].contains("uninterpreted `sent` is pinned by trusted `send`"),
            "{d:#?}"
        );
    }

    #[test]
    fn a_caller_chosen_key_is_refused_unless_its_fix_is_named() {
        let d = run(
            "Key `sent(comm, step)`: comm caller-chosen; step index.",
            TRUSTED,
        );
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].contains("key `comm` of `sent` is caller-chosen"),
            "{d:#?}"
        );
        let d = run(
            "Key `sent(comm, step)`: comm caller-chosen (open: w3, Thu); step index.",
            TRUSTED,
        );
        assert!(d.is_empty(), "{d:#?}");
    }

    #[test]
    fn missing_unknown_and_unnamed_origins_are_refused() {
        let d = run(
            "Key `sent(comm, step)`: comm minted by `open_comm`.",
            TRUSTED,
        );
        assert!(
            d.iter()
                .any(|m| m.contains("key `step` of `sent` names no origin")),
            "{d:#?}"
        );
        let d = run("Key `sent(comm, step)`: comm unique; step index.", TRUSTED);
        assert!(
            d.iter().any(|m| m.contains("has origin `unique`")),
            "{d:#?}"
        );
        let d = run(
            "Key `sent(comm, step)`: comm minted by `no_such_fn`; step index.",
            TRUSTED,
        );
        assert!(
            d.iter()
                .any(|m| m.contains("names no function of the workspace")),
            "{d:#?}"
        );
    }

    #[test]
    fn other_parameters_duplicates_and_stale_notes_are_refused() {
        let d = run("Key `sent(step, comm)`: comm index; step index.", TRUSTED);
        assert!(
            d.iter()
                .any(|m| m.contains("names (step, comm), its parameters are (comm, step)")),
            "{d:#?}"
        );
        let ok = "Key `sent(comm, step)`: comm minted by `open_comm`; step index.";
        let d = run(&format!("{ok}\n{ok}"), TRUSTED);
        assert!(
            d.iter().any(|m| m.contains("`sent` has 2 key notes")),
            "{d:#?}"
        );
        let d = run(&format!("{ok}\nKey `blob(b)`: b content."), TRUSTED);
        assert!(
            d.iter().any(|m| m.contains("stale key note for `blob`")),
            "{d:#?}"
        );
    }

    #[test]
    fn axioms_and_bodiless_trait_methods_pin_verified_code_does_not() {
        let verified = TRUSTED.replace("#[verifier::external_body]\n", "");
        assert_eq!(run("", &verified), Vec::<String>::new());
        let tr = "verus! {\npub trait Ffi {\n    fn put(&self, comm: u64) -> (r: bool)\n        ensures r ==> sent(comm as nat, 0) == Seq::<u8>::empty();\n}\n}\n";
        assert_eq!(run("", tr).len(), 1);
        let ax =
            "verus! {\npub axiom fn ax(c: nat)\n    ensures sent(c, 0) == Seq::<u8>::empty();\n}\n";
        assert_eq!(run("", ax).len(), 1);
    }

    #[test]
    fn an_uninterp_method_of_an_impl_is_keyed() {
        let spec = "verus! {\npub struct B { x: u8 }\nimpl B {\n    pub uninterp spec fn byte(&self, i: int) -> u8;\n    pub open spec fn plain(&self, i: int) -> u8 { 0 }\n}\n}\n";
        let tr = "verus! {\n#[verifier::external_body]\npub fn mk() -> (b: B)\n    ensures b.byte(0) == 0 && b.plain(0) == 0,\n{ B { x: 0 } }\n}\n";
        let d = check_snippet(
            "pinned_uninterp_keys",
            INST,
            &[
                ("core/b/src/lib.rs", spec),
                ("core/x/src/lib.rs", tr),
                ("tcb/TRUSTED.d/send.md", ROW),
            ],
        )
        .unwrap();
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].message
                .contains("uninterpreted `byte` is pinned by trusted `mk`"),
            "{d:#?}"
        );
    }

    #[test]
    fn test_code_neither_defines_nor_pins() {
        let t = TRUSTED
            .replace("verus! {\n", "verus! {\n#[cfg(test)]\nmod t {\n")
            .replace("\n}\n", "\n}\n}\n");
        assert!(run("", &t).is_empty(), "{:#?}", run("", &t));
    }
}
