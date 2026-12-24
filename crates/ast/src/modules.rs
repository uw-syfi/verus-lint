//! Where the compiler looks for the file of a `mod x;`, as rustc's `rustc_expand::module` does.
//!
//! The file of a `mod` depends on how its own file was reached: a crate's root file, a `mod.rs` and a
//! file named by `#[path]` have their modules beside them; `a.rs` reached by `mod a;` has them under
//! `a/`. Inline modules (`mod y { mod x; }`) add a directory each.

use crate::parse::{ModDecl, ParsedFile};

/// An inline module around a `mod`: its name and its `#[path]`, a directory.
type Inline = (String, Option<String>);

/// How a file was reached, which decides where its `mod`s are.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place {
    /// The directory of the file, workspace-relative.
    dir: String,
    /// `Some("a")` for `a.rs` reached by `mod a;`: its modules are under `a/`.
    under: Option<String>,
}

/// One file a `mod x;` may compile.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Candidate {
    /// Its path as the compiler opens it, workspace-relative (`..` kept; absolute if `#[path]` is).
    pub opened: String,
    /// The same path with `.` and `..` resolved by name.
    pub path: String,
    /// How that file is reached through this `mod`.
    pub place: Place,
}

/// `a/b`, or `b` alone when it is absolute or `a` is empty.
fn join(a: &str, b: &str) -> String {
    if a.is_empty() || b.starts_with('/') {
        b.to_string()
    } else {
        format!("{}/{b}", a.trim_end_matches('/'))
    }
}

/// `path` without `.` and `..`, by name alone (a leading `..` stays).
#[must_use]
pub fn normal(path: &str) -> String {
    let mut out: Vec<&str> = Vec::new();
    for part in path.split('/') {
        match part {
            "" | "." => {}
            ".." if out.last().is_some_and(|p| *p != "..") => {
                out.pop();
            }
            p => out.push(p),
        }
    }
    let rel = out.join("/");
    if path.starts_with('/') {
        format!("/{rel}")
    } else {
        rel
    }
}

pub(crate) fn parent(path: &str) -> &str {
    path.rsplit_once('/').map_or("", |(d, _)| d)
}

impl Place {
    /// A file whose modules are beside it: a crate's root, a `mod.rs`, a file named by `#[path]`.
    #[must_use]
    pub fn root(path: &str) -> Self {
        Self {
            dir: parent(path).to_string(),
            under: None,
        }
    }

    /// The place its name alone suggests, for a file nothing is known to reach.
    #[must_use]
    pub fn by_name(path: &str) -> Self {
        let name = path.rsplit('/').next().unwrap_or(path);
        Self {
            dir: parent(path).to_string(),
            under: (!matches!(name, "lib.rs" | "main.rs" | "mod.rs" | "build.rs"))
                .then(|| name.trim_end_matches(".rs").to_string()),
        }
    }

    /// The directory that holds the files of the `mod`s inside the inline modules `inline` (none: of the file itself).
    #[must_use]
    pub fn home(&self, inline: &[Inline]) -> String {
        let (dir, under) = self.inside(inline);
        normal(&under.map_or_else(|| dir.clone(), |u| join(&dir, &u)))
    }

    /// `dir` and `under` inside the inline modules `inline`.
    fn inside(&self, inline: &[Inline]) -> (String, Option<String>) {
        let (mut dir, mut under) = (self.dir.clone(), self.under.clone());
        for (name, path) in inline {
            if let Some(p) = path {
                under = None;
                dir = join(&dir, p);
            } else {
                if let Some(u) = under.take() {
                    dir = join(&dir, &u);
                }
                dir = join(&dir, name);
            }
        }
        (dir, under)
    }

    /// The files `mod x;` (declared in a file at this place) may compile: one for `#[path]`, else
    /// `x.rs` and `x/mod.rs`; with `#[cfg_attr(.., path = "..")]`, those of every configuration.
    /// `None`: a path the source does not spell out.
    #[must_use]
    pub fn candidates(&self, m: &ModDecl) -> Option<Vec<Candidate>> {
        if m.path_unclear {
            return None;
        }
        let (dir, under) = self.inside(&m.inline);
        let named = |p: &String| {
            let opened = join(&dir, p);
            let path = normal(&opened);
            Candidate {
                place: Self::root(&path),
                opened,
                path,
            }
        };
        let mut out: Vec<Candidate> = m.cfg_paths.iter().map(named).collect();
        if let Some(p) = &m.path_attr {
            out.push(named(p));
            return Some(out);
        }
        let base = under.map_or_else(|| dir.clone(), |u| join(&dir, &u));
        let name = m.name.trim_start_matches("r#");
        let file = join(&base, &format!("{name}.rs"));
        out.push(Candidate {
            path: normal(&file),
            place: Self {
                dir: normal(&base),
                under: Some(name.to_string()),
            },
            opened: file,
        });
        let file = join(&base, &format!("{name}/mod.rs"));
        let path = normal(&file);
        out.push(Candidate {
            place: Self::root(&path),
            opened: file,
            path,
        });
        Some(out)
    }
}

/// The `mod` keywords (line, column) of `f` that a macro other than `verus!` holds and that open no braces:
/// where the module's file is, and whether there is one, is known only once the macro is expanded.
#[must_use]
pub fn in_macros(f: &ParsedFile) -> Vec<(u32, u32)> {
    let t = &f.tokens;
    let plain = |line: u32, col: u32| {
        let mut here = f.mods.iter().filter(|m| (m.line, m.col) == (line, col));
        here.any(|m| !m.in_macro)
    };
    (0..t.len())
        .filter(|&i| t[i].text == "mod" && !plain(t[i].line, t[i].col))
        .filter(|&i| {
            // `mod name {` and `mod $name {` have their code here.
            let name = i + 1 + usize::from(t.get(i + 1).is_some_and(|x| x.text == "$"));
            t.get(name + 1).is_none_or(|x| x.text != "{")
        })
        .map(|i| (t[i].line, t[i].col))
        .collect()
}
