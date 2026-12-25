//! `typed_field_reads`: the reads of chosen fields of chosen types, one finding each, so a ratchet
//! over the count (the instance's findings per file) keeps new readers out.
//!
//! The field names may be common (`uses`, `parts`, `pattern`), so a read counts only when the file
//! itself says what its receiver is; there is no type inference:
//!
//! * a parameter, `let` or closure parameter whose written type names the type (`g: &GroupRule`,
//!   `let l: RuleLaunch = ..`, `|l: &RuleLaunch| ..`), or `self` in the type's `impl`;
//! * an element of a listed collection field (`elements`): `g.launches[i]`, `g.launches@[i]`, a
//!   `for l in g.launches.iter()` binding or `let l = &g.launches[i];` is the element type;
//! * a view (`l@`) of a receiver counts as the receiver.
//!
//! A read whose receiver the file does not state (a method's return, an untyped closure
//! parameter) is not counted: the count is a floor of the reads, never a false alarm.
//!
//! `tagged`: a read whose enclosing function carries a comment with this tag (`TRACK1-DELETE`), in
//! its body or in the comment and attribute lines right above it, is a bridge. `tagged_only = false` (the default) skips bridges; `true` counts only bridges, so two
//! instances give the reads and the bridges separate budgets.
//!
//! ```toml
//! [ast.rules.rule-launch-readers]
//! kind = "typed_field_reads"
//! fields = { RuleLaunch = ["uses", "parts"], GroupRule = ["pattern"] }
//! elements = { launches = "RuleLaunch" }
//! tagged = "TRACK1-DELETE"
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::{Result, bail};
use serde::Deserialize;
use std::collections::BTreeMap;

/// Rule id.
pub const ID: &str = "typed_field_reads";
/// One-line summary.
pub const SUMMARY: &str =
    "each read of a chosen field of a chosen type (receiver typed in the file), for a ratchet";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[NameParam::new("fields{}", NameKind::Type)];

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    fields: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    elements: BTreeMap<String, String>,
    tagged: Option<String>,
    #[serde(default)]
    tagged_only: bool,
    help: Option<String>,
}

struct Rule {
    p: Params,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, no field, or `tagged_only` without `tagged`.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    let p: Params = params(ID, t)?;
    if p.fields.values().all(Vec::is_empty) {
        bail!("rule `{ID}`: `fields` names no field");
    }
    if p.tagged_only && p.tagged.is_none() {
        bail!("rule `{ID}`: `tagged_only` needs `tagged`");
    }
    Ok(Box::new(Rule { p }))
}

/// The index of the token that opens the group `toks[close]` closes, scanning back.
fn opening(toks: &[Tok], close: usize) -> Option<usize> {
    let mut depth = 0i32;
    for i in (0..=close).rev() {
        match toks[i].kind {
            TokKind::Close => depth += 1,
            TokKind::Open => {
                depth -= 1;
                if depth == 0 {
                    return Some(i);
                }
            }
            _ => {}
        }
    }
    None
}

impl Rule {
    /// The listed type a written type names (`&RuleLaunch`, `Vec<GroupRule>` does not: only the type
    /// itself, behind references).
    fn type_of(&self, ty: &str) -> Option<String> {
        let t = ty.trim_start_matches('&').trim_start_matches("mut").trim();
        let last = t.rsplit("::").next().unwrap_or(t);
        self.p.fields.contains_key(last).then(|| last.to_string())
    }

    /// The type of the receiver ending at token `end` (inclusive), from `env` (local name to type).
    fn receiver(&self, toks: &[Tok], end: usize, env: &BTreeMap<String, String>) -> Option<String> {
        let mut e = end;
        // A view (`x@`) is its receiver.
        while toks[e].is_punct("@") {
            e = e.checked_sub(1)?;
        }
        let t = &toks[e];
        if t.kind == TokKind::Ident {
            let field = e >= 1 && toks[e - 1].is_punct(".");
            return if field {
                None
            } else {
                env.get(t.text.as_str()).cloned()
            };
        }
        // An element: `<recv>.launches[i]` or `<recv>.launches@[i]`.
        if t.kind == TokKind::Close && t.text == "]" {
            let mut o = opening(toks, e)?.checked_sub(1)?;
            while toks[o].is_punct("@") {
                o = o.checked_sub(1)?;
            }
            let coll = &toks[o];
            if coll.kind == TokKind::Ident && o >= 1 && toks[o - 1].is_punct(".") {
                return self.p.elements.get(coll.text.as_str()).cloned();
            }
        }
        None
    }

    /// Local names and their listed types in the tokens `body` (`let` and closure annotations, `for`
    /// and `let` bindings of a listed collection's elements).
    fn bind(&self, body: &[Tok], env: &mut BTreeMap<String, String>) {
        for (i, t) in body.iter().enumerate() {
            // `let [mut|ghost|tracked] x: T` and closure `|x: T|`.
            if t.is_punct(":")
                && i >= 1
                && body[i - 1].kind == TokKind::Ident
                && !body.get(i + 1).is_some_and(|n| n.is_punct(":"))
                && !(i >= 2 && body[i - 2].is_punct(":"))
            {
                let ty: String = body[i + 1..]
                    .iter()
                    .take_while(|n| {
                        !(n.is_punct("=")
                            || n.is_punct(";")
                            || n.is_punct(",")
                            || n.is_punct("|")
                            || n.is_punct(")"))
                    })
                    .map(|n| n.text.as_str())
                    .collect();
                let after_let = i >= 2
                    && (body[i - 2].is_ident("let")
                        || ["mut", "ghost", "tracked"]
                            .iter()
                            .any(|k| body[i - 2].is_ident(k)));
                let in_closure = i >= 2 && (body[i - 2].is_punct("|") || body[i - 2].is_punct(","));
                if (after_let || in_closure)
                    && let Some(ty) = self.type_of(&ty)
                {
                    env.insert(body[i - 1].text.to_string(), ty);
                }
            }
            // `for x in <..>.launches<..>` and `let x = <..>.launches[..];`.
            let binder = (t.is_ident("for") && body.get(i + 2).is_some_and(|n| n.is_ident("in")))
                || (t.is_ident("let") && body.get(i + 2).is_some_and(|n| n.is_punct("=")));
            if binder && let Some(name) = body.get(i + 1).filter(|n| n.kind == TokKind::Ident) {
                let rest = &body[i + 3..];
                let stop = rest
                    .iter()
                    .position(|n| n.is_punct(";") || (n.kind == TokKind::Open && n.text == "{"))
                    .unwrap_or(rest.len());
                let expr = &rest[..stop];
                if let Some(elem) = expr.windows(2).find_map(|w| {
                    (w[0].is_punct(".") && w[1].kind == TokKind::Ident)
                        .then(|| self.p.elements.get(w[1].text.as_str()))
                        .flatten()
                }) {
                    env.insert(name.text.to_string(), elem.clone());
                }
            }
        }
    }

    /// Every counted read in `f`: `(line, col, Type.field)`.
    fn reads(&self, f: &ParsedFile) -> Vec<(u32, u32, String)> {
        let mut out = Vec::new();
        let toks = &f.tokens;
        let lines: Vec<&str> = if self.p.tagged.is_some() {
            f.source.lines().collect()
        } else {
            Vec::new()
        };
        for func in f.fns.iter().filter(|x| x.has_body) {
            let Some((start, end)) = func.body_span else {
                continue;
            };
            let a = toks.partition_point(|t| (t.line, t.col) < start);
            let b = toks.partition_point(|t| (t.line, t.col) <= end).max(a);
            let body = &toks[a..b];
            if let Some(tag) = &self.p.tagged {
                // The function's own lines and the comment and attribute lines right above it.
                let mut first = func.line.saturating_sub(1) as usize;
                while first > 0 && {
                    let l = lines.get(first - 1).map_or("", |l| l.trim_start());
                    l.starts_with("//") || l.starts_with("#[")
                } {
                    first -= 1;
                }
                let last = (func.end_line as usize).min(lines.len());
                let tagged = lines.get(first..last).unwrap_or(&[]).iter().any(|l| {
                    l.split_once("//")
                        .is_some_and(|(_, c)| c.contains(tag.as_str()))
                });
                if tagged != self.p.tagged_only {
                    continue;
                }
            }
            let mut env = BTreeMap::new();
            for p in &func.params {
                if let (Some(n), Some(ty)) = (&p.name, self.type_of(&p.ty)) {
                    env.insert(n.clone(), ty);
                }
            }
            if let Some(s) = func
                .impl_self
                .as_ref()
                .filter(|s| self.p.fields.contains_key(*s))
            {
                env.insert("self".to_string(), s.clone());
            }
            self.bind(body, &mut env);
            for i in 1..body.len() {
                let t = &body[i];
                if t.kind != TokKind::Ident
                    || !body[i - 1].is_punct(".")
                    || (i >= 2 && body[i - 2].is_punct("."))
                {
                    continue;
                }
                if i >= 2
                    && let Some(ty) = self.receiver(body, i - 2, &env)
                    && self.p.fields[&ty].iter().any(|f| t.text == *f)
                {
                    out.push((t.line, t.col, format!("{ty}.{}", t.text)));
                }
            }
        }
        out
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let help = self
            .p
            .help
            .as_deref()
            .unwrap_or("read it through the owner's query instead");
        for (line, col, what) in self.reads(f) {
            out.push(Diagnostic::at(&f.path, line, col, format!("reads `{what}`")).help(help));
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const CFG: &str = "fields = { RuleLaunch = [\"uses\", \"parts\"], GroupRule = [\"pattern\"] }\n\
                       elements = { launches = \"RuleLaunch\" }\ntagged = \"TRACK1-DELETE\"";

    fn reads(cfg: &str, src: &str) -> Vec<(u32, String)> {
        let d = check_snippet("typed_field_reads", cfg, &[("a/src/lib.rs", src)]).unwrap();
        d.iter().map(|d| (d.line, d.message.clone())).collect()
    }

    #[test]
    fn typed_receivers_count_and_others_do_not() {
        let src = "fn a(l: &RuleLaunch, g: &GroupRule, p: &Plan) -> usize {\n\
                   l.uses.len() + g.pattern.len() + p.parts.len()\n}\n\
                   fn b(g: GroupRule) -> usize {\n\
                   let x = &g.launches[0];\n\
                   for k in g.launches.iter() { k.parts.len(); }\n\
                   x.uses.len() + g.launches[1].parts.len()\n}\n\
                   spec fn c(g: GroupRule) -> nat { g.launches@[0].uses.len() + g.launches[0]@.parts.len() }\n\
                   fn d(v: &Other) -> usize { let y: RuleLaunch = make(); y.uses.len() + v.uses.len() + v.pattern.len() }\n\
                   impl RuleLaunch { fn e(&self) -> usize { self.parts.len() } }\n\
                   fn f(rs: &Vec<RuleLaunch>) -> usize { rs.iter().map(|r| r.uses.len()).sum() }\n";
        let got = reads(CFG, src);
        let lines: Vec<u32> = got.iter().map(|(l, _)| *l).collect();
        // Line 2: l.uses and g.pattern (not p.parts); 6: k.parts; 7: x.uses and launches[1].parts; 9: both
        // views; 10: y.uses (not v's); 11: self.parts; 12: an untyped closure parameter is not counted.
        assert_eq!(lines, [2, 2, 6, 7, 7, 9, 9, 10, 11], "{got:#?}");
        assert!(
            got.iter().any(|(_, m)| m == "reads `GroupRule.pattern`"),
            "{got:#?}"
        );
    }

    #[test]
    fn a_tagged_function_is_a_bridge() {
        let src = "fn a(l: &RuleLaunch) -> usize { l.uses.len() }\n\
                   // TRACK1-DELETE(reads_of): the old read until the arm lands\n\
                   fn b(l: &RuleLaunch) -> usize { l.parts.len() }\n\
                   fn c(l: &RuleLaunch) -> usize { l.uses.len() }\n";
        // c follows the bridge but carries no tag of its own.
        assert_eq!(
            reads(CFG, src).iter().map(|(l, _)| *l).collect::<Vec<_>>(),
            [1, 4]
        );
        let bridges = format!("{CFG}\ntagged_only = true");
        assert_eq!(
            reads(&bridges, src)
                .iter()
                .map(|(l, _)| *l)
                .collect::<Vec<_>>(),
            [3]
        );
    }

    #[test]
    fn a_rule_naming_no_field_is_refused() {
        assert!(check_snippet("typed_field_reads", "fields = {}", &[("a.rs", "")]).is_err());
        assert!(
            check_snippet(
                "typed_field_reads",
                "fields = { A = [\"x\"] }\ntagged_only = true",
                &[("a.rs", "")]
            )
            .is_err()
        );
    }
}
