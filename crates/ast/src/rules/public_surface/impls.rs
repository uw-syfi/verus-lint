//! Which trait impls rustdoc's JSON lists, read off the `impl` header.
//!
//! For a trait of another crate rustdoc lists an impl only when the header names a type of this crate at one of two
//! places (measured on rustdoc 1.96.0):
//!
//! * the type is `T`, `&T`, `Box<T>`, `Pin<T>`, or `&` around one of the last two, with any number of `&` inside the
//!   `Box` or `Pin` (`&Box<&&T>`);
//! * an argument of the trait is `T` behind any number of `&` (`Add<&&T> for u8`).
//!
//! So it leaves out `Box<Box<T>>`, `&&T`, `Pin<Box<T>>`, `Add<Box<T>> for u8`, `dyn OwnTrait`, `<T as Tr>::Out` and a type
//! written through an alias. An impl of a trait this crate declares is listed whatever its type is. `T` counts as a type
//! of this crate when some file of it writes `struct T`, `enum T` or `union T`; the check is by name, so a name an alias, a
//! rename or an import of another crate's item also binds does not count.

use crate::parse::{ParsedFile, Tok, TokKind};
use crate::rules::ghost_trait_impl::group_end;
use crate::workspace::{CrateInfo, WorkspaceCtx};
use std::collections::BTreeSet;

/// The names one crate declares, macro bodies and arguments included.
#[derive(Default)]
pub(super) struct Names<'a> {
    /// After `struct`, `enum` or `union`.
    types: BTreeSet<&'a str>,
    /// After `trait`.
    traits: BTreeSet<&'a str>,
    /// Bound by a `type` alias or a renaming import: they stand for something else.
    others: BTreeSet<&'a str>,
    /// Modules.
    mods: BTreeSet<&'a str>,
}

impl<'a> Names<'a> {
    /// Read the crate's files.
    pub fn of(ctx: &WorkspaceCtx<'a>, c: &CrateInfo) -> Self {
        let mut n = Self::default();
        for f in c.files.iter().map(|&i| &ctx.ws.files[i]) {
            let after = |kw: &str| {
                let at = f.positions(kw).iter();
                at.filter_map(|&i| f.tokens.get(i + 1))
                    .filter(|t| t.kind == TokKind::Ident)
                    .map(|t| bare(&t.text))
            };
            for kw in ["struct", "enum", "union"] {
                n.types.extend(after(kw));
            }
            n.traits.extend(after("trait"));
            n.mods.extend(after("mod"));
            n.others
                .extend(f.type_aliases.iter().map(|a| bare(&a.name)));
            n.others
                .extend(f.use_renames.iter().map(|r| bare(&r.rename)));
        }
        n
    }

    /// The path `segs`, written in `f`, names an item of this crate that `declared` holds.
    fn own(&self, f: &ParsedFile, segs: &[&str], declared: &BTreeSet<&str>) -> bool {
        let Some((name, lead)) = segs.split_last() else {
            return false;
        };
        let here = |root: &str| {
            matches!(root, "crate" | "self" | "super" | "$crate") || self.mods.contains(root)
        };
        // `use a::T as U;` binds `U`, not `T`.
        let renamed = |p: &str| {
            let mut from = f.use_renames.iter();
            from.any(|r| {
                p.strip_suffix(r.name.as_str()) == Some(&format!("{}::", r.path.join("::")))
            })
        };
        let imported = || {
            f.use_paths.iter().any(|u| {
                let (root, last) = (u.path.split("::").next(), u.path.rsplit("::").next());
                last.map(bare) == Some(name)
                    && u.path.contains("::")
                    && !root.is_some_and(here)
                    && !renamed(&u.path)
            })
        };
        declared.contains(name)
            && !self.others.contains(name)
            && lead.first().map_or_else(|| !imported(), |root| here(root))
    }

    /// `t`, less any `&`, is a type of this crate.
    fn own_type(&self, f: &ParsedFile, t: &[Tok]) -> bool {
        path(strip_refs(t).1).is_some_and(|p| self.own(f, &p.segs, &self.types))
    }
}

fn bare(s: &str) -> &str {
    s.strip_prefix("r#").unwrap_or(s)
}

/// An `impl Trait for Type` header.
pub(super) struct Header<'a> {
    /// The `impl` token.
    pub at: &'a Tok,
    trait_: &'a [Tok],
    ty: &'a [Tok],
}

/// The `impl .. for ..` headers of a file, those in macro bodies and macro arguments too.
pub(super) fn headers(f: &ParsedFile) -> impl Iterator<Item = Header<'_>> {
    f.positions("impl")
        .iter()
        .filter_map(|&i| header(&f.tokens, i))
}

/// The header whose `impl` is token `i`; `None` for an inherent impl, a negative one and `impl Trait` in a type.
fn header(toks: &[Tok], i: usize) -> Option<Header<'_>> {
    let mut start = i + 1;
    if toks.get(start)?.text == "<" {
        start = angle_end(toks, start) + 1;
    }
    if toks.get(start)?.text == "!" {
        return None;
    }
    let (mut j, mut found) = (start, None);
    while let Some(t) = toks.get(j) {
        match (t.kind, t.text.as_str()) {
            (TokKind::Punct { .. }, "<") => j = angle_end(toks, j),
            (TokKind::Punct { .. }, ";" | "," | "=")
            | (TokKind::Open, "{")
            | (TokKind::Close, _)
            | (TokKind::Ident, "where") => break,
            (TokKind::Open, _) => j = group_end(toks, j),
            // `for<'a> Fn(&'a T)` is part of a type.
            (TokKind::Ident, "for")
                if found.is_none()
                    && !(toks.get(j + 1).is_some_and(|n| n.text == "<")
                        && toks.get(j + 2).is_some_and(|n| n.text == "'")) =>
            {
                found = Some(j);
            }
            _ => {}
        }
        j += 1;
    }
    let at = found?;
    Some(Header {
        at: &toks[i],
        trait_: &toks[start..at],
        ty: toks.get(at + 1..j)?,
    })
}

/// Index of the `>` that closes the `<` at `open` (the last token when none does).
fn angle_end(toks: &[Tok], open: usize) -> usize {
    let (mut depth, mut i) = (0i32, open);
    while let Some(t) = toks.get(i) {
        match (t.kind, t.text.as_str()) {
            (TokKind::Punct { .. }, "<") => depth += 1,
            // The `>` of `->` closes nothing.
            (TokKind::Punct { .. }, ">") if toks[i - 1].text != "-" => {
                depth -= 1;
                if depth == 0 {
                    return i;
                }
            }
            (TokKind::Open, _) => i = group_end(toks, i),
            _ => {}
        }
        i += 1;
    }
    toks.len() - 1
}

/// How many `&` are in front of a type, and the type behind them. Parentheses around the whole of it are dropped.
fn strip_refs(mut t: &[Tok]) -> (usize, &[Tok]) {
    let mut n = 0;
    loop {
        match t {
            [amp, rest @ ..] if amp.is_punct("&") => {
                n += 1;
                t = rest;
                if let [tick, _, rest @ ..] = t
                    && tick.text == "'"
                {
                    t = rest;
                }
                if let [m, rest @ ..] = t
                    && m.is_ident("mut")
                {
                    t = rest;
                }
            }
            [open, inner @ .., _]
                if open.is_punct("(")
                    && group_end(t, 0) == t.len() - 1
                    && !inner.is_empty()
                    && split_args(inner).len() == 1
                    && inner.last().is_some_and(|l| l.text != ",") =>
            {
                t = inner;
            }
            _ => return (n, t),
        }
    }
}

/// A plain path: its segments, and the generic arguments of the last one.
struct Path<'a> {
    segs: Vec<&'a str>,
    args: Vec<&'a [Tok]>,
}

/// `t` as a path; `None` for every other form of type (`dyn`, `<A as B>::C`, a tuple, a macro's `$t`).
fn path(t: &[Tok]) -> Option<Path<'_>> {
    let (mut i, mut segs, mut args) = (0, Vec::new(), Vec::new());
    let colons = |i: usize| {
        t.get(i).is_some_and(|a| a.text == ":") && t.get(i + 1).is_some_and(|a| a.text == ":")
    };
    if colons(0) {
        // `::krate::T`: another crate's.
        segs.push("");
        i = 2;
    }
    loop {
        let krate = t.get(i)?.text == "$" && t.get(i + 1)?.is_ident("crate");
        if krate {
            i += 1;
        }
        let id = t.get(i)?;
        if id.kind != TokKind::Ident
            || matches!(
                id.text.as_str(),
                "dyn" | "impl" | "fn" | "unsafe" | "extern" | "for"
            )
        {
            return None;
        }
        segs.push(if krate { "$crate" } else { bare(&id.text) });
        i += 1;
        args.clear();
        // `T::<..>` as well as `T<..>`.
        let open = if colons(i) && t.get(i + 2).is_some_and(|a| a.text == "<") {
            i + 2
        } else {
            i
        };
        if t.get(open).is_some_and(|a| a.text == "<") {
            let end = angle_end(t, open);
            args = split_args(&t[open + 1..end]);
            i = end + 1;
        }
        if i == t.len() {
            return Some(Path { segs, args });
        }
        if !colons(i) {
            return None;
        }
        i += 2;
    }
}

/// The parts of `t` between its outermost commas; lifetimes and `Name = T` are left out.
fn split_args(t: &[Tok]) -> Vec<&[Tok]> {
    let (mut out, mut from, mut i) = (Vec::new(), 0, 0);
    while i < t.len() {
        match (t[i].kind, t[i].text.as_str()) {
            (TokKind::Punct { .. }, "<") => i = angle_end(t, i),
            (TokKind::Open, _) => i = group_end(t, i),
            (TokKind::Punct { .. }, ",") => {
                out.push(&t[from..i]);
                from = i + 1;
            }
            _ => {}
        }
        i += 1;
    }
    out.push(&t[from.min(t.len())..]);
    out.retain(|a| match a {
        [] => false,
        [tick, ..] if tick.text == "'" => false,
        [_, eq, ..] => eq.text != "=",
        _ => true,
    });
    out
}

/// The type inside `Box<..>` or `Pin<..>`.
fn boxed(t: &[Tok]) -> Option<&[Tok]> {
    let p = path(t)?;
    match (p.segs.last()?, p.args.as_slice()) {
        (&("Box" | "Pin"), [inner]) => Some(inner),
        _ => None,
    }
}

impl Header<'_> {
    /// Rustdoc lists this impl of `f`, as far as the names of its crate show.
    pub fn listed(&self, f: &ParsedFile, names: &Names<'_>) -> bool {
        let Some(tr) = path(self.trait_) else {
            return false;
        };
        let (refs, inner) = strip_refs(self.ty);
        names.own(f, &tr.segs, &names.traits)
            || (refs <= 1
                && (names.own_type(f, inner) || boxed(inner).is_some_and(|b| names.own_type(f, b))))
            || tr.args.iter().any(|a| names.own_type(f, a))
    }

    /// The header as written, less the generics after `impl`.
    pub fn shown(&self) -> String {
        format!("impl {} for {}", text(self.trait_), text(self.ty))
    }
}

/// Tokens as one line of source.
fn text(t: &[Tok]) -> String {
    let word = |t: &Tok| matches!(t.kind, TokKind::Ident | TokKind::Literal);
    let mut out = String::new();
    for (i, x) in t.iter().enumerate() {
        let tick = i > 1 && t[i - 2].text == "'";
        if i > 0
            && (word(x) && (word(&t[i - 1]) || tick)
                || matches!(t[i - 1].text.as_str(), "," | "+" | "="))
            || (tick && x.text != ">" && x.text != ",")
            || matches!(x.text.as_str(), "+" | "=")
        {
            out.push(' ');
        }
        out.push_str(&x.text);
    }
    out
}
