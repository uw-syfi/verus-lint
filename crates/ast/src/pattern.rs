//! Token patterns: a short spelling of a run of consecutive tokens.
//!
//! A pattern is split into identifiers and single punctuation characters and matched against a
//! file's flat token list (comments, doc comments and string contents never match):
//! `unsafe`, `external_body`, `assume(` (the identifier followed by a parenthesis), `admit()`
//! (an empty call), `println!`, `choose|`, `Tracked::assume_new`, `Seq<u8>`. A match right after
//! the keyword `fn` is a definition, not a use, and is skipped.
//!
//! A path pattern names a path whatever its generic arguments: at each `::` between two
//! identifiers of the pattern, the source may give the earlier segment balanced generic
//! arguments, with or without a turbofish (`Tracked::<u8>::assume_new`,
//! `Map::<K, Vec<V>>::empty`, `Seq<u8>::empty` in a type), and the pattern's first segment may be
//! the self type of a qualified path (`<Ghost<u8>>::assume_new`, `<vstd::Ghost>::assume_new`).
//! Likewise a call's turbofish before its parenthesis is skipped (`f::<T>(` matches `f(`).
//! A pattern that writes generic arguments itself (`Seq<u8>`, `A::<T>::b`) matches them as
//! written.
//!
//! Renamed imports and type aliases are resolved ([`Aliases`]): after `use vstd::prelude::Tracked
//! as T;` or `type T<A> = Tracked<A>;`, `T::assume_new()` matches `Tracked::assume_new`, and after
//! `use a::b as X;`, `X::c` matches `a::b::c`. A rule sees the renames and aliases of the file it
//! judges plus every exported one (`pub`, `pub(crate)`, ..) in the workspace, so a re-export in
//! one file and a use in another still match; chains (`use Tracked as T; type U = T<u8>;`)
//! resolve to their end. Resolution goes by name, not by scope: an alias name hides no use
//! anywhere, at the cost of matching an unrelated item that shares an alias's name.
//!
//! In a macro body a metavariable stands for any path segment but the last (`$t::assume_new`
//! and `<$t>::assume_new` match `Tracked::assume_new`; `$crate` is not a metavariable), so a
//! macro that builds a call to a forbidden name from its argument is itself a match.
//!
//! `$` and a word in capitals in a pattern is a placeholder ([`Placeholder`]): `$NONZERO` stands for
//! one whole-number literal other than 0, `$CONST` for one name in capitals, with the path before
//! it. So `gpus == $NONZERO` finds `gpus == 4` and passes `gpus == 0` and `gpus == n`. Any other
//! word in capitals after a `$` is an error; `$x` is a `$` and an identifier, as in a macro.

use crate::parse::{ParsedFile, Tok, TokKind};
use std::collections::{BTreeMap, BTreeSet};

/// The paths a renamed import or a type alias may name, by the name it binds.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Aliases {
    map: BTreeMap<String, BTreeSet<Vec<String>>>,
    /// Per last segment of a path in `map`, the names standing for such a path: a pattern
    /// identifier no path ends in resolves nothing, so it costs nothing.
    by_last: BTreeMap<String, BTreeSet<String>>,
    /// A 256-bit filter of `by_last`'s keys ([`sieve_hash`]).
    last_sieve: [u64; 4],
}

/// Rounds of chain expansion in [`Aliases::close`]; a longer chain stops resolving there.
const CHAIN_ROUNDS: usize = 8;
/// Paths kept per name in [`Aliases::close`].
const MAX_PATHS: usize = 64;

impl Aliases {
    /// Record that `name` may name `path` (a path that is just `name` records nothing; raw
    /// identifiers are recorded without their `r#`).
    pub fn add(&mut self, name: &str, path: &[String]) {
        let raw = |s: &str| s.strip_prefix("r#").unwrap_or(s).to_string();
        let name = raw(name);
        let path: Vec<String> = path.iter().map(|s| raw(s)).collect();
        // `use a as _;` binds no name.
        if name == "_" || path.is_empty() || (path.len() == 1 && path[0] == name) {
            return;
        }
        if let Some(last) = path.last() {
            self.note_last(last, name.clone());
        }
        self.map.entry(name).or_default().insert(path);
    }

    /// Record that `name` stands for a path ending in `last`.
    fn note_last(&mut self, last: &str, name: String) {
        let h = sieve_hash(last);
        self.last_sieve[h / 64] |= 1 << (h % 64);
        self.by_last
            .entry(last.to_string())
            .or_default()
            .insert(name);
    }

    /// The renames (`use a::B as C;`) and plain-path type aliases (`type C<T> = a::B<T>;`) of
    /// `f`; with `exported_only`, only those visible outside their module.
    #[must_use]
    pub fn of_file(f: &ParsedFile, exported_only: bool) -> Self {
        let mut a = Self::default();
        for r in f
            .use_renames
            .iter()
            .filter(|r| r.exported || !exported_only)
        {
            let mut path = r.path.clone();
            path.push(r.name.clone());
            a.add(&r.rename, &path);
        }
        for t in f
            .type_aliases
            .iter()
            .filter(|t| t.exported || !exported_only)
        {
            a.add(&t.name, &t.head);
        }
        a
    }

    /// Add every entry of `other`.
    pub fn extend(&mut self, other: &Self) {
        for (a, b) in self.last_sieve.iter_mut().zip(other.last_sieve) {
            *a |= b;
        }
        for (k, v) in &other.by_last {
            self.by_last
                .entry(k.clone())
                .or_default()
                .extend(v.iter().cloned());
        }
        for (k, v) in &other.map {
            self.map
                .entry(k.clone())
                .or_default()
                .extend(v.iter().cloned());
        }
    }

    /// No name is bound.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.map.is_empty()
    }

    /// Resolve chains: a path whose first segment is itself bound also names that binding's
    /// paths followed by its remaining segments.
    pub fn close(&mut self) {
        for _ in 0..CHAIN_ROUNDS {
            let mut grew = Vec::new();
            for (name, paths) in &self.map {
                for p in paths {
                    let Some(qs) = self.map.get(&p[0]) else {
                        continue;
                    };
                    for q in qs {
                        let r: Vec<String> = q.iter().chain(&p[1..]).cloned().collect();
                        if !paths.contains(&r) {
                            grew.push((name.clone(), r));
                        }
                    }
                }
            }
            if grew.is_empty() {
                break;
            }
            for (name, r) in grew {
                if self.map.get(&name).map_or(0, BTreeSet::len) >= MAX_PATHS {
                    continue;
                }
                if let Some(last) = r.last() {
                    self.note_last(last, name.clone());
                }
                self.map.entry(name).or_default().insert(r);
            }
        }
    }

    /// A stable text of every binding (a cache key part).
    #[must_use]
    pub fn digest(&self) -> String {
        format!("{:?}", self.map)
    }

    /// The paths the identifier token `t` may name.
    fn paths<'a>(&'a self, t: &Tok) -> impl Iterator<Item = &'a Vec<String>> + 'a {
        let name = (t.kind == TokKind::Ident && !self.map.is_empty())
            .then(|| t.text.strip_prefix("r#").unwrap_or(&t.text));
        name.and_then(|n| self.map.get(n)).into_iter().flatten()
    }
}

/// A compiled pattern.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pattern {
    /// The pattern as written.
    pub text: String,
    parts: Vec<Part>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Part {
    Ident(String),
    Punct(char),
    Placeholder(Placeholder),
}

impl Part {
    const fn ident(&self) -> Option<&String> {
        match self {
            Self::Ident(s) => Some(s),
            Self::Punct(_) | Self::Placeholder(_) => None,
        }
    }
}

/// What a `$NAME` of a pattern stands for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Placeholder {
    /// `$NONZERO`: a whole-number literal other than 0, in any base, with or without a width.
    NonZero,
    /// `$CONST`: an identifier in capitals (`MAX_GPUS`, `N`), or a path that ends in one.
    Const,
}

impl Placeholder {
    const ALL: [(&'static str, Self); 2] = [("NONZERO", Self::NonZero), ("CONST", Self::Const)];

    fn named(word: &str) -> Option<Self> {
        Self::ALL
            .into_iter()
            .find_map(|(name, p)| (name == word).then_some(p))
    }

    fn matches(self, t: &Tok) -> bool {
        match self {
            Self::NonZero => t.kind == TokKind::Literal && nonzero_int(&t.text),
            Self::Const => t.kind == TokKind::Ident && in_capitals(&t.text),
        }
    }
}

/// Whether `s` is written as constants are: an upper-case letter, and no lower-case one.
fn in_capitals(s: &str) -> bool {
    s.chars().any(char::is_uppercase) && !s.chars().any(char::is_lowercase)
}

/// Whether the literal `s` is a whole number other than 0: `4`, `4usize`, `1_024`, `0x10u8`.
fn nonzero_int(s: &str) -> bool {
    // `int` and `nat` are Verus's own.
    const SUFFIXES: [&str; 15] = [
        "", "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
        "int", "nat",
    ];
    let (radix, rest) = match s.get(..2) {
        Some("0x") => (16, &s[2..]),
        Some("0o") => (8, &s[2..]),
        Some("0b") => (2, &s[2..]),
        _ => (10, s),
    };
    let end = rest
        .find(|c: char| !(c == '_' || c.is_digit(radix)))
        .unwrap_or(rest.len());
    let (digits, suffix) = rest.split_at(end);
    SUFFIXES.contains(&suffix) && digits.chars().any(|c| c.is_digit(radix) && c != '0')
}

/// `text`, which stands behind a `$` of a pattern, without the placeholder that it begins with:
/// whoever reads the names in a pattern skips the ones that are the pattern's own.
#[must_use]
pub fn after_placeholder(text: &str) -> &str {
    let end = text
        .find(|c: char| !(c.is_alphanumeric() || c == '_'))
        .unwrap_or(text.len());
    let (word, rest) = text.split_at(end);
    if Placeholder::named(word).is_some() {
        rest
    } else {
        text
    }
}

impl Pattern {
    /// Compile a pattern.
    ///
    /// # Errors
    /// It holds no token, or a placeholder that does not exist.
    pub fn new(text: &str) -> Result<Self, String> {
        let mut parts = Vec::new();
        let mut chars = text.chars().peekable();
        while let Some(&c) = chars.peek() {
            if c.is_whitespace() {
                chars.next();
            } else if c.is_alphanumeric() || c == '_' {
                let mut s = String::new();
                while let Some(&d) = chars.peek() {
                    if d.is_alphanumeric() || d == '_' {
                        s.push(d);
                        chars.next();
                    } else {
                        break;
                    }
                }
                if parts.last() == Some(&Part::Punct('$')) && in_capitals(&s) {
                    let p = Placeholder::named(&s).ok_or_else(|| {
                        let known = Placeholder::ALL.map(|(name, _)| format!("`${name}`"));
                        format!(
                            "pattern `{text}`: no placeholder `${s}` (there are {})",
                            known.join(" and ")
                        )
                    })?;
                    parts.pop();
                    parts.push(Part::Placeholder(p));
                } else {
                    parts.push(Part::Ident(s));
                }
            } else {
                parts.push(Part::Punct(c));
                chars.next();
            }
        }
        if parts.is_empty() {
            return Err("empty pattern".to_string());
        }
        Ok(Self {
            text: text.to_string(),
            parts,
        })
    }

    fn part_matches(p: &Part, t: &Tok) -> bool {
        match p {
            Part::Ident(s) => t.is_ident(s) || (t.kind == TokKind::Literal && t.text == *s),
            Part::Punct(c) => {
                matches!(
                    t.kind,
                    TokKind::Punct { .. } | TokKind::Open | TokKind::Close
                ) && t.text.starts_with(*c)
            }
            Part::Placeholder(p) => p.matches(t),
        }
    }

    /// Indices of the first token of every match in `toks`, resolving the renames and aliases
    /// in `aliases`.
    #[must_use]
    pub fn find_all(&self, toks: &[Tok], aliases: &Aliases) -> Vec<usize> {
        self.find(toks, aliases, None)
    }

    /// [`Pattern::find_all`] over all of `f`'s tokens, visiting only the tokens a match could
    /// start at ([`ParsedFile::positions`]).
    #[must_use]
    pub fn find_in(&self, f: &ParsedFile, aliases: &Aliases) -> Vec<usize> {
        self.find(&f.tokens, aliases, Some(f))
    }

    /// The matches in `toks`; with `file` (whose tokens `toks` are), through its token index.
    fn find(&self, toks: &[Tok], aliases: &Aliases, file: Option<&ParsedFile>) -> Vec<usize> {
        // Per part, the names that stand for a path ending in that identifier (most patterns
        // have none, and then resolution costs nothing).
        let stands = |s: &String| {
            let h = sieve_hash(s);
            aliases.last_sieve[h / 64] & (1 << (h % 64)) != 0 && aliases.by_last.contains_key(s)
        };
        let names: Vec<Option<&BTreeSet<String>>> =
            if self.parts.iter().filter_map(Part::ident).any(stands) {
                self.parts
                    .iter()
                    .map(|p| p.ident().and_then(|s| aliases.by_last.get(s)))
                    .collect()
            } else {
                Vec::new()
            };
        let r = names.iter().any(Option::is_some).then(|| Resolve {
            aliases,
            names: &names,
            sieve: names
                .iter()
                .map(|ns| {
                    let mut b = [0u64; 4];
                    for n in ns.iter().copied().flatten() {
                        let h = sieve_hash(n);
                        b[h / 64] |= 1 << (h % 64);
                    }
                    b
                })
                .collect(),
            leading: self
                .leading_segments()
                .into_iter()
                .filter(|&(_, next)| names[next - 1].is_some())
                .collect(),
        });
        // A match starts at a token that is the first part, a name standing for it or for a
        // leading run, or a metavariable `$` (checked first: most tokens fail here).
        let first = &self.parts[0];
        let meta_first = matches!(first, Part::Ident(_)) && self.path_sep(1);
        let could_start = |t: &Tok| {
            Self::part_matches(first, t)
                || (meta_first && t.text == "$")
                || r.as_ref().is_some_and(|r| {
                    r.stands_for(0, t)
                        || r.leading.iter().any(|&(_, next)| r.stands_for(next - 1, t))
                })
        };
        let hit = |i: usize| self.matches_at(toks, i, r.as_ref()) && !binding_site(toks, i);
        let (Some(f), Part::Ident(first_text)) = (file, first) else {
            return (0..toks.len())
                .filter(|&i| could_start(&toks[i]) && hit(i))
                .collect();
        };
        let mut starts: Vec<usize> = f.positions(first_text).to_vec();
        if meta_first {
            starts.extend_from_slice(f.positions("$"));
        }
        if let Some(r) = &r {
            let parts = std::iter::once(0).chain(r.leading.iter().map(|&(_, next)| next - 1));
            for p in parts {
                for n in r.names[p].into_iter().flatten() {
                    starts.extend_from_slice(f.positions(n));
                }
            }
        }
        starts.sort_unstable();
        starts.dedup();
        starts
            .into_iter()
            .filter(|&i| could_start(&toks[i]) && hit(i))
            .collect()
    }

    /// Whether the pattern matches the tokens starting at `i`.
    fn matches_at(&self, toks: &[Tok], i: usize, r: Option<&Resolve<'_>>) -> bool {
        if self.match_rest(toks, i, i, 0, 0, r) {
            return true;
        }
        // A renamed path at the start may stand for the pattern's first segments: after
        // `use a::b as X;`, `X` covers `a::b` of `a::b::c`.
        let (Some(r), Some(tok)) = (r, toks.get(i)) else {
            return false;
        };
        r.leading.iter().any(|&(k, next)| {
            r.stands_for(next - 1, tok)
                && r.aliases.paths(tok).any(|path| {
                    path.len() > k
                        && path[path.len() - 1 - k..]
                            .iter()
                            .zip(self.parts.iter().filter_map(Part::ident))
                            .all(|(a, b)| a == b)
                })
                && self.match_rest(toks, i, i + 1, next, 1, Some(r))
        })
    }

    /// For each run of `k + 1 >= 2` leading path segments of the pattern, `k` and the index of
    /// the part after the run's last segment.
    fn leading_segments(&self) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        let mut p = 0;
        let mut k = 0;
        while matches!(self.parts.get(p), Some(Part::Ident(_))) && self.path_sep(p + 1) {
            p += 3;
            k += 1;
            out.push((k, p + 1));
        }
        out
    }

    /// Whether the parts from `p` match the tokens from `t`, `seg` identifier segments of the
    /// match starting at `i` already matched.
    fn match_rest(
        &self,
        toks: &[Tok],
        i: usize,
        mut t: usize,
        mut p: usize,
        mut seg: usize,
        r: Option<&Resolve<'_>>,
    ) -> bool {
        while p < self.parts.len() {
            if self.path_sep(p) {
                // Between two path segments: skip the earlier segment's generic arguments
                // (`::<..>` or `<..>`), then, after the first segment of a qualified path's
                // self type, its closing `>`.
                t = skip_generics(toks, t);
                if seg == 1 && qualified_self_open(toks, i) && is_punct(toks.get(t), '>') {
                    t += 1;
                }
                if !(is_punct(toks.get(t), ':') && is_punct(toks.get(t + 1), ':')) {
                    return false;
                }
                t += 2;
                p += 2;
                continue;
            }
            if p > 0
                && matches!(self.parts[p - 1], Part::Ident(_))
                && self.parts[p] == Part::Punct('(')
                && is_punct(toks.get(t), ':')
            {
                // A call's turbofish: `assume_new::<T>(` is the call `assume_new(`.
                t = skip_generics(toks, t);
            }
            if self.parts[p] == Part::Placeholder(Placeholder::Const) {
                t = last_segment(toks, t);
            }
            if matches!(self.parts[p], Part::Ident(_)) {
                if self.path_sep(p + 1) && is_metavariable(toks, t) {
                    // `$t` in a macro body: any segment but the last.
                    t += 2;
                    seg += 1;
                    p += 1;
                    continue;
                }
                match toks.get(t) {
                    Some(tok)
                        if Self::part_matches(&self.parts[p], tok)
                            || r.is_some_and(|r| r.stands_for(p, tok)) => {}
                    _ => return false,
                }
                seg += 1;
            } else {
                match toks.get(t) {
                    Some(tok) if Self::part_matches(&self.parts[p], tok) => {}
                    _ => return false,
                }
            }
            t += 1;
            p += 1;
        }
        true
    }

    /// Whether parts `p` and `p + 1` are a `::` between two identifiers of the pattern.
    fn path_sep(&self, p: usize) -> bool {
        p > 0
            && matches!(self.parts[p - 1], Part::Ident(_))
            && self.parts.get(p) == Some(&Part::Punct(':'))
            && self.parts.get(p + 1) == Some(&Part::Punct(':'))
            && matches!(self.parts.get(p + 2), Some(Part::Ident(_)))
    }
}

/// The aliases a pattern resolves, with the names standing for each of its parts.
struct Resolve<'a> {
    aliases: &'a Aliases,
    names: &'a [Option<&'a BTreeSet<String>>],
    /// Per part, a 256-bit filter of `names` ([`sieve_hash`]): most tokens fail it at once.
    sieve: Vec<[u64; 4]>,
    /// The pattern's leading runs (`k`, the part after the run) whose last segment some name
    /// stands for.
    leading: Vec<(usize, usize)>,
}

impl Resolve<'_> {
    /// Whether identifier token `t` stands for a path ending in part `p`'s identifier.
    fn stands_for(&self, p: usize, t: &Tok) -> bool {
        let Some(ns) = self.names[p] else {
            return false;
        };
        let n = t.text.strip_prefix("r#").unwrap_or(&t.text);
        let h = sieve_hash(n);
        t.kind == TokKind::Ident && self.sieve[p][h / 64] & (1 << (h % 64)) != 0 && ns.contains(n)
    }
}

/// A byte from an identifier's length and first and last bytes.
fn sieve_hash(n: &str) -> usize {
    let b = n.as_bytes();
    let (first, last) = (
        b.first().copied().unwrap_or(0),
        b.last().copied().unwrap_or(0),
    );
    (b.len().wrapping_mul(37) ^ usize::from(first).wrapping_mul(11) ^ usize::from(last)) & 255
}

/// Whether the token at `i` is the name a definition binds, not a use: right after `fn` or
/// `type`, or a rename's new name (`as X` closing a `use` binding).
fn binding_site(toks: &[Tok], i: usize) -> bool {
    let Some(prev) = i.checked_sub(1).map(|k| &toks[k]) else {
        return false;
    };
    prev.is_ident("fn")
        || prev.is_ident("type")
        || (prev.is_ident("as")
            && toks
                .get(i + 1)
                .is_none_or(|n| n.is_punct(";") || n.is_punct(",") || n.kind == TokKind::Close))
}

/// Whether tokens `t`, `t + 1` are a macro metavariable (`$name`, not `$crate`).
fn is_metavariable(toks: &[Tok], t: usize) -> bool {
    is_punct(toks.get(t), '$')
        && toks
            .get(t + 1)
            .is_some_and(|n| n.kind == TokKind::Ident && n.text != "crate")
}

/// The index of the last segment of the path at `t` (`a::b::C`, `::a::C`), or `t` itself.
fn last_segment(toks: &[Tok], mut t: usize) -> usize {
    let sep = |t: usize| is_punct(toks.get(t), ':') && is_punct(toks.get(t + 1), ':');
    let ident = |t: usize| toks.get(t).is_some_and(|t| t.kind == TokKind::Ident);
    if sep(t) && ident(t + 2) {
        t += 2;
    }
    while ident(t) && sep(t + 1) && ident(t + 3) {
        t += 3;
    }
    t
}

fn is_punct(t: Option<&Tok>, c: char) -> bool {
    t.is_some_and(|t| matches!(t.kind, TokKind::Punct { .. }) && t.text.starts_with(c))
}

/// The index after the generic arguments at `t` (`::<..>` or `<..>`, balanced, `->` and
/// delimited groups inside skipped), or `t` itself when none start there or they do not close.
fn skip_generics(toks: &[Tok], t: usize) -> usize {
    let open = if is_punct(toks.get(t), ':')
        && is_punct(toks.get(t + 1), ':')
        && is_punct(toks.get(t + 2), '<')
    {
        t + 2
    } else if is_punct(toks.get(t), '<') {
        t
    } else {
        return t;
    };
    let (mut angle, mut group) = (0usize, 0usize);
    for (j, tok) in toks.iter().enumerate().skip(open) {
        match tok.kind {
            TokKind::Open => group += 1,
            TokKind::Close if group == 0 => return t,
            TokKind::Close => group -= 1,
            TokKind::Punct { .. } if group == 0 => match tok.text.as_str() {
                "<" => angle += 1,
                // `>` of `->` or `=>` closes nothing.
                ">" if !is_arrow_head(toks, j) => {
                    angle -= 1;
                    if angle == 0 {
                        return j + 1;
                    }
                }
                ";" => return t,
                _ => {}
            },
            _ => {}
        }
    }
    t
}

fn is_arrow_head(toks: &[Tok], j: usize) -> bool {
    j > 0
        && matches!(toks[j - 1].kind, TokKind::Punct { joint: true })
        && (toks[j - 1].text == "-" || toks[j - 1].text == "=")
}

/// Whether the token before `i` opens a qualified path's self type that holds the path starting
/// at `i` (`<Ghost<u8>>::f`, `<a::Ghost>::f`): a `<` reached back over `seg::` pairs (and a
/// leading `::`), not itself generic arguments (after an identifier other than a keyword, a `::`
/// or a `>`).
fn qualified_self_open(toks: &[Tok], i: usize) -> bool {
    let mut j = i;
    while j >= 3
        && is_punct(toks.get(j - 1), ':')
        && is_punct(toks.get(j - 2), ':')
        && toks[j - 3].kind == TokKind::Ident
    {
        j -= 3;
    }
    if j >= 2 && is_punct(toks.get(j - 1), ':') && is_punct(toks.get(j - 2), ':') {
        j -= 2;
    }
    if j == 0 || !is_punct(toks.get(j - 1), '<') {
        return false;
    }
    let Some(before) = j.checked_sub(2).map(|k| &toks[k]) else {
        return true;
    };
    match before.kind {
        TokKind::Ident => KEYWORDS_BEFORE_EXPR.iter().any(|k| before.is_ident(k)),
        TokKind::Punct { .. } => !(before.text == ":" || before.text == ">"),
        _ => true,
    }
}

/// Keywords an expression or type may follow, so a `<` after one opens a qualified path.
const KEYWORDS_BEFORE_EXPR: &[&str] = &[
    "return", "in", "if", "else", "match", "while", "let", "break", "yield", "as", "dyn", "impl",
    "mut", "const", "static", "move", "where", "for",
];

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse::ParsedFile;

    fn hits(pat: &str, src: &str) -> usize {
        let f = ParsedFile::parse("x.rs", src.into(), false);
        let mut a = Aliases::of_file(&f, false);
        a.close();
        Pattern::new(pat).map_or(0, |p| {
            let all = p.find_all(&f.tokens, &a);
            assert_eq!(
                all,
                p.find_in(&f, &a),
                "the token index finds what a scan finds"
            );
            all.len()
        })
    }

    #[test]
    fn spellings() {
        assert_eq!(hits("assume(", "fn f() { assume(x); let assume = 1; }"), 1);
        assert_eq!(hits("admit()", "fn f() { admit(); admit(x); }"), 1);
        assert_eq!(
            hits(
                "Tracked::assume_new",
                "let t = Tracked::assume_new(); let g = Ghost::assume_new();"
            ),
            1
        );
        assert_eq!(hits("println!", "fn f() { println!(\"println!\"); }"), 1);
        assert_eq!(
            hits("choose|", "spec fn f() -> int { choose|x: int| x > 0 }"),
            1
        );
        assert_eq!(hits("Seq<u8>", "fn f(b: Seq<u8>, c: Seq<u64>) {}"), 1);
        assert_eq!(
            hits(
                "mint_once",
                "fn mint_once() {} fn g() { RankSlot::mint_once(); }"
            ),
            1
        );
        assert_eq!(
            hits(
                "unsafe",
                "// unsafe\n/// unsafe\nfn f() { let s = \"unsafe\"; }"
            ),
            0
        );
    }

    #[test]
    fn path_segments_skip_generic_arguments() {
        let p = "Tracked::assume_new";
        for src in [
            "let t = Tracked::<u8>::assume_new();",
            "let t = Tracked::<(u8, Vec<u64>)>::assume_new();",
            "let t = Tracked::<Map<K, Seq<V>>>::assume_new();",
            "let t = Tracked::<Box<dyn Fn(u8) -> u8>>::assume_new();",
            "let t = Tracked::<[u8; N]>::assume_new();",
            "let f = Tracked::<u8>::assume_new;",
            "let t = <Tracked<u8>>::assume_new();",
            "let t = <Tracked>::assume_new();",
            "let t = <vstd::prelude::Tracked<u8>>::assume_new();",
            "fn f() -> Tracked<u8> { return <Tracked<u8>>::assume_new(); }",
            "let t: Tracked<u8> = Tracked::assume_new::<>();",
        ] {
            assert_eq!(hits(p, src), 1, "{src}");
        }
        assert_eq!(
            hits("Ghost::assume_new", "let g = Ghost::<T, U>::assume_new();"),
            1
        );
        assert_eq!(hits("a::b::c", "a::<X>::b::<Y<Z>>::c()"), 1);
        assert_eq!(hits("Seq::empty", "type S = Seq<u8>::empty;"), 1);
        assert_eq!(hits("assume(", "assume::<T>(x);"), 1);
    }

    #[test]
    fn a_number_other_than_zero() {
        let p = "gpus == $NONZERO";
        for n in ["4", "4usize", "1_024", "0x10", "0b1u8", "10", "4int"] {
            assert_eq!(hits(p, &format!("if gpus == {n} {{}}")), 1, "{n}");
        }
        for n in [
            "0",
            "0u32",
            "0x0",
            "0_0",
            "1.5",
            "2f32",
            "\"4\"",
            "n",
            "FOUR",
            "c.world()",
        ] {
            assert_eq!(hits(p, &format!("if gpus == {n} {{}}")), 0, "{n}");
        }
        assert_eq!(hits("f($NONZERO, x)", "f(3, x); f(0, x); f(3, y);"), 1);
        assert_eq!(hits("$NONZERO == gpus", "a(4 == gpus, 0 == gpus)"), 1);
    }

    #[test]
    fn a_name_in_capitals() {
        let p = "world == $CONST";
        for n in [
            "SUMS_OF",
            "N",
            "limits::SUMS_OF",
            "::a::b::MAX_4",
            "Self::CARDS",
        ] {
            assert_eq!(hits(p, &format!("if world == {n} {{}}")), 1, "{n}");
        }
        for n in [
            "4",
            "n",
            "c.world()",
            "limits::sums_of()",
            "Limits",
            "Some(N)",
        ] {
            assert_eq!(hits(p, &format!("if world == {n} {{}}")), 0, "{n}");
        }
    }

    #[test]
    fn a_dollar_before_another_word() {
        assert_eq!(hits("$x", "macro_rules! m { ($x:expr) => { $x } }"), 2);
        for bad in ["gpus == $CHOICE", "$NON_ZERO"] {
            let why = Pattern::new(bad).unwrap_err();
            assert!(
                why.contains("no placeholder") && why.contains("`$NONZERO` and `$CONST`"),
                "{why}"
            );
        }
        assert_eq!(Pattern::new("  ").unwrap_err(), "empty pattern");
        assert_eq!(after_placeholder("CONST + X"), " + X");
        assert_eq!(after_placeholder("t::f"), "t::f");
    }

    #[test]
    fn generic_arguments_do_not_join_unrelated_tokens() {
        let p = "Tracked::assume_new";
        for src in [
            // another method of the same type
            "let t = Tracked::<u8>::other(); assume_new();",
            // another type's method, the pattern's type only an argument
            "let t = Vec::<Tracked<u8>>::assume_new();",
            "let t = <Vec<Tracked>>::assume_new();",
            "let t = <Foo<Tracked>>::assume_new();",
            // a trait's method on the type, not the type's own
            "let t = <Tracked<u8> as Default>::assume_new();",
            // generic arguments that never close
            "let t = Tracked::<u8; assume_new();",
            "let t = Tracked::<u8)::assume_new();",
            // the segments separated by anything but generic arguments
            "let t = Tracked; ::assume_new();",
            "let t = Tracked::x::assume_new();",
            // a comparison, not a turbofish, before a call's parenthesis
            "if assume_new < (x) {}",
            // a definition
            "fn assume_new() {}",
        ] {
            assert_eq!(hits(p, src), 0, "{src}");
        }
        assert_eq!(hits("A::b", "A::<T>::c(); b();"), 0);
        assert_eq!(hits("assume(", "if assume < (x) {}"), 0);
        // a pattern that writes generic arguments matches them as written
        assert_eq!(hits("Seq<u8>", "fn f(b: Seq<u64>, c: Seq<u8>) {}"), 1);
        assert_eq!(hits("A::<T>::b", "A::<T>::b(); A::<U>::b(); A::b();"), 1);
    }
}
