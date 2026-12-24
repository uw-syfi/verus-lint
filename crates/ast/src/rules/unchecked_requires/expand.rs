//! `macro_rules!` of the workspace written out at the place that calls them, so that the calls they make can be settled.
//!
//! A subset of what the compiler does: rules are tried in order, a repetition takes as much as it can, and a fragment
//! (`$x:ty`) is read by the parser. A macro that needs more is not written out ([`Macro::expand`] gives `None`), nor is one
//! whose own names could be taken for those of its arguments: the compiler keeps the two apart, the text does not.

use super::calls::Texts;
use crate::parse::{ParsedFile, Tok, TokKind};
use crate::rules::no_feature_cfg_in_verus::match_delim;
use proc_macro2::{Delimiter, Group, Ident, Punct, Spacing, Span, TokenStream, TokenTree};
use std::collections::{HashMap, HashSet};
use verus_syn::parse::{Parse, ParseStream, Parser};

/// One `macro_rules!`.
pub struct Macro {
    /// The crate that defines it, and that crate's name as a path writes it.
    pub crate_index: usize,
    /// See `crate_index`.
    pub crate_name: String,
    /// The text between its outer braces.
    pub text: String,
}

/// The `macro_rules!` of the workspace's shipped code, by name.
#[derive(Default)]
pub struct Macros<'a> {
    by_name: HashMap<&'a str, Vec<Macro>>,
    /// The other names that a `use .. as` gives them.
    renames: HashMap<&'a str, &'a str>,
}

/// What a fragment or a repetition of a rule took.
#[derive(Clone)]
enum Taken {
    One(TokenStream),
    Many(Vec<HashMap<String, Self>>),
}

type Binds = HashMap<String, Taken>;

fn trees(ts: TokenStream) -> Vec<TokenTree> {
    ts.into_iter().collect()
}

fn is(t: Option<&TokenTree>, c: char) -> bool {
    matches!(t, Some(TokenTree::Punct(p)) if p.as_char() == c)
}

fn group(t: Option<&TokenTree>, d: Delimiter) -> Option<&Group> {
    match t {
        Some(TokenTree::Group(g)) if g.delimiter() == d => Some(g),
        _ => None,
    }
}

/// The text between tokens `open` and `close` of `source`.
pub fn between<'s>(source: &'s str, open: &Tok, close: &Tok) -> &'s str {
    let at = |t: &Tok| -> usize {
        let mut from = 0;
        for _ in 1..t.line {
            from += source[from..].find('\n').map_or(0, |n| n + 1);
        }
        let col = t.col as usize - 1;
        from + source[from..]
            .char_indices()
            .nth(col)
            .map_or(source.len() - from, |(i, _)| i)
    };
    source.get(at(open) + 1..at(close)).unwrap_or("")
}

impl<'a> Macros<'a> {
    /// Every `macro_rules!` of `files` outside test code; `name` gives a crate's name, `texts` the files' text.
    pub fn new(files: &'a [ParsedFile], name: impl Fn(usize) -> String, texts: &Texts<'_>) -> Self {
        let mut out: HashMap<&'a str, Vec<Macro>> = HashMap::new();
        for f in files.iter().filter(|f| !f.is_test_file) {
            let Some(crate_index) = f.crate_index else {
                continue;
            };
            let toks = &f.tokens;
            for k in 0..toks.len().saturating_sub(3) {
                if toks[k].is_ident("macro_rules")
                    && toks[k + 1].is_punct("!")
                    && toks[k + 2].kind == TokKind::Ident
                    && !f.is_test_line(toks[k].line)
                    && let Some(close) = match_delim(toks, k + 3)
                {
                    out.entry(&toks[k + 2].text).or_default().push(Macro {
                        crate_index,
                        crate_name: name(crate_index).replace('-', "_"),
                        text: between(texts.of(f), &toks[k + 3], &toks[close]).to_string(),
                    });
                }
            }
        }
        let mut renames: HashMap<&'a str, &'a str> = HashMap::new();
        let mut more = true;
        while more {
            more = false;
            for r in files.iter().flat_map(|f| &f.use_renames) {
                let known =
                    out.contains_key(r.name.as_str()) || renames.contains_key(r.name.as_str());
                if known && !out.contains_key(r.rename.as_str()) {
                    more |= renames.insert(&r.rename, &r.name).is_none();
                }
            }
        }
        Self {
            by_name: out,
            renames,
        }
    }

    /// Their names.
    pub fn names(&self) -> impl Iterator<Item = &'a str> {
        self.by_name.keys().chain(self.renames.keys()).copied()
    }

    /// Is one of them called `name`?
    pub fn has(&self, name: &str) -> bool {
        self.by_name.contains_key(name) || self.renames.contains_key(name)
    }

    /// The macros called `name` that code of crate `c` may mean: its own before those of others.
    pub fn named(&self, name: &str, c: usize) -> Vec<&Macro> {
        let mut name = name;
        for _ in 0..8 {
            name = self.renames.get(name).copied().unwrap_or(name);
        }
        let all = self.by_name.get(name).map_or(&[][..], Vec::as_slice);
        let own: Vec<_> = all.iter().filter(|m| m.crate_index == c).collect();
        if own.is_empty() {
            all.iter().collect()
        } else {
            own
        }
    }
}

impl Macro {
    /// May it write an impl of the trait `name`? By the words after an `impl` in its text: the name, or a parameter.
    pub fn implements(&self, name: &str) -> bool {
        self.text.split("impl").skip(1).any(|rest| {
            let head = rest.split('{').next().unwrap_or(rest);
            let of = head.split(" for ").next().unwrap_or(head);
            let mut words = of.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '$'));
            head.contains(" for ")
                && words.any(|w| w == name || w.starts_with('$') && w != "$crate")
        })
    }

    /// What its call with `input` in crate `c` writes. `None`: not known.
    pub fn expand(&self, c: usize, input: &TokenStream) -> Option<TokenStream> {
        let text = trees(self.text.parse().ok()?);
        let input = trees(input.clone());
        for rule in text.split(|t| is(Some(t), ';')) {
            let [TokenTree::Group(pattern), .., TokenTree::Group(body)] = rule else {
                continue;
            };
            let pattern = trees(pattern.stream());
            let mut binds = Binds::new();
            if take(&pattern, &input, &mut binds) != Some(input.len()) {
                continue;
            }
            let body = trees(body.stream());
            if !values(&body).is_disjoint(&values(&input)) {
                return None;
            }
            let own = if self.crate_index == c {
                "crate"
            } else {
                &self.crate_name
            };
            return write(&body, &binds, own);
        }
        None
    }
}

/// The names that `ts` uses as values: not a field, a call, a macro, a path or a macro's parameter.
fn values(ts: &[TokenTree]) -> HashSet<String> {
    let mut out = HashSet::new();
    for (i, t) in ts.iter().enumerate() {
        let before = i.checked_sub(1).and_then(|j| ts.get(j));
        let next = ts.get(i + 1);
        match t {
            TokenTree::Group(g) => out.extend(values(&trees(g.stream()))),
            TokenTree::Ident(id) => {
                let name = id.to_string();
                let path = |a: Option<&TokenTree>, b: Option<&TokenTree>| is(a, ':') && is(b, ':');
                let two = i.checked_sub(2).and_then(|j| ts.get(j));
                if name.starts_with(|c: char| c.is_lowercase() || c == '_')
                    && !is(before, '.')
                    && !is(before, '$')
                    && !is(next, '!')
                    && group(next, Delimiter::Parenthesis).is_none()
                    && !path(before, two)
                    && !path(next, ts.get(i + 2))
                    && verus_syn::parse_str::<Ident>(&name).is_ok()
                {
                    out.insert(name);
                }
            }
            _ => {}
        }
    }
    out
}

/// How many trees of `input` a `T` at its start is.
fn prefix(
    input: &[TokenTree],
    read: impl Fn(ParseStream<'_>) -> verus_syn::Result<()>,
) -> Option<usize> {
    let rest = |i: ParseStream<'_>| {
        read(i)?;
        i.parse::<TokenStream>()
    };
    let rest = rest.parse2(input.iter().cloned().collect()).ok()?;
    input.len().checked_sub(rest.into_iter().count())
}

fn one<T: Parse>(i: ParseStream<'_>) -> verus_syn::Result<()> {
    i.parse::<T>().map(|_| ())
}

/// How many trees of `input` the fragment `kind` takes.
fn fragment(kind: &str, input: &[TokenTree]) -> Option<usize> {
    match kind {
        "tt" => (!input.is_empty()).then_some(1),
        "ident" => matches!(input.first(), Some(TokenTree::Ident(i)) if i != "_").then_some(1),
        "ty" => prefix(input, one::<verus_syn::Type>),
        "expr" => prefix(input, one::<verus_syn::Expr>),
        "path" => prefix(input, one::<verus_syn::Path>),
        "literal" => prefix(input, one::<verus_syn::Lit>),
        "lifetime" => prefix(input, one::<verus_syn::Lifetime>),
        "vis" => prefix(input, one::<verus_syn::Visibility>),
        "block" => prefix(input, one::<verus_syn::Block>),
        "item" => prefix(input, one::<verus_syn::Item>),
        "meta" => prefix(input, one::<verus_syn::Meta>),
        "pat" | "pat_param" => prefix(input, |i| {
            verus_syn::Pat::parse_multi_with_leading_vert(i).map(|_| ())
        }),
        _ => None,
    }
}

/// A repetition `$( .. ) sep op` whose `$` is at `at`: what it repeats, its separator, its operator and where it ends.
fn repetition(
    ts: &[TokenTree],
    at: usize,
) -> Option<(Vec<TokenTree>, Option<TokenTree>, char, usize)> {
    let inner = trees(group(ts.get(at + 1), Delimiter::Parenthesis)?.stream());
    let op = |i: usize| match ts.get(i) {
        Some(TokenTree::Punct(p)) if "*+?".contains(p.as_char()) => Some(p.as_char()),
        _ => None,
    };
    if let Some(o) = op(at + 2) {
        return Some((inner, None, o, at + 3));
    }
    Some((inner, ts.get(at + 2).cloned(), op(at + 3)?, at + 4))
}

/// Match `pattern` against the start of `input`: how many of its trees it took.
fn take(pattern: &[TokenTree], input: &[TokenTree], binds: &mut Binds) -> Option<usize> {
    let (mut p, mut i) = (0, 0);
    while p < pattern.len() {
        if is(pattern.get(p), '$') {
            if let Some(TokenTree::Ident(name)) = pattern.get(p + 1)
                && is(pattern.get(p + 2), ':')
                && let Some(TokenTree::Ident(kind)) = pattern.get(p + 3)
            {
                let kind = kind.to_string();
                let n = fragment(&kind, &input[i..])?;
                let mut got: TokenStream = input[i..i + n].iter().cloned().collect();
                if kind == "expr" {
                    // It stays one expression whatever stands around it.
                    got = TokenTree::Group(Group::new(Delimiter::None, got)).into();
                }
                binds.insert(name.to_string(), Taken::One(got));
                (p, i) = (p + 4, i + n);
                continue;
            }
            let (inner, sep, op, next) = repetition(pattern, p)?;
            let mut rounds = Vec::new();
            let mut from = i;
            while from < input.len() || rounds.is_empty() {
                let mut round = Binds::new();
                let Some(n) = take(&inner, &input[from..], &mut round).filter(|&n| n > 0) else {
                    break;
                };
                rounds.push(round);
                i = from + n;
                from = i;
                if op == '?' {
                    break;
                }
                if let Some(sep) = &sep {
                    if input.get(i).map(ToString::to_string) != Some(sep.to_string()) {
                        break;
                    }
                    from = i + 1;
                }
            }
            if op == '+' && rounds.is_empty() {
                return None;
            }
            for name in parameters(&inner) {
                binds.insert(name, Taken::Many(rounds.clone()));
            }
            p = next;
            continue;
        }
        let same = match (&pattern[p], input.get(i)?) {
            (TokenTree::Group(a), TokenTree::Group(b)) => {
                let (a_in, b_in) = (trees(a.stream()), trees(b.stream()));
                a.delimiter() == b.delimiter() && take(&a_in, &b_in, binds) == Some(b_in.len())
            }
            (a, b) => a.to_string() == b.to_string(),
        };
        if !same {
            return None;
        }
        (p, i) = (p + 1, i + 1);
    }
    Some(i)
}

/// The parameters `$x:kind` that `pattern` declares.
fn parameters(pattern: &[TokenTree]) -> Vec<String> {
    let mut out = Vec::new();
    for (i, t) in pattern.iter().enumerate() {
        match t {
            TokenTree::Group(g) => out.extend(parameters(&trees(g.stream()))),
            TokenTree::Ident(n)
                if i > 0 && is(pattern.get(i - 1), '$') && is(pattern.get(i + 1), ':') =>
            {
                out.push(n.to_string());
            }
            _ => {}
        }
    }
    out
}

/// The parameters `$x` that `body` uses.
fn used(body: &[TokenTree]) -> Vec<String> {
    let mut out = Vec::new();
    for (i, t) in body.iter().enumerate() {
        match t {
            TokenTree::Group(g) => out.extend(used(&trees(g.stream()))),
            TokenTree::Ident(n) if i > 0 && is(body.get(i - 1), '$') => out.push(n.to_string()),
            _ => {}
        }
    }
    out
}

/// `body` with its parameters filled; `own`: what `$crate` is.
fn write(body: &[TokenTree], binds: &Binds, own: &str) -> Option<TokenStream> {
    let mut out: Vec<TokenTree> = Vec::new();
    let mut i = 0;
    while i < body.len() {
        match &body[i] {
            TokenTree::Punct(p) if p.as_char() == '$' => {
                if let Some(TokenTree::Ident(name)) = body.get(i + 1) {
                    i += 2;
                    if name == "crate" {
                        out.push(Ident::new(own, Span::call_site()).into());
                        continue;
                    }
                    let Taken::One(got) = binds.get(&name.to_string())? else {
                        return None;
                    };
                    out.extend(got.clone());
                    continue;
                }
                let (inner, sep, _, next) = repetition(body, i)?;
                let rounds = used(&inner).into_iter().find_map(|n| match binds.get(&n) {
                    Some(Taken::Many(r)) => Some(r),
                    _ => None,
                })?;
                for (k, round) in rounds.iter().enumerate() {
                    if k > 0 {
                        out.extend(sep.clone());
                    }
                    let mut here = binds.clone();
                    here.extend(round.iter().map(|(n, t)| (n.clone(), t.clone())));
                    out.extend(write(&inner, &here, own)?);
                }
                i = next;
                continue;
            }
            TokenTree::Group(g) => {
                let inner = write(&trees(g.stream()), binds, own)?;
                out.push(Group::new(g.delimiter(), inner).into());
            }
            TokenTree::Punct(p) => {
                // `'a` and `::` stay joined.
                let joint = p.spacing() == Spacing::Joint;
                let mut q = Punct::new(
                    p.as_char(),
                    if joint {
                        Spacing::Joint
                    } else {
                        Spacing::Alone
                    },
                );
                q.set_span(p.span());
                out.push(q.into());
            }
            t => out.push(t.clone()),
        }
        i += 1;
    }
    Some(out.into_iter().collect())
}
