//! The types the rule can tell, and what methods of standard types return.

use super::names::{Def, ModId, Names};
use crate::parse::TypeTree;

/// A type, as far as it is known. References are dropped (a method call looks through them).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    /// Not known.
    Unknown,
    /// A struct or enum of the workspace and its type arguments.
    Of(usize, Vec<Ty>),
    /// A type outside the workspace, by its name; `Iter` is any iterator, `[]` an array or slice.
    Ext(String, Vec<Ty>),
    /// A tuple.
    Tuple(Vec<Ty>),
    /// A type parameter, `impl Trait` or `dyn Trait`: the workspace traits it has, and whether a bound could not be read.
    Bound(Vec<usize>, bool),
    /// Something called: what it returns.
    Fun(Box<Ty>),
}

impl Ty {
    /// `name<args>` outside the workspace.
    pub fn ext(name: &str, args: Vec<Self>) -> Self {
        Self::Ext(name.to_string(), args)
    }

    /// An iterator over `item`.
    pub fn iter(item: Self) -> Self {
        Self::ext("Iter", vec![item])
    }

    fn option(item: Self) -> Self {
        Self::ext("Option", vec![item])
    }

    fn arg(&self, i: usize) -> Self {
        match self {
            Self::Ext(_, a) | Self::Of(_, a) => a.get(i).cloned().unwrap_or(Self::Unknown),
            _ => Self::Unknown,
        }
    }

    /// What a called value of this type returns.
    pub fn returned(&self) -> Self {
        match self {
            Self::Fun(r) => (**r).clone(),
            _ => Self::Unknown,
        }
    }

    /// What `?` or `unwrap` gives.
    pub fn unwrapped(&self) -> Self {
        match self {
            Self::Ext(n, _) if n == "Option" || n == "Result" => self.arg(0),
            Self::Ext(n, _) if n == OTHER => self.clone(),
            _ => Self::Unknown,
        }
    }

    /// The item of iterating over it.
    pub fn item(&self) -> Self {
        match self {
            Self::Ext(n, _) if ["HashMap", "BTreeMap"].contains(&n.as_str()) => {
                Self::Tuple(vec![self.arg(0), self.arg(1)])
            }
            Self::Ext(n, _) if SEQS.contains(&n.as_str()) || n == "Option" => self.arg(0),
            Self::Ext(n, _) if n == OTHER => self.clone(),
            _ => Self::Unknown,
        }
    }

    /// The element `x[i]`: a range gives the sequence itself.
    pub fn indexed(&self, by_range: bool) -> Self {
        match self {
            Self::Ext(n, _) if n == "str" || n == "String" => Self::ext("str", Vec::new()),
            Self::Ext(n, _) if ["HashMap", "BTreeMap"].contains(&n.as_str()) => self.arg(1),
            _ if by_range => self.clone(),
            Self::Ext(n, _) if SEQS.contains(&n.as_str()) => self.arg(0),
            _ => Self::Unknown,
        }
    }

    /// Does it hold only types outside the workspace? Then no method of it gives a type of the workspace.
    pub fn outside(&self) -> bool {
        match self {
            Self::Ext(_, a) | Self::Tuple(a) => a.iter().all(Self::outside),
            Self::Unknown | Self::Of(..) | Self::Bound(..) | Self::Fun(_) => false,
        }
    }

    /// `self` with what it leaves open filled from `seen`.
    pub fn filled(self, seen: &Self) -> Self {
        let each = |a: Vec<Self>, b: &[Self]| {
            a.into_iter()
                .zip(b)
                .map(|(x, y)| x.filled(y))
                .collect::<Vec<_>>()
        };
        match (self, seen) {
            (Self::Unknown, s) => s.clone(),
            (Self::Ext(n, a), Self::Ext(m, b))
                if a.len() == b.len() && (n == *m || n == "[]" && m == "Vec") =>
            {
                Self::Ext(n, each(a, b))
            }
            (Self::Of(k, a), Self::Of(j, b)) if k == *j && a.len() == b.len() => {
                Self::Of(k, each(a, b))
            }
            (Self::Tuple(a), Self::Tuple(b)) if a.len() == b.len() => Self::Tuple(each(a, b)),
            (d, _) => d,
        }
    }

    /// The other type when this one is not known.
    pub fn or(self, other: Self) -> Self {
        match self {
            Self::Unknown => other,
            known => known,
        }
    }
}

/// Some type that holds none of the workspace's.
pub const OTHER: &str = "?";

/// Things that hold a sequence of one element type.
const SEQS: &[&str] = &[
    "Iter",
    "Vec",
    "[]",
    "VecDeque",
    "HashSet",
    "BTreeSet",
    "BinaryHeap",
    "LinkedList",
    "SmallVec",
];

/// Types a method call looks through when they lack the method.
pub const SMART: &[&str] = &[
    "Box",
    "Arc",
    "Rc",
    "Guard",
    "MutexGuard",
    "RwLockReadGuard",
    "RwLockWriteGuard",
    "Ref",
    "RefMut",
    "Cow",
    "Pin",
    "ManuallyDrop",
    "LazyLock",
];

/// Where a written type is read: its module, what `Self` is and what each type parameter stands for.
#[derive(Clone)]
pub struct Env {
    /// The module.
    pub module: ModId,
    /// `Self`.
    pub self_ty: Ty,
    /// Type parameters.
    pub params: Vec<(String, Ty)>,
}

impl Env {
    /// Type parameter `name`.
    pub fn param(&self, name: &str) -> Option<&Ty> {
        self.params
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .map(|(_, t)| t)
    }
}

/// The type `tree` in `env`.
pub fn read(names: &Names<'_>, env: &Env, tree: &TypeTree) -> Ty {
    read_at(names, env, tree, 0)
}

fn read_at(names: &Names<'_>, env: &Env, tree: &TypeTree, depth: usize) -> Ty {
    if depth > 8 {
        return Ty::Unknown;
    }
    let text = tree.text.as_str();
    let kids = || {
        tree.children
            .iter()
            .map(|c| read_at(names, env, c, depth + 1))
            .collect::<Vec<_>>()
    };
    let Some(ident) = &tree.ident else {
        if text.starts_with('&') || text.starts_with('*') {
            return kids().pop().unwrap_or(Ty::Unknown);
        }
        if text.starts_with('[') {
            return Ty::ext("[]", kids());
        }
        if text.starts_with('(') {
            let k = kids();
            // `(T)` is `T`.
            return if k.len() == 1 && !text.ends_with(",)") {
                k[0].clone()
            } else {
                Ty::Tuple(k)
            };
        }
        if let Some(bounds) = text
            .strip_prefix("impl")
            .or_else(|| text.strip_prefix("dyn"))
        {
            return bound(names, env, bounds, &kids());
        }
        if text.starts_with("fn(") || text.starts_with("unsafefn(") {
            return Ty::Fun(Box::new(if text.contains("->") {
                kids().pop().unwrap_or(Ty::Unknown)
            } else {
                Ty::Tuple(Vec::new())
            }));
        }
        return Ty::Unknown;
    };
    let path = text.split('<').next().unwrap_or(text);
    if path == "Self" {
        return env.self_ty.clone();
    }
    if let Some(t) = env.param(path) {
        return t.clone();
    }
    if let Some((first, rest)) = path.split_once("::")
        && let Some(base) = if first == "Self" {
            Some(&env.self_ty)
        } else {
            env.param(first)
        }
    {
        return if rest.contains("::") {
            Ty::Unknown
        } else {
            projected(names, base, rest)
        };
    }
    named(names, env, path, ident, &kids(), depth)
}

/// `base::name`, an associated type.
pub fn projected(names: &Names<'_>, base: &Ty, name: &str) -> Ty {
    match base {
        Ty::Of(k, args) => {
            let Some((tree, module)) = names.assoc.get(&(*k, name.to_string())) else {
                return Ty::Unknown;
            };
            let env = Env {
                module: module.clone(),
                self_ty: base.clone(),
                params: params_of(names, *k, args),
            };
            read(names, &env, tree)
        }
        Ty::Bound(traits, _) => {
            let mut found = Vec::new();
            for &t in &with_supers(names, traits) {
                let Some(bounds) = names.traits[t].assoc.get(name) else {
                    continue;
                };
                let mut open = false;
                for b in bounds {
                    match names.trait_named(&names.traits[t].module, b) {
                        Some(k) => found.push(k),
                        None => {
                            open |= names.path(&names.traits[t].module, b).is_empty()
                                && !STD_BOUNDS.contains(&b.as_str())
                        }
                    }
                }
                return Ty::Bound(found, open);
            }
            Ty::Unknown
        }
        _ => Ty::Unknown,
    }
}

/// Bounds of the standard library that need no import.
pub const STD_BOUNDS: &[&str] = &[
    "Send",
    "Sync",
    "Sized",
    "Copy",
    "Clone",
    "Unpin",
    "Default",
    "Ord",
    "PartialOrd",
    "Eq",
    "PartialEq",
    "Drop",
    "Into",
    "From",
    "TryFrom",
    "TryInto",
    "AsRef",
    "AsMut",
    "ToString",
    "Iterator",
    "IntoIterator",
    "DoubleEndedIterator",
    "ExactSizeIterator",
    "Extend",
    "FromIterator",
    "Fn",
    "FnMut",
    "FnOnce",
];

/// The type parameters of type `k` standing for `args`.
pub fn params_of(names: &Names<'_>, k: usize, args: &[Ty]) -> Vec<(String, Ty)> {
    let ps = &names.types[k].params;
    ps.iter()
        .enumerate()
        .map(|(i, p)| (p.clone(), args.get(i).cloned().unwrap_or(Ty::Unknown)))
        .collect()
}

/// `traits` and every workspace trait they extend.
pub fn with_supers(names: &Names<'_>, traits: &[usize]) -> Vec<usize> {
    let mut all = traits.to_vec();
    let mut i = 0;
    while i < all.len() {
        for &s in &names.traits[all[i]].supers {
            if !all.contains(&s) {
                all.push(s);
            }
        }
        i += 1;
    }
    all
}

/// The type of `impl Bounds` or `dyn Bounds`, or of a parameter with these bounds. `kids`: the types written in them.
fn bound(names: &Names<'_>, env: &Env, bounds: &str, kids: &[Ty]) -> Ty {
    let bounds = bounds.trim_start_matches('?');
    let head = bounds.split(['<', '(', '+']).next().unwrap_or(bounds);
    match head.rsplit("::").next().unwrap_or(head) {
        "Fn" | "FnMut" | "FnOnce" => {
            return Ty::Fun(Box::new(if bounds.contains("->") {
                kids.last().cloned().unwrap_or(Ty::Unknown)
            } else {
                Ty::Tuple(Vec::new())
            }));
        }
        "Iterator" | "IntoIterator" | "DoubleEndedIterator" | "ExactSizeIterator" => {
            return Ty::iter(kids.first().cloned().unwrap_or(Ty::Unknown));
        }
        _ => {}
    }
    let (mut traits, mut open) = (Vec::new(), false);
    for b in top_level(bounds) {
        one_bound(names, &env.module, b, &mut traits, &mut open);
    }
    Ty::Bound(traits, open)
}

/// Bounds split at their top-level `+`.
fn top_level(bounds: &str) -> Vec<&str> {
    let (mut out, mut depth, mut from) = (Vec::new(), 0i32, 0);
    let mut last = ' ';
    for (i, c) in bounds.char_indices() {
        match c {
            '<' | '(' => depth += 1,
            '>' if last != '-' => depth -= 1,
            ')' => depth -= 1,
            '+' if depth == 0 => {
                out.push(&bounds[from..i]);
                from = i + 1;
            }
            _ => {}
        }
        last = c;
    }
    out.push(&bounds[from..]);
    out.retain(|b| !b.is_empty() && !b.starts_with('\'') && !b.starts_with('?'));
    out
}

fn one_bound(names: &Names<'_>, module: &ModId, b: &str, traits: &mut Vec<usize>, open: &mut bool) {
    if let Some(k) = names.trait_named(module, b) {
        traits.push(k);
        return;
    }
    let path = b.split(['<', '(']).next().unwrap_or(b);
    let outside = STD_BOUNDS.contains(&path)
        || names
            .path(module, path)
            .iter()
            .any(|d| matches!(d, Def::Ext(_)));
    *open |= !outside;
}

/// The type of a parameter bound by each of `bounds` (each a list of bounds joined by `+`).
pub fn parameter(names: &Names<'_>, env: &Env, bounds: &[(String, Vec<TypeTree>)]) -> Ty {
    let (mut traits, mut open) = (Vec::new(), false);
    for (text, inner) in bounds {
        let kids: Vec<Ty> = inner.iter().map(|t| read(names, env, t)).collect();
        match bound(names, env, text, &kids) {
            Ty::Bound(t, o) => {
                traits.extend(t);
                open |= o;
            }
            Ty::Unknown => open = true,
            other => return other,
        }
    }
    Ty::Bound(traits, open)
}

fn named(names: &Names<'_>, env: &Env, path: &str, ident: &str, args: &[Ty], depth: usize) -> Ty {
    for d in names.path(&env.module, path) {
        match d {
            Def::Type(k) => return of_type(names, k, args.to_vec(), depth),
            Def::Ext(n) => return Ty::Ext(n, args.to_vec()),
            Def::Trait(k) => return Ty::Bound(vec![k], false),
            _ => {}
        }
    }
    if path.contains("::") || PLAIN.contains(&ident) {
        return if PLAIN.contains(&ident) {
            Ty::Ext(ident.to_string(), args.to_vec())
        } else {
            Ty::Unknown
        };
    }
    Ty::Unknown
}

/// Names of the standard prelude and primitive types.
const PLAIN: &[&str] = &[
    "Vec", "String", "Option", "Result", "Box", "str", "bool", "char", "u8", "u16", "u32", "u64",
    "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "f32", "f64",
];

/// Type `k` with `args`, aliases followed.
pub fn of_type(names: &Names<'_>, k: usize, args: Vec<Ty>, depth: usize) -> Ty {
    let item = &names.types[k];
    let Some(target) = &item.target else {
        return Ty::Of(k, args);
    };
    let env = Env {
        module: item.module.clone(),
        self_ty: Ty::Unknown,
        params: params_of(names, k, &args),
    };
    read_at(names, &env, target, depth + 1)
}

/// What the closure given to method `m` of a standard type `on` takes, per parameter.
pub fn closure_takes(on: &Ty, m: &str, first: &Ty) -> Vec<Ty> {
    let Ty::Ext(n, _) = on else { return Vec::new() };
    let item = on.item();
    match (n.as_str(), m) {
        ("Option", _) => vec![on.arg(0)],
        ("Result", "map_err" | "unwrap_or_else" | "or_else" | "is_err_and" | "inspect_err") => {
            vec![on.arg(1)]
        }
        ("Result", "map_or_else") => vec![on.arg(1)],
        ("Result", _) => vec![on.arg(0)],
        ("HashMap" | "BTreeMap", _) => vec![on.arg(0), on.arg(1)],
        ("Entry", _) => vec![on.arg(0)],
        (_, "fold" | "try_fold" | "scan") => vec![first.clone(), item],
        (
            _,
            "sort_by" | "sort_unstable_by" | "max_by" | "min_by" | "reduce" | "dedup_by"
            | "is_sorted_by" | "chunk_by",
        ) => {
            vec![item.clone(), item]
        }
        _ => vec![item],
    }
}

/// Integer and float names.
fn number(n: &str) -> bool {
    n.len() > 1
        && matches!(n.as_bytes()[0], b'u' | b'i' | b'f')
        && (n.ends_with("size") || n[1..].parse::<u32>().is_ok())
}

/// What method `m` of the type `on`, outside the workspace, returns. `args`: the arguments' types; `closure`: what
/// the last closure argument returns; `fish`: the turbofish type.
pub fn std_returns(on: &Ty, m: &str, args: &[Ty], closure: Option<&Ty>, fish: Option<Ty>) -> Ty {
    let outside = on.outside()
        && fish.is_none()
        && args.iter().all(Ty::outside)
        && closure.is_none_or(Ty::outside);
    // A method that changes only the error leaves the value of an outside result as it is.
    let value = m == "map_err" && matches!(on, Ty::Ext(n, _) if n == OTHER);
    match table(on, m, args, closure.unwrap_or(&Ty::Unknown), fish) {
        Ty::Unknown if outside || value => Ty::ext(OTHER, Vec::new()),
        t => t,
    }
}

/// [`std_returns`], for the methods it lists.
#[allow(
    clippy::too_many_lines,
    reason = "one table: a method, what it returns"
)]
fn table(on: &Ty, m: &str, args: &[Ty], closure: &Ty, fish: Option<Ty>) -> Ty {
    let Ty::Ext(n, _) = on else {
        return Ty::Unknown;
    };
    let n = n.as_str();
    let first = args.first().cloned().unwrap_or(Ty::Unknown);
    let plain = |s: &str| Ty::ext(s, Vec::new());
    match m {
        "clone" | "to_owned" | "borrow" | "borrow_mut" | "by_ref" | "as_slice" | "as_mut_slice"
        | "to_vec" | "into_boxed_slice" | "into_vec" => {
            return match n {
                "RefCell" => Ty::ext("Guard", vec![on.arg(0)]),
                _ => on.clone(),
            };
        }
        "to_string" => return plain("String"),
        "len" | "count" | "capacity" => return plain("usize"),
        "is_empty" | "contains" | "contains_key" | "any" | "all" | "is_some" | "is_none"
        | "is_ok" | "is_err" | "is_some_and" | "is_none_or" | "is_ok_and" | "starts_with"
        | "ends_with" | "eq" | "ne" | "lt" | "le" | "gt" | "ge" => return plain("bool"),
        _ => {}
    }
    match n {
        "Option" | "Result" => match m {
            "unwrap" | "expect" | "unwrap_or" | "unwrap_or_else" | "unwrap_or_default"
            | "get_or_insert" | "get_or_insert_with" | "insert" => on.arg(0),
            "ok_or" | "ok_or_else" => Ty::ext("Result", vec![on.arg(0), first.or(closure.clone())]),
            "ok" => Ty::option(on.arg(0)),
            "err" => Ty::option(on.arg(1)),
            "unwrap_err" | "expect_err" => on.arg(1),
            "map" => Ty::ext(n, vec![closure.clone(), on.arg(1)]),
            "map_err" => Ty::ext(n, vec![on.arg(0), closure.clone()]),
            "and_then" | "map_or_else" => closure.clone(),
            "map_or" => first.filled(closure),
            "and" => first,
            "iter" | "iter_mut" | "into_iter" => Ty::iter(on.arg(0)),
            "flatten" => on.arg(0),
            "zip" => Ty::option(Ty::Tuple(vec![on.arg(0), first.unwrapped()])),
            "transpose" => {
                let inner = on.arg(0);
                match &inner {
                    Ty::Ext(o, _) if o == "Result" => {
                        Ty::ext("Result", vec![Ty::option(inner.arg(0)), inner.arg(1)])
                    }
                    Ty::Ext(o, _) if o == "Option" => {
                        Ty::option(Ty::ext("Result", vec![inner.arg(0), on.arg(1)]))
                    }
                    _ => Ty::Unknown,
                }
            }
            "as_ref" | "as_mut" | "as_deref" | "as_deref_mut" | "cloned" | "copied" | "take"
            | "filter" | "or" | "or_else" | "xor" | "inspect" | "replace" | "inspect_err" => {
                on.clone()
            }
            _ => Ty::Unknown,
        },
        "HashMap" | "BTreeMap" => match m {
            "get" | "get_mut" | "remove" | "insert" => Ty::option(on.arg(1)),
            "keys" | "into_keys" => Ty::iter(on.arg(0)),
            "values" | "values_mut" | "into_values" => Ty::iter(on.arg(1)),
            "iter" | "iter_mut" | "into_iter" | "drain" | "range" => Ty::iter(on.item()),
            "first_key_value" | "last_key_value" | "pop_first" | "pop_last" | "remove_entry"
            | "get_key_value" => Ty::option(on.item()),
            "entry" => Ty::ext("Entry", vec![on.arg(1)]),
            _ => Ty::Unknown,
        },
        "Entry" => match m {
            "or_insert" | "or_insert_with" | "or_default" => on.arg(0),
            "and_modify" => on.clone(),
            _ => Ty::Unknown,
        },
        "Mutex" | "RwLock" => match m {
            "lock" | "read" | "write" | "try_lock" => Ty::ext(
                "Result",
                vec![Ty::ext("Guard", vec![on.arg(0)]), Ty::Unknown],
            ),
            "into_inner" | "get_mut" => Ty::ext("Result", vec![on.arg(0), Ty::Unknown]),
            _ => Ty::Unknown,
        },
        "PoisonError" => {
            if m == "into_inner" {
                on.arg(0)
            } else {
                Ty::Unknown
            }
        }
        "Condvar" => {
            if m == "wait" {
                Ty::ext("Result", vec![first, Ty::Unknown])
            } else {
                Ty::Unknown
            }
        }
        "OnceLock" | "OnceCell" => match m {
            "get" => Ty::option(on.arg(0)),
            "get_or_init" => on.arg(0).or(closure.clone()),
            _ => Ty::Unknown,
        },
        "RefCell" | "Cell" => {
            if m == "into_inner" || m == "get" || m == "take" || m == "replace" {
                on.arg(0)
            } else {
                Ty::Unknown
            }
        }
        "str" | "String" => match m {
            "chars" => Ty::iter(plain("char")),
            "bytes" => Ty::iter(plain("u8")),
            "char_indices" => Ty::iter(Ty::Tuple(vec![plain("usize"), plain("char")])),
            "lines" | "split" | "split_whitespace" | "rsplit" | "splitn" | "rsplitn"
            | "split_terminator" => Ty::iter(plain("str")),
            "as_bytes" | "into_bytes" => Ty::ext("Vec", vec![plain("u8")]),
            "parse" => Ty::ext("Result", vec![fish.unwrap_or(Ty::Unknown), Ty::Unknown]),
            "find" | "rfind" => Ty::option(plain("usize")),
            "strip_prefix" | "strip_suffix" | "get" => Ty::option(plain("str")),
            "split_once" | "rsplit_once" => Ty::option(Ty::Tuple(vec![plain("str"), plain("str")])),
            "split_at" => Ty::Tuple(vec![plain("str"), plain("str")]),
            "pop" => Ty::option(plain("char")),
            _ => plain("str"),
        },
        _ if number(n) || n == "bool" || n == "char" => match m {
            "then" | "then_some" => Ty::option(first.or(closure.clone())),
            "to_le_bytes" | "to_be_bytes" | "to_ne_bytes" => Ty::ext("[]", vec![plain("u8")]),
            _ if m.starts_with("checked_") => Ty::option(on.clone()),
            _ => on.clone(),
        },
        _ if SEQS.contains(&n) => sequence(on, m, &first, closure, fish),
        _ => Ty::Unknown,
    }
}

/// [`std_returns`] of a vector, slice, set or iterator.
fn sequence(on: &Ty, m: &str, first: &Ty, closure: &Ty, fish: Option<Ty>) -> Ty {
    let item = on.item();
    let count = || Ty::ext("usize", Vec::new());
    match m {
        "iter" | "iter_mut" | "into_iter" | "drain" | "splice" | "union" | "intersection"
        | "difference" => Ty::iter(item),
        "map" => Ty::iter(closure.clone()),
        "enumerate" => Ty::iter(Ty::Tuple(vec![count(), item])),
        "zip" => Ty::iter(Ty::Tuple(vec![item, first.item()])),
        "filter_map" | "flat_map" | "map_while" => Ty::iter(match closure {
            Ty::Ext(n, _) if n == "Result" => closure.unwrapped(),
            _ => closure.item(),
        }),
        "flatten" => Ty::iter(match &item {
            Ty::Ext(n, _) if n == "Result" => item.unwrapped(),
            _ => item.item(),
        }),
        "find_map" => closure.clone(),
        "get" | "get_mut" | "first" | "last" | "first_mut" | "last_mut" | "pop" | "pop_front"
        | "pop_back" | "front" | "back" | "front_mut" | "back_mut" | "next" | "next_back"
        | "nth" | "min" | "max" | "min_by" | "max_by" | "min_by_key" | "max_by_key" | "find"
        | "peek" | "peek_mut" | "reduce" | "take" | "pop_first" | "pop_last"
            if !(matches!(on, Ty::Ext(n, _) if n == "Iter") && m == "take") =>
        {
            Ty::option(item)
        }
        "position" | "rposition" => Ty::option(count()),
        "binary_search" | "binary_search_by" | "binary_search_by_key" => {
            Ty::ext("Result", vec![count(), count()])
        }
        "remove" | "swap_remove" if matches!(on, Ty::Ext(n, _) if n == "Vec") => item,
        "chunks" | "windows" | "chunks_exact" | "chunks_mut" | "chunks_exact_mut" | "split"
        | "rchunks" => Ty::iter(Ty::ext("[]", vec![item])),
        "split_at" | "split_at_mut" => Ty::Tuple(vec![on.clone(), on.clone()]),
        "split_first" | "split_last" => {
            Ty::option(Ty::Tuple(vec![item.clone(), Ty::ext("[]", vec![item])]))
        }
        "split_off" => on.clone(),
        "concat" => item,
        "join" => match &item {
            Ty::Ext(n, _) if n == "str" || n == "String" => Ty::ext("String", Vec::new()),
            _ => Ty::Unknown,
        },
        "fold" => first.clone().filled(closure),
        "sum" | "product" => fish.unwrap_or(item),
        "partition" => Ty::Tuple(vec![
            Ty::ext("Vec", vec![item.clone()]),
            Ty::ext("Vec", vec![item]),
        ]),
        "unzip" => match &item {
            Ty::Tuple(t) if t.len() == 2 => Ty::Tuple(vec![
                Ty::ext("Vec", vec![t[0].clone()]),
                Ty::ext("Vec", vec![t[1].clone()]),
            ]),
            _ => Ty::Unknown,
        },
        "collect" => collected(fish, &item),
        "filter" | "skip" | "take" | "rev" | "chain" | "step_by" | "peekable" | "cloned"
        | "copied" | "inspect" | "skip_while" | "take_while" | "fuse" | "cycle" | "as_ref"
        | "as_mut" => on.clone(),
        _ => Ty::Unknown,
    }
}

/// What `collect::<fish>()` of `item`s is: a hole in the written type is filled from the items.
pub fn collected(target: Option<Ty>, item: &Ty) -> Ty {
    match target {
        Some(Ty::Ext(n, a)) if (n == "Result" || n == "Option") && !a.is_empty() => {
            let mut a = a;
            a[0] = collected(Some(a[0].clone()), &item.unwrapped());
            Ty::Ext(n, a)
        }
        Some(Ty::Ext(n, a))
            if SEQS.contains(&n.as_str()) && a.iter().all(|t| *t == Ty::Unknown) =>
        {
            Ty::Ext(n, vec![item.clone()])
        }
        Some(Ty::Ext(n, a))
            if (n == "HashMap" || n == "BTreeMap") && a.iter().all(|t| *t == Ty::Unknown) =>
        {
            match item {
                Ty::Tuple(kv) => Ty::Ext(n, kv.clone()),
                _ => Ty::Ext(n, a),
            }
        }
        Some(t) => t,
        None => Ty::Unknown,
    }
}
