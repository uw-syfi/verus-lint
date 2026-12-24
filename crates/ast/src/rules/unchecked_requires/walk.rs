//! The calls of code Verus does not check, each settled by what is written: names, imports, declared types.

use super::Needs;
use super::names::{Def, Names};
use super::types::{
    Env, OTHER, SMART, STD_BOUNDS, Ty, closure_takes, collected, of_type, parameter, params_of,
    projected, read, std_returns, with_supers,
};
use crate::parse::{ParsedFile, type_tree};
use crate::rules::no_feature_cfg_in_verus::verus_bodies;
use proc_macro2::{Span, TokenStream, TokenTree};
use quote::ToTokens;
use std::collections::HashMap;
use verus_syn::parse::Parser;
use verus_syn::spanned::Spanned;
use verus_syn::{Expr, GenericArgument, Item, Pat, PathArguments, Stmt, Type, TypeParamBound};

/// One place that calls (or names) a function with a `requires`, or may.
pub struct Place {
    /// Line and column.
    pub at: (u32, u32),
    /// The functions: the callee (its `cfg` twins too), or every function it may be.
    pub fns: Vec<usize>,
    /// Which one is not known: why.
    pub open: Option<String>,
    /// Named without being called.
    pub value: bool,
    /// The function it is in.
    pub caller: String,
}

/// What a call reaches.
enum Found {
    /// These functions of the workspace, on this type.
    Fns(Vec<usize>, Ty),
    /// Nothing of the workspace.
    Outside(Ty),
    /// Not known.
    Open(String),
}

/// Walks one file.
pub struct Walk<'n, 'a> {
    /// The workspace's names.
    pub names: &'n Names<'a>,
    /// What each function requires.
    pub needs: &'n Needs<'a>,
    /// The file.
    pub file: &'a ParsedFile,
    /// Verus compiles its crate.
    pub verified: bool,
    /// `verus!` bodies may hold code Verus does not check.
    pub inside: bool,
    /// Where it may call or name a function with a clause.
    pub uses: Vec<(u32, u32)>,
    /// Where types are read.
    pub env: Env,
    /// Local names, innermost scope last.
    pub locals: Vec<HashMap<String, Ty>>,
    /// The enclosing function.
    pub caller: String,
    /// What was found.
    pub out: Vec<Place>,
}

/// What encloses an item.
#[derive(Clone, Copy)]
struct Ctx {
    in_verus: bool,
    /// In an item marked `verifier::external`.
    external: bool,
}

fn pos(s: Span) -> (u32, u32) {
    let p = s.start();
    (
        u32::try_from(p.line).unwrap_or(u32::MAX),
        u32::try_from(p.column + 1).unwrap_or(u32::MAX),
    )
}

fn text(t: &impl ToTokens) -> String {
    t.to_token_stream()
        .to_string()
        .chars()
        .filter(|c| !c.is_whitespace())
        .collect()
}

/// Is an item with these attributes one Verus skips, or whose body it takes on faith?
fn skipped(attrs: &[verus_syn::Attribute], body: bool) -> bool {
    attrs.iter().any(|a| {
        let t = text(&a.meta);
        let t = t.replace("verifier(", "verifier::");
        t.contains("verifier::external_body") && body
            || t.ends_with("verifier::external")
            || t.contains("verifier::external)")
            || t.starts_with("cfg(") && t.contains("not(verus_")
    })
}

fn tests_only(attrs: &[verus_syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        let t = text(&a.meta);
        t == "cfg(test)" || t == "test" || t.ends_with("::test") || t.starts_with("test_case")
    })
}

/// The type arguments written in `a`.
fn written(a: &PathArguments) -> Vec<&Type> {
    match a {
        PathArguments::AngleBracketed(a) => a
            .args
            .iter()
            .filter_map(|g| match g {
                GenericArgument::Type(t) => Some(t),
                _ => None,
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// What a smart pointer holds, through as many as there are.
fn peel(ty: &Ty) -> Ty {
    let mut t = ty;
    while let Ty::Ext(n, a) = t
        && SMART.contains(&n.as_str())
        && !a.is_empty()
    {
        t = &a[0];
    }
    t.clone()
}

impl Walk<'_, '_> {
    /// The source with the inside of every function body blank that holds none of `uses`, and that of every `verus!`
    /// body when Verus checks all of it; each other character stays at its place.
    fn needed_source(&self) -> String {
        let f = self.file;
        let at = |t: &crate::parse::Tok| (t.line, t.col);
        let bodies = f.fns.iter().filter_map(|g| g.body_span);
        let mut blank: Vec<_> = bodies
            .filter(|&(open, close)| !self.used_in(open, close))
            .collect();
        if !self.inside {
            let bodies = verus_bodies(&f.tokens).into_iter();
            blank.extend(bodies.map(|(open, close)| (at(&f.tokens[open]), at(&f.tokens[close]))));
        }
        blank.sort_unstable();
        let mut blank = blank.into_iter();
        let mut next = blank.next();
        let mut out = String::with_capacity(f.source.len());
        let (mut line, mut col) = (1u32, 1u32);
        for c in f.source.chars() {
            // Spans nest and never cross, outer ones first: one that ends here or before is done.
            while next.is_some_and(|(_, close)| close <= (line, col)) {
                next = blank.next();
            }
            let hidden = next.is_some_and(|(open, _)| open < (line, col));
            out.push(if hidden && c != '\n' { ' ' } else { c });
            if c == '\n' {
                (line, col) = (line + 1, 1);
            } else if c != '\u{feff}' || (line, col) != (1, 1) {
                col += 1;
            }
        }
        out
    }

    /// Is one of `uses` between two positions?
    fn used_in(&self, open: (u32, u32), close: (u32, u32)) -> bool {
        self.uses.iter().any(|&u| open < u && u < close)
    }

    /// Walk the whole file.
    pub fn file(&mut self) -> Result<(), String> {
        let text = self.needed_source();
        let text = text.strip_prefix('\u{feff}').unwrap_or(&text);
        let f = verus_syn::parse_file(text).map_err(|e| e.to_string())?;
        self.items(
            &f.items,
            Ctx {
                in_verus: false,
                external: false,
            },
        );
        Ok(())
    }

    fn items(&mut self, items: &[Item], cx: Ctx) {
        for i in items {
            self.item(i, cx);
        }
    }

    fn item(&mut self, i: &Item, cx: Ctx) {
        match i {
            Item::Fn(f) => self.function(&f.attrs, &f.sig, Some(&f.block), None, cx),
            Item::Impl(i) if !tests_only(&i.attrs) => self.an_impl(i, cx),
            Item::Trait(t) if !tests_only(&t.attrs) => {
                let cx = Ctx {
                    external: cx.external || skipped(&t.attrs, false),
                    ..cx
                };
                let me = self
                    .names
                    .trait_named(&self.env.module, &t.ident.to_string());
                let env = self.env.clone();
                self.env.self_ty = Ty::Bound(me.into_iter().collect(), me.is_none());
                self.generics(&t.generics);
                for it in &t.items {
                    if let verus_syn::TraitItem::Fn(f) = it {
                        self.function(
                            &f.attrs,
                            &f.sig,
                            f.default.as_ref(),
                            Some(&t.ident.to_string()),
                            cx,
                        );
                    }
                }
                self.env = env;
            }
            Item::Mod(m) if !tests_only(&m.attrs) => {
                let Some((_, items)) = &m.content else { return };
                let cx = Ctx {
                    external: cx.external || skipped(&m.attrs, false),
                    ..cx
                };
                let env = self.env.clone();
                let module = &mut self.env.module.1;
                *module = if module.is_empty() {
                    m.ident.to_string()
                } else {
                    format!("{module}::{}", m.ident)
                };
                self.items(items, cx);
                self.env = env;
            }
            Item::Macro(m)
                if m.mac
                    .path
                    .segments
                    .last()
                    .is_some_and(|s| s.ident == "verus") =>
            {
                if self.inside
                    && let Ok(f) = verus_syn::parse2::<verus_syn::File>(m.mac.tokens.clone())
                {
                    self.items(
                        &f.items,
                        Ctx {
                            in_verus: true,
                            ..cx
                        },
                    );
                }
            }
            Item::Macro(m) if !tests_only(&m.attrs) => {
                let name = m
                    .ident
                    .as_ref()
                    .map_or_else(|| text(&m.mac.path), |i| format!("macro {i}"));
                self.caller = name;
                self.tokens(&m.mac.tokens);
            }
            Item::Const(c) if self.judged(cx, &c.attrs) => {
                self.caller = c.ident.to_string();
                if let Some(e) = &c.expr {
                    self.expr(e, None);
                }
            }
            Item::Static(c) if self.judged(cx, &c.attrs) => {
                self.caller = c.ident.to_string();
                if let Some(e) = &c.expr {
                    self.expr(e, None);
                }
            }
            _ => {}
        }
    }

    /// Is a body with these attributes code Verus does not check (and no test)?
    fn judged(&self, cx: Ctx, attrs: &[verus_syn::Attribute]) -> bool {
        !tests_only(attrs)
            && (!self.verified || !cx.in_verus || cx.external || skipped(attrs, true))
    }

    fn an_impl(&mut self, i: &verus_syn::ItemImpl, cx: Ctx) {
        let cx = Ctx {
            external: cx.external || skipped(&i.attrs, false),
            ..cx
        };
        let env = self.env.clone();
        self.generics(&i.generics);
        self.env.self_ty = self.read(&i.self_ty);
        let owner = type_tree(&i.self_ty)
            .ident
            .unwrap_or_else(|| text(&i.self_ty));
        for it in &i.items {
            match it {
                verus_syn::ImplItem::Fn(f) => {
                    self.function(&f.attrs, &f.sig, Some(&f.block), Some(&owner), cx);
                }
                verus_syn::ImplItem::Const(c) if self.judged(cx, &c.attrs) => {
                    self.caller = format!("{owner}::{}", c.ident);
                    self.maybe(c.expr.as_deref());
                }
                _ => {}
            }
        }
        self.env = env;
    }

    /// Bring type parameters into scope with their bounds.
    fn generics(&mut self, g: &verus_syn::Generics) {
        let mut bounds: Vec<(String, Vec<&TypeParamBound>)> = Vec::new();
        for p in g.type_params() {
            bounds.push((p.ident.to_string(), p.bounds.iter().collect()));
        }
        let mut others: Vec<(String, Vec<&TypeParamBound>)> = Vec::new();
        for w in g.where_clause.iter().flat_map(|w| &w.predicates) {
            let verus_syn::WherePredicate::Type(t) = w else {
                continue;
            };
            let on = text(&t.bounded_ty);
            let list = if bounds.iter().any(|(n, _)| *n == on) {
                &mut bounds
            } else {
                &mut others
            };
            match list.iter_mut().find(|(n, _)| *n == on) {
                Some((_, b)) => b.extend(&t.bounds),
                None => list.push((on, t.bounds.iter().collect())),
            }
        }
        // Names first (a bound may speak of a later parameter), then their bounds.
        let from = self.env.params.len();
        for (n, _) in bounds.iter().chain(&others) {
            self.env.params.push((n.clone(), Ty::Unknown));
        }
        for (k, (_, b)) in bounds.iter().chain(&others).enumerate() {
            let written: Vec<(String, Vec<crate::parse::TypeTree>)> = b
                .iter()
                .filter_map(|b| match b {
                    TypeParamBound::Trait(t) => {
                        let as_type: Type = Type::TraitObject(verus_syn::TypeTraitObject {
                            dyn_token: None,
                            bounds: std::iter::once(TypeParamBound::Trait(t.clone())).collect(),
                        });
                        Some((text(&t.path), type_tree(&as_type).children))
                    }
                    _ => None,
                })
                .collect();
            self.env.params[from + k].1 = parameter(self.names, &self.env, &written);
        }
    }

    fn function(
        &mut self,
        attrs: &[verus_syn::Attribute],
        sig: &verus_syn::Signature,
        body: Option<&verus_syn::Block>,
        owner: Option<&str>,
        cx: Ctx,
    ) {
        let ghost = !matches!(
            sig.mode,
            verus_syn::FnMode::Default | verus_syn::FnMode::Exec(_)
        );
        let Some(body) = body else { return };
        if ghost || !self.judged(cx, attrs) || self.file.is_test_line(pos(sig.fn_token.span).0) {
            return;
        }
        // Nothing in the body can be a function with a requires: no call to settle.
        let (open, close) = (body.brace_token.span.open(), body.brace_token.span.close());
        if !self.used_in(pos(open), pos(close)) {
            return;
        }
        let env = self.env.clone();
        let (locals, caller) = (std::mem::take(&mut self.locals), self.caller.clone());
        self.caller =
            owner.map_or_else(|| sig.ident.to_string(), |o| format!("{o}::{}", sig.ident));
        self.generics(&sig.generics);
        let mut own = HashMap::from([("self".to_string(), self.env.self_ty.clone())]);
        self.locals.push(std::mem::take(&mut own));
        for a in &sig.inputs {
            match &a.kind {
                verus_syn::FnArgKind::Typed(t) => {
                    let ty = self.read(&t.ty);
                    self.bind(&t.pat, &ty);
                }
                verus_syn::FnArgKind::Receiver(r) if r.colon_token.is_some() => {
                    let ty = self.read(&r.ty);
                    self.set("self", ty);
                }
                verus_syn::FnArgKind::Receiver(_) => {}
            }
        }
        let ret = match &sig.output {
            verus_syn::ReturnType::Type(_, _, _, t) => Some(self.read(t)),
            verus_syn::ReturnType::Default => None,
        };
        self.block(body, ret.as_ref());
        self.locals = locals;
        self.caller = caller;
        self.env = env;
    }

    fn read(&self, t: &Type) -> Ty {
        read(self.names, &self.env, &type_tree(t))
    }

    fn set(&mut self, name: &str, ty: Ty) {
        if let Some(s) = self.locals.last_mut() {
            s.insert(name.to_string(), ty);
        }
    }

    fn local(&self, name: &str) -> Option<&Ty> {
        self.locals.iter().rev().find_map(|s| s.get(name))
    }

    /// Give a local whose type was open the one `seen`.
    fn learn(&mut self, e: &Expr, seen: impl FnOnce(&Ty) -> Option<Ty>) {
        let e = match e {
            Expr::Reference(r) => &*r.expr,
            e => e,
        };
        let Expr::Path(p) = e else { return };
        let Some(name) = p.path.get_ident().map(ToString::to_string) else {
            return;
        };
        if let Some(slot) = self.locals.iter_mut().rev().find_map(|s| s.get_mut(&name))
            && let Some(t) = seen(slot)
        {
            *slot = t;
        }
    }

    fn block(&mut self, b: &verus_syn::Block, expect: Option<&Ty>) -> Ty {
        self.locals.push(HashMap::new());
        let mut last = Ty::Tuple(Vec::new());
        for (i, s) in b.stmts.iter().enumerate() {
            let tail = i + 1 == b.stmts.len();
            last = match s {
                Stmt::Local(l) if l.ghost.is_some() || tests_only(&l.attrs) => Ty::Unknown,
                Stmt::Local(l) => {
                    self.a_let(l);
                    Ty::Tuple(Vec::new())
                }
                Stmt::Item(i) => {
                    let (locals, caller) = (std::mem::take(&mut self.locals), self.caller.clone());
                    self.item(
                        i,
                        Ctx {
                            in_verus: false,
                            external: true,
                        },
                    );
                    self.locals = locals;
                    self.caller = caller;
                    Ty::Tuple(Vec::new())
                }
                Stmt::Expr(e, None) if tail => self.expr(e, expect),
                Stmt::Expr(e, semi) => {
                    let t = self.expr(e, None);
                    if semi.is_some() {
                        Ty::Tuple(Vec::new())
                    } else {
                        t
                    }
                }
                Stmt::Macro(m) => self.a_macro(&m.mac, None),
            };
        }
        self.locals.pop();
        last
    }

    fn a_let(&mut self, l: &verus_syn::Local) {
        let (pat, declared) = match &l.pat {
            Pat::Type(t) => (&*t.pat, Some(self.read(&t.ty))),
            p => (p, None),
        };
        let mut ty = declared.clone().unwrap_or(Ty::Unknown);
        if let Some(init) = &l.init {
            let seen = self.expr(&init.expr, declared.as_ref());
            ty = ty.filled(&seen);
            if let Some((_, e)) = &init.diverge {
                self.expr(e, None);
            }
        }
        self.bind(pat, &ty);
    }

    /// Bind the names of pattern `p` matched against `ty`.
    fn bind(&mut self, p: &Pat, ty: &Ty) {
        match p {
            Pat::Ident(i) => {
                let name = i.ident.to_string();
                if i.subpat.is_none() && name.chars().next().is_some_and(char::is_uppercase) {
                    return; // a constant or a unit variant
                }
                self.set(&name, ty.clone());
                if let Some((_, sub)) = &i.subpat {
                    self.bind(sub, ty);
                }
            }
            Pat::Type(t) => {
                let ty = self.read(&t.ty).filled(ty);
                self.bind(&t.pat, &ty);
            }
            Pat::Paren(p) => self.bind(&p.pat, ty),
            Pat::Reference(r) => self.bind(&r.pat, ty),
            Pat::Or(o) => o.cases.iter().for_each(|c| self.bind(c, ty)),
            Pat::Tuple(t) => {
                let ty = peel(ty);
                let parts = match &ty {
                    Ty::Tuple(p) => p.as_slice(),
                    _ => &[],
                };
                self.bind_row(&t.elems, parts);
            }
            Pat::Slice(s) => {
                for e in &s.elems {
                    let rest = matches!(e, Pat::Ident(i) if i.subpat.is_some());
                    self.bind(e, &if rest { ty.clone() } else { ty.item() });
                }
            }
            Pat::TupleStruct(t) => {
                let name = t
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                let on = peel(ty);
                let parts = match (name.as_str(), &on) {
                    ("Some" | "Ok", _) => vec![on.unwrapped()],
                    ("Err", Ty::Ext(_, a)) => vec![a.get(1).cloned().unwrap_or(Ty::Unknown)],
                    ("Err", _) => vec![Ty::Unknown],
                    _ => self
                        .parts(&t.path, &on)
                        .into_iter()
                        .map(|(_, t)| t)
                        .collect(),
                };
                self.bind_row(&t.elems, &parts);
            }
            Pat::Struct(s) => {
                let on = peel(ty);
                let parts = self.parts(&s.path, &on);
                for f in &s.fields {
                    let name = text(&f.member);
                    let ty = parts
                        .iter()
                        .find(|(n, _)| *n == name)
                        .map_or(Ty::Unknown, |(_, t)| t.clone());
                    self.bind(&f.pat, &ty);
                }
            }
            _ => {}
        }
    }

    /// Bind the elements of a tuple pattern, `..` standing for the ones left out.
    fn bind_row<'p>(&mut self, row: impl IntoIterator<Item = &'p Pat>, types: &[Ty]) {
        let pats: Vec<&Pat> = row.into_iter().collect();
        let rest = pats.iter().position(|p| matches!(p, Pat::Rest(_)));
        for (i, p) in pats.iter().enumerate() {
            let at = match rest {
                Some(r) if i > r => (types.len() + i).checked_sub(pats.len()),
                _ => Some(i),
            };
            let ty = at
                .and_then(|i| types.get(i))
                .cloned()
                .unwrap_or(Ty::Unknown);
            self.bind(p, &ty);
        }
    }

    /// The fields of the struct or variant `path` names, matched against `on`.
    fn parts(&self, path: &verus_syn::Path, on: &Ty) -> Vec<(String, Ty)> {
        let name = text(path);
        let name = strip_generics(&name);
        let last = name.rsplit("::").next().unwrap_or(&name).to_string();
        let k = match on {
            Ty::Of(k, _) => Some(*k),
            _ => self
                .names
                .path(&self.env.module, &name)
                .into_iter()
                .find_map(|d| match d {
                    Def::Type(k) | Def::OfType(k, _) => Some(self.names.unalias(k)),
                    _ => None,
                }),
        };
        let Some(k) = k else { return Vec::new() };
        let args = match on {
            Ty::Of(_, a) => a.clone(),
            _ => Vec::new(),
        };
        let item = &self.names.types[k];
        let env = Env {
            module: item.module.clone(),
            self_ty: Ty::Of(k, args.clone()),
            params: params_of(self.names, k, &args),
        };
        if item.def.kind == crate::parse::TypeKind::Struct {
            return item
                .def
                .fields
                .iter()
                .enumerate()
                .map(|(i, f)| {
                    (
                        f.name.clone().unwrap_or_else(|| i.to_string()),
                        read(self.names, &env, &f.tree),
                    )
                })
                .collect();
        }
        let owner = format!("{}::{last}", item.def.name);
        item.file
            .type_sites
            .iter()
            .filter(|s| s.kind == crate::parse::SiteKind::Field && s.owner == owner)
            .map(|s| {
                let ty = super::names::site_type(item.file, s)
                    .map_or(Ty::Unknown, |t| read(self.names, &env, &t));
                (
                    s.name
                        .clone()
                        .unwrap_or_else(|| s.index.unwrap_or(0).to_string()),
                    ty,
                )
            })
            .collect()
    }

    fn field(&self, base: &Ty, name: &str) -> Ty {
        let mut t = peel(base);
        for _ in 0..8 {
            match &t {
                Ty::Tuple(p) => {
                    return name
                        .parse::<usize>()
                        .ok()
                        .and_then(|i| p.get(i))
                        .cloned()
                        .unwrap_or(Ty::Unknown);
                }
                Ty::Of(k, a) => {
                    let item = &self.names.types[*k];
                    let hit = item.def.fields.iter().enumerate().find(|(i, f)| {
                        f.name
                            .as_deref()
                            .map_or_else(|| i.to_string() == name, |n| n == name)
                    });
                    if let Some((_, f)) = hit {
                        let env = Env {
                            module: item.module.clone(),
                            self_ty: t.clone(),
                            params: params_of(self.names, *k, a),
                        };
                        return read(self.names, &env, &f.tree);
                    }
                    t = peel(&projected(self.names, &t, "Target"));
                }
                _ => return Ty::Unknown,
            }
        }
        Ty::Unknown
    }

    /// An expression: records its calls and gives its type. `expect`: the type its place wants.
    #[allow(
        clippy::too_many_lines,
        clippy::many_single_char_names,
        reason = "one arm per expression form"
    )]
    pub fn expr(&mut self, e: &Expr, expect: Option<&Ty>) -> Ty {
        match e {
            Expr::Paren(p) => self.expr(&p.expr, expect),
            Expr::Group(p) => self.expr(&p.expr, expect),
            Expr::Reference(r) => self.expr(&r.expr, expect),
            Expr::RawAddr(r) => self.expr(&r.expr, None),
            Expr::Unary(u) => {
                let t = self.expr(&u.expr, None);
                if matches!(u.op, verus_syn::UnOp::Deref(_)) {
                    peel(&t)
                } else {
                    t
                }
            }
            Expr::Cast(c) => {
                self.expr(&c.expr, None);
                self.read(&c.ty)
            }
            Expr::Lit(l) => literal(&l.lit),
            Expr::Block(b) => self.block(&b.block, expect),
            Expr::Unsafe(b) => self.block(&b.block, expect),
            Expr::Const(b) => self.block(&b.block, expect),
            Expr::Async(b) => {
                self.block(&b.block, None);
                Ty::Unknown
            }
            Expr::TryBlock(b) => {
                self.block(&b.block, None);
                Ty::Unknown
            }
            Expr::If(i) => {
                self.locals.push(HashMap::new());
                self.expr(&i.cond, None);
                let a = self.block(&i.then_branch, expect);
                self.locals.pop();
                let b = i
                    .else_branch
                    .as_ref()
                    .map_or(Ty::Unknown, |(_, e)| self.expr(e, expect));
                a.filled(&b)
            }
            Expr::Let(l) => {
                let t = self.expr(&l.expr, None);
                self.bind(&l.pat, &t);
                Ty::ext("bool", Vec::new())
            }
            Expr::Match(m) => {
                let on = self.expr(&m.expr, None);
                let mut ty = Ty::Unknown;
                for a in &m.arms {
                    if tests_only(&a.attrs) {
                        continue;
                    }
                    self.locals.push(HashMap::new());
                    self.bind(&a.pat, &on);
                    if let Some((_, g)) = &a.guard {
                        self.expr(g, None);
                    }
                    let t = self.expr(&a.body, expect);
                    ty = ty.filled(&t);
                    self.locals.pop();
                }
                ty
            }
            Expr::Loop(l) => {
                self.block(&l.body, None);
                Ty::Unknown
            }
            Expr::While(w) => {
                self.locals.push(HashMap::new());
                self.expr(&w.cond, None);
                self.block(&w.body, None);
                self.locals.pop();
                Ty::Tuple(Vec::new())
            }
            Expr::ForLoop(f) => {
                let on = self.expr(&f.expr, None);
                let item = self.item_of(&on);
                self.locals.push(HashMap::new());
                self.bind(&f.pat, &item);
                self.block(&f.body, None);
                self.locals.pop();
                Ty::Tuple(Vec::new())
            }
            Expr::Return(r) => self.maybe(r.expr.as_deref()),
            Expr::Break(b) => self.maybe(b.expr.as_deref()),
            Expr::Yield(y) => self.maybe(y.expr.as_deref()),
            Expr::Await(a) => {
                self.expr(&a.base, None);
                Ty::Unknown
            }
            Expr::Try(t) => {
                let want = expect.map(|e| Ty::ext("Result", vec![e.clone(), Ty::Unknown]));
                self.expr(&t.expr, want.as_ref()).unwrapped()
            }
            Expr::Tuple(t) => {
                let want: &[Ty] = match expect {
                    Some(Ty::Tuple(w)) => w,
                    _ => &[],
                };
                Ty::Tuple(
                    t.elems
                        .iter()
                        .enumerate()
                        .map(|(i, e)| self.expr(e, want.get(i)))
                        .collect(),
                )
            }
            Expr::Array(a) => {
                let mut item = Ty::Unknown;
                for e in &a.elems {
                    let t = self.expr(e, None);
                    item = item.filled(&t);
                }
                Ty::ext("[]", vec![item])
            }
            Expr::Repeat(r) => {
                let item = self.expr(&r.expr, None);
                self.expr(&r.len, None);
                Ty::ext("[]", vec![item])
            }
            Expr::Range(r) => {
                let a = r.start.as_ref().map(|e| self.expr(e, None));
                let b = r.end.as_ref().map(|e| self.expr(e, None));
                Ty::iter(a.or(b).unwrap_or(Ty::Unknown))
            }
            Expr::Index(i) => {
                let on = self.expr(&i.expr, None);
                self.expr(&i.index, None);
                let on = peel(&on);
                match &on {
                    Ty::Of(..) => projected(self.names, &on, "Output"),
                    _ => on.indexed(matches!(&*i.index, Expr::Range(_))),
                }
            }
            Expr::Binary(b) => {
                use verus_syn::BinOp as B;
                let l = self.expr(&b.left, None);
                let r = self.expr(&b.right, None);
                if matches!(
                    b.op,
                    B::Eq(_)
                        | B::Lt(_)
                        | B::Le(_)
                        | B::Ne(_)
                        | B::Ge(_)
                        | B::Gt(_)
                        | B::And(_)
                        | B::Or(_)
                ) {
                    return Ty::ext("bool", Vec::new());
                }
                match if l == Ty::Unknown { r } else { l } {
                    t @ Ty::Ext(..) => t,
                    _ => Ty::Unknown,
                }
            }
            Expr::Assign(a) => {
                let want = self.expr(&a.left, None);
                let t = self.expr(&a.right, Some(&want));
                self.learn(&a.left, |old| Some(old.clone().filled(&t)));
                Ty::Tuple(Vec::new())
            }
            Expr::Field(f) => {
                let base = self.expr(&f.base, None);
                self.field(&base, &text(&f.member))
            }
            Expr::Struct(s) => self.literal_struct(s, expect),
            Expr::Closure(c) => self.closure(c, &[]),
            Expr::Macro(m) => self.a_macro(&m.mac, expect),
            Expr::Path(p) => self.value(p, expect),
            Expr::Call(c) => self.call(c, expect),
            Expr::MethodCall(m) => self.method_call(m, expect),
            // What the parser does not read is searched by name.
            Expr::Verbatim(t) => {
                self.tokens(t);
                Ty::Unknown
            }
            // `_`, `continue`, and the forms only Verus has, which are ghost code.
            _ => Ty::Unknown,
        }
    }

    fn maybe(&mut self, e: Option<&Expr>) -> Ty {
        if let Some(e) = e {
            self.expr(e, None);
        }
        Ty::Unknown
    }

    /// What iterating over `on` gives.
    fn item_of(&self, on: &Ty) -> Ty {
        let on = peel(on);
        on.item()
            .or_else_with(|| projected(self.names, &on, "Item"))
    }

    fn closure(&mut self, c: &verus_syn::ExprClosure, takes: &[Ty]) -> Ty {
        self.locals.push(HashMap::new());
        for (i, a) in c.inputs.iter().enumerate() {
            self.bind(&a.pat, takes.get(i).unwrap_or(&Ty::Unknown));
        }
        let declared = match &c.output {
            verus_syn::ReturnType::Type(_, _, _, t) => self.read(t),
            verus_syn::ReturnType::Default => Ty::Unknown,
        };
        let t = self.expr(&c.body, Some(&declared));
        self.locals.pop();
        Ty::Fun(Box::new(declared.filled(&t)))
    }

    fn literal_struct(&mut self, s: &verus_syn::ExprStruct, expect: Option<&Ty>) -> Ty {
        let name = strip_generics(&text(&s.path));
        let on = if name == "Self" || name.starts_with("Self::") {
            self.env.self_ty.clone()
        } else {
            self.names
                .path(&self.env.module, &name)
                .into_iter()
                .find_map(|d| match d {
                    Def::Type(k) | Def::OfType(k, _) => Some(of_type(self.names, k, Vec::new(), 0)),
                    _ => None,
                })
                .unwrap_or(Ty::Unknown)
        };
        let on = expect.cloned().map_or_else(
            || on.clone(),
            |e| match (&e, &on) {
                (Ty::Of(a, _), Ty::Of(b, _)) if a == b => e,
                _ => on.clone(),
            },
        );
        let parts = self.parts(&s.path, &on);
        for f in &s.fields {
            let want = parts
                .iter()
                .find(|(n, _)| *n == text(&f.member))
                .map(|(_, t)| t.clone());
            self.expr(&f.expr, want.as_ref());
        }
        if let Some(r) = &s.rest {
            self.expr(r, None);
        }
        on
    }

    /// A path that is not called: a local, a constant, or a function passed on.
    fn value(&mut self, p: &verus_syn::ExprPath, expect: Option<&Ty>) -> Ty {
        if p.qself.is_none()
            && let Some(i) = p.path.get_ident()
            && let Some(t) = self.local(&i.to_string())
        {
            return t.clone();
        }
        let at = pos(p
            .path
            .segments
            .last()
            .map_or_else(|| p.span(), |s| s.ident.span()));
        match self.target(p, None) {
            Found::Fns(fns, on) => {
                self.record(at, &fns, None, true);
                Ty::Fun(Box::new(self.returns(&fns, &on, &[], None)))
            }
            Found::Outside(t) => match expect {
                Some(e) if t == Ty::Unknown => e.clone(),
                _ => t,
            },
            Found::Open(why) => {
                let name = p
                    .path
                    .segments
                    .last()
                    .map(|s| s.ident.to_string())
                    .unwrap_or_default();
                self.record_open(at, &name, None, why, true);
                Ty::Unknown
            }
        }
    }

    /// What the path of a call or value names. `args`: the arguments of a call.
    fn target(&self, p: &verus_syn::ExprPath, args: Option<&[Ty]>) -> Found {
        let segs = &p.path.segments;
        let Some(last) = segs.last() else {
            return Found::Open("an empty path".into());
        };
        let name = last.ident.to_string();
        let first_arg = || args.and_then(|a| a.first()).cloned().unwrap_or(Ty::Unknown);
        if let Some(q) = &p.qself {
            return self.qualified(q, segs, &name, args);
        }
        let idents: Vec<String> = segs.iter().map(|s| s.ident.to_string()).collect();
        if idents.len() >= 2 {
            let base = if idents[0] == "Self" {
                Some(self.env.self_ty.clone())
            } else {
                self.env.param(&idents[0]).cloned()
            };
            if let Some(mut base) = base {
                for a in &idents[1..idents.len() - 1] {
                    base = projected(self.names, &base, a);
                }
                return self.associated(&base, &name, args);
            }
        } else if name == "Self" {
            return Found::Outside(self.env.self_ty.clone());
        }
        let defs = self.names.path(&self.env.module, &idents.join("::"));
        let fns: Vec<usize> = defs
            .iter()
            .filter_map(|d| match d {
                Def::Fn(k) => Some(*k),
                _ => None,
            })
            .collect();
        if !fns.is_empty() {
            return Found::Fns(fns, Ty::Unknown);
        }
        let generics = |s: &verus_syn::PathSegment| {
            written(&s.arguments)
                .into_iter()
                .map(|t| self.read(t))
                .collect::<Vec<_>>()
        };
        for d in defs {
            match d {
                Def::Type(k) => {
                    // A tuple struct's constructor, its arguments' types filling its parameters.
                    let on = of_type(self.names, k, generics(last), 0);
                    return Found::Outside(self.built(on, &strip_generics(&text(&p.path)), args));
                }
                Def::OfType(k, n) => {
                    let of = segs.iter().rev().nth(1).map(generics).unwrap_or_default();
                    let on = of_type(self.names, k, of, 0);
                    return self.associated(&on, &n, args);
                }
                Def::OfTrait(t, n) => {
                    return self
                        .of_traits(&[t], &n, &first_arg())
                        .unwrap_or(Found::Outside(Ty::Unknown));
                }
                Def::Const(k) => {
                    let (tree, module) = &self.names.consts[k];
                    let env = Env {
                        module: module.clone(),
                        self_ty: Ty::Unknown,
                        params: Vec::new(),
                    };
                    return Found::Outside(read(self.names, &env, tree));
                }
                Def::Ext(_) => {
                    return Found::Outside(outside_call(
                        &idents,
                        args,
                        segs.iter().rev().nth(1).map(generics).unwrap_or_default(),
                    ));
                }
                _ => {}
            }
        }
        // Nothing in reach is called this: a name of the standard prelude, or one the rule cannot see.
        let head = &idents[0];
        let std_name = [
            "Some", "Ok", "Err", "None", "Default", "Iterator", "From", "Into", "Clone", "drop",
        ]
        .contains(&head.as_str());
        if std_name || matches!(read(self.names, &self.env, &plain_tree(head)), Ty::Ext(..)) {
            let of = segs.iter().rev().nth(1).map(generics).unwrap_or_default();
            return Found::Outside(outside_call(&idents, args, of));
        }
        Found::Open(format!("nothing named `{}` was found", idents.join("::")))
    }

    /// `<T as Tr>::name` or `<T>::name`.
    fn qualified(
        &self,
        q: &verus_syn::QSelf,
        segs: &verus_syn::punctuated::Punctuated<verus_syn::PathSegment, verus_syn::Token![::]>,
        name: &str,
        args: Option<&[Ty]>,
    ) -> Found {
        let on = self.read(&q.ty);
        if q.position == 0 {
            return self.associated(&on, name, args);
        }
        let path: Vec<String> = segs
            .iter()
            .take(q.position)
            .map(|s| s.ident.to_string())
            .collect();
        let path = path.join("::");
        if let Some(t) = self.names.trait_named(&self.env.module, &path) {
            let found = self.of_traits(&[t], name, &on);
            return found.unwrap_or(Found::Outside(Ty::Unknown));
        }
        let defs = self.names.path(&self.env.module, &path);
        if STD_BOUNDS.contains(&path.as_str()) || defs.iter().any(|d| matches!(d, Def::Ext(_))) {
            Found::Outside(Ty::Unknown)
        } else {
            Found::Open(format!("no trait `{path}` was found"))
        }
    }

    /// `on` built by its tuple constructor `path` from `args`: open type arguments read off the fields.
    fn built(&self, on: Ty, path: &str, args: Option<&[Ty]>) -> Ty {
        let (Ty::Of(k, have), Some(args)) = (&on, args) else {
            return on;
        };
        let def = self.names.types[*k].def;
        let ps = &self.names.types[*k].params;
        let _ = path;
        let mut out: Vec<Ty> = ps
            .iter()
            .enumerate()
            .map(|(i, _)| have.get(i).cloned().unwrap_or(Ty::Unknown))
            .collect();
        for (f, a) in def.fields.iter().zip(args) {
            if let Some(i) = ps.iter().position(|p| *p == f.ty)
                && out[i] == Ty::Unknown
            {
                out[i] = a.clone();
            }
        }
        Ty::Of(*k, out)
    }

    /// The functions `name` of `traits` and what they extend.
    fn of_traits(&self, traits: &[usize], name: &str, on: &Ty) -> Option<Found> {
        with_supers(self.names, traits)
            .into_iter()
            .find_map(|t| self.names.of_trait.get(&(t, name)))
            .map(|f| Found::Fns(f.clone(), on.clone()))
    }

    /// `On::name`.
    fn associated(&self, on: &Ty, name: &str, args: Option<&[Ty]>) -> Found {
        match on {
            Ty::Unknown => Found::Open(format!("the type before `::{name}` is not known")),
            Ty::Of(k, _)
                if self.names.is_variant(*k, name)
                    && !self.names.of_type.contains_key(&(*k, name)) =>
            {
                Found::Outside(on.clone())
            }
            Ty::Ext(n, a)
                if !SMART.contains(&n.as_str()) || !self.names.traits_with.contains_key(name) =>
            {
                match self.reach(on, name) {
                    Found::Outside(_) => Found::Outside(outside_call(
                        &[n.clone(), name.to_string()],
                        args,
                        a.clone(),
                    )),
                    f => f,
                }
            }
            _ => match self.reach(on, name) {
                Found::Outside(_) if ["new", "default", "from"].contains(&name) => {
                    Found::Outside(on.clone())
                }
                Found::Outside(_) => Found::Outside(Ty::Unknown),
                f => f,
            },
        }
    }

    /// What `name` is on the type `on` (a method, or an associated function).
    fn reach(&self, on: &Ty, name: &str) -> Found {
        let mut on = on.clone();
        for _ in 0..8 {
            match &on {
                Ty::Unknown => return Found::Open("the receiver's type is not known".into()),
                Ty::Bound(traits, open) => {
                    if let Some(f) = self.of_traits(traits, name, &on) {
                        return f;
                    }
                    if *open {
                        return Found::Open(
                            "a bound of the receiver's type could not be read".into(),
                        );
                    }
                    return self.blanket(name, &on);
                }
                Ty::Of(k, _) => {
                    if let Some(f) = self.names.of_type.get(&(*k, name)) {
                        // An inherent function goes before a trait's.
                        let own: Vec<usize> = f
                            .iter()
                            .copied()
                            .filter(|&i| self.names.fns[i].info.impl_trait.is_none())
                            .collect();
                        return Found::Fns(if own.is_empty() { f.clone() } else { own }, on);
                    }
                    let with = self.names.traits_with.get(name).into_iter().flatten();
                    let has: Vec<usize> = with
                        .copied()
                        .filter(|&t| self.names.impls[t].types.contains(k))
                        .collect();
                    if let Some(f) = self.of_traits(&has, name, &on) {
                        return f;
                    }
                    match projected(self.names, &on, "Target") {
                        Ty::Unknown
                            if self.names.assoc.contains_key(&(*k, "Target".to_string())) =>
                        {
                            return Found::Open("what the receiver derefs to is not known".into());
                        }
                        Ty::Unknown => return self.blanket(name, &on),
                        t => on = t,
                    }
                }
                Ty::Ext(n, _) if n == OTHER => {
                    let with = self.names.traits_with.get(name).into_iter().flatten();
                    let has: Vec<usize> = with
                        .copied()
                        .filter(|&t| !self.names.impls[t].outside.is_empty())
                        .collect();
                    if has.iter().any(|&t| self.risky(t, name)) {
                        return Found::Open("the receiver's type is not known".into());
                    }
                    return Found::Outside(on);
                }
                Ty::Ext(n, a) => {
                    let with = self.names.traits_with.get(name).into_iter().flatten();
                    let has: Vec<usize> = with
                        .copied()
                        .filter(|&t| self.names.impls[t].outside.contains(n))
                        .collect();
                    if let Some(f) = self.of_traits(&has, name, &on) {
                        return f;
                    }
                    if SMART.contains(&n.as_str())
                        && ![
                            "clone",
                            "as_ref",
                            "as_mut",
                            "borrow",
                            "into_inner",
                            "into_owned",
                        ]
                        .contains(&name)
                        && !a.is_empty()
                    {
                        on = a[0].clone();
                        continue;
                    }
                    return self.blanket(name, &on);
                }
                Ty::Tuple(_) | Ty::Fun(_) => return self.blanket(name, &on),
            }
        }
        Found::Open("the receiver derefs too many times".into())
    }

    /// Does trait `t` declare a `name` with a `requires`?
    fn risky(&self, t: usize, name: &str) -> bool {
        self.names
            .of_trait
            .get(&(t, name))
            .into_iter()
            .flatten()
            .any(|&f| self.needs.of(self.names, f).is_some())
    }

    /// No item of the type is called `name`: a trait implemented for every type may still have it.
    fn blanket(&self, name: &str, on: &Ty) -> Found {
        let with = self.names.traits_with.get(name).into_iter().flatten();
        let risky = with
            .copied()
            .any(|t| self.names.impls[t].blanket && self.risky(t, name));
        if risky && !matches!(on, Ty::Ext(..)) {
            return Found::Open("a trait implemented for a type parameter has this method".into());
        }
        Found::Outside(on.clone())
    }

    /// What calling any of `fns` on `on` returns.
    fn returns(&self, fns: &[usize], on: &Ty, args: &[Ty], fish: Option<&[Ty]>) -> Ty {
        let Some(&k) = fns.first() else {
            return Ty::Unknown;
        };
        let f = &self.names.fns[k];
        let Some(tree) = &f.info.output_tree else {
            return Ty::Tuple(Vec::new());
        };
        let mut params = match (on, f.of_type) {
            (Ty::Of(t, a), _) => params_of(self.names, *t, a),
            (_, Some(t)) => params_of(self.names, t, &[]),
            _ => Vec::new(),
        };
        for (i, p) in f.info.type_params.iter().enumerate() {
            let given = fish.and_then(|a| a.get(i)).cloned();
            // `fn f<T>(x: T) -> T`: the argument's type.
            let skip = usize::from(f.method && args.len() == f.arity);
            let seen = f
                .info
                .params
                .iter()
                .zip(args.iter().skip(skip))
                .find_map(|(q, a)| {
                    (q.ty == *p || q.ty == format!("&{p}") || q.ty == format!("&mut{p}"))
                        .then(|| a.clone())
                });
            params.push((p.clone(), given.or(seen).unwrap_or(Ty::Unknown)));
        }
        let self_ty = match (on, f.of_type) {
            (Ty::Unknown, Some(t)) => Ty::Of(t, Vec::new()),
            _ => on.clone(),
        };
        read(
            self.names,
            &Env {
                module: f.module.clone(),
                self_ty,
                params,
            },
            tree,
        )
    }

    fn call(&mut self, c: &verus_syn::ExprCall, expect: Option<&Ty>) -> Ty {
        let args: Vec<Ty> = c.args.iter().map(|a| self.expr(a, None)).collect();
        let Expr::Path(p) = &*c.func else {
            return self.expr(&c.func, None).returned();
        };
        if p.qself.is_none()
            && let Some(i) = p.path.get_ident()
            && let Some(t) = self.local(&i.to_string())
        {
            return t.returned();
        }
        let Some(last) = p.path.segments.last() else {
            return Ty::Unknown;
        };
        let at = pos(last.ident.span());
        match self.target(p, Some(&args)) {
            Found::Fns(fns, on) => {
                self.record(at, &fns, None, false);
                let fish: Vec<Ty> = written(&last.arguments)
                    .into_iter()
                    .map(|t| self.read(t))
                    .collect();
                let on = match expect {
                    Some(e @ Ty::Of(k, _)) if matches!(&on, Ty::Of(j, a) if j == k && a.is_empty()) => {
                        e.clone()
                    }
                    _ => on,
                };
                self.returns(&fns, &on, &args, (!fish.is_empty()).then_some(&fish))
            }
            Found::Outside(t) => match expect {
                Some(e) => e.clone().filled(&t),
                None => t,
            },
            Found::Open(why) => {
                self.record_open(
                    at,
                    &last.ident.to_string(),
                    Some((args.len(), false)),
                    why,
                    false,
                );
                Ty::Unknown
            }
        }
    }

    fn method_call(&mut self, m: &verus_syn::ExprMethodCall, expect: Option<&Ty>) -> Ty {
        let on = self.expr(&m.receiver, None);
        let name = m.method.to_string();
        let found = self.reach(&on, &name);
        let std_on = match &found {
            // An iterator of the workspace has the standard methods.
            Found::Outside(t @ Ty::Of(..)) => Some(match projected(self.names, t, "Item") {
                Ty::Unknown => t.clone(),
                item => Ty::iter(item),
            }),
            Found::Outside(t) => Some(t.clone()),
            _ => None,
        };
        let mut args = Vec::new();
        let mut returned: Option<Ty> = None;
        for a in &m.args {
            let first = args.first().cloned().unwrap_or(Ty::Unknown);
            let t = match a {
                Expr::Closure(c) => {
                    let takes = std_on
                        .as_ref()
                        .map(|s| closure_takes(s, &name, &first))
                        .unwrap_or_default();
                    self.closure(c, &takes)
                }
                e => self.expr(e, None),
            };
            if let Ty::Fun(r) = &t {
                returned = Some((**r).clone());
            } else {
                args.push(t);
            }
        }
        let fish = m.turbofish.as_ref().map(|g| {
            g.args
                .iter()
                .filter_map(|a| match a {
                    GenericArgument::Type(t) => Some(self.read(t)),
                    _ => None,
                })
                .collect::<Vec<_>>()
        });
        let at = pos(m.method.span());
        match found {
            Found::Fns(fns, on) => {
                self.record(at, &fns, None, false);
                self.returns(&fns, &on, &args, fish.as_deref())
            }
            Found::Open(why) => {
                self.record_open(at, &name, Some((m.args.len(), true)), why, false);
                Ty::Unknown
            }
            Found::Outside(_) => {
                let s = std_on.unwrap_or(Ty::Unknown);
                if ["push", "push_back", "insert", "extend", "push_front"].contains(&name.as_str())
                {
                    self.fill_holes(&m.receiver, &name, &args);
                }
                let first = fish.and_then(|f| f.into_iter().next());
                if matches!(s, Ty::Of(..))
                    && [
                        "clone",
                        "to_owned",
                        "borrow",
                        "borrow_mut",
                        "as_ref",
                        "as_mut",
                        "by_ref",
                        "min",
                        "max",
                    ]
                    .contains(&name.as_str())
                {
                    return s; // derived, or of a standard trait
                }
                if name == "collect" {
                    return collected(first.or_else(|| expect.cloned()), &s.item());
                }
                if name == "into" || name == "try_into" {
                    return expect.cloned().unwrap_or(Ty::Unknown);
                }
                let t = std_returns(&s, &name, &args, returned.as_ref(), first);
                if t == Ty::Unknown {
                    expect.cloned().unwrap_or(t)
                } else {
                    t
                }
            }
        }
    }

    /// `v.push(x)`: `v`'s element type, when it was open.
    fn fill_holes(&mut self, on: &Expr, name: &str, args: &[Ty]) {
        let args = args.to_vec();
        let name = name.to_string();
        self.learn(on, move |t| {
            let Ty::Ext(n, a) = t else { return None };
            if a.iter().any(|x| *x != Ty::Unknown) {
                return None;
            }
            let new = match (name.as_str(), args.as_slice()) {
                ("extend", [x]) => vec![x.item()],
                ("insert", [_, v]) if n == "Vec" => vec![v.clone()],
                (_, a) => a.to_vec(),
            };
            Some(Ty::Ext(n.clone(), new))
        });
    }

    fn a_macro(&mut self, m: &verus_syn::Macro, expect: Option<&Ty>) -> Ty {
        let name = m
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        let list =
            verus_syn::punctuated::Punctuated::<Expr, verus_syn::Token![,]>::parse_terminated;
        if let Ok(args) = list.parse2(m.tokens.clone()) {
            let mut item = Ty::Unknown;
            for a in &args {
                // `format!("{x}", x = f())`: the name is no place.
                let a = match a {
                    Expr::Assign(a) => &*a.right,
                    a => a,
                };
                let t = self.expr(a, None);
                item = item.filled(&t);
            }
            return match name.as_str() {
                "vec" => Ty::ext("Vec", vec![item]),
                "format" => Ty::ext("String", Vec::new()),
                "matches" => Ty::ext("bool", Vec::new()),
                _ => expect.cloned().unwrap_or(Ty::Unknown),
            };
        }
        let two = |i: verus_syn::parse::ParseStream<'_>| {
            let a: Expr = i.parse()?;
            i.parse::<verus_syn::Token![;]>()?;
            Ok((a, i.parse::<Expr>()?))
        };
        if name == "vec"
            && let Ok((a, n)) = two.parse2(m.tokens.clone())
        {
            let t = self.expr(&a, None);
            self.expr(&n, None);
            return Ty::ext("Vec", vec![t]);
        }
        let matched = |i: verus_syn::parse::ParseStream<'_>| {
            let a: Expr = i.parse()?;
            i.parse::<verus_syn::Token![,]>()?;
            let p = Pat::parse_multi_with_leading_vert(i)?;
            let g = if i.peek(verus_syn::Token![if]) {
                i.parse::<verus_syn::Token![if]>()?;
                Some(i.parse::<Expr>()?)
            } else {
                None
            };
            let _ = i.parse::<Option<verus_syn::Token![,]>>()?;
            Ok((a, p, g))
        };
        if let Ok((a, p, g)) = matched.parse2(m.tokens.clone()) {
            let on = self.expr(&a, None);
            self.locals.push(HashMap::new());
            self.bind(&p, &on);
            if let Some(g) = &g {
                self.expr(g, None);
            }
            self.locals.pop();
            return Ty::ext("bool", Vec::new());
        }
        self.tokens(&m.tokens);
        Ty::Unknown
    }

    /// Tokens no syntax tree covers (a macro with its own grammar, a `macro_rules!` body): each call in them by its
    /// name is one the rule cannot settle.
    fn tokens(&mut self, ts: &TokenStream) {
        let trees: Vec<TokenTree> = ts.clone().into_iter().collect();
        for (i, t) in trees.iter().enumerate() {
            let TokenTree::Group(g) = t else { continue };
            let back = |n: usize| i.checked_sub(n).and_then(|j| trees.get(j));
            if g.delimiter() == proc_macro2::Delimiter::Parenthesis
                && let Some(TokenTree::Ident(id)) = back(1)
                && !matches!(back(2), Some(TokenTree::Ident(k)) if k == "fn")
            {
                let dot = matches!(back(2), Some(TokenTree::Punct(p)) if p.as_char() == '.');
                let list = verus_syn::punctuated::Punctuated::<Expr, verus_syn::Token![,]>::parse_terminated;
                let shape = list.parse2(g.stream()).ok().map(|a| (a.len(), dot));
                let why = "it is in a macro the rule cannot read".to_string();
                self.record_open(pos(id.span()), &id.to_string(), shape, why, false);
            }
            self.tokens(&g.stream());
        }
    }

    /// A settled call: a finding when one of `fns` has a `requires`.
    fn record(&mut self, at: (u32, u32), fns: &[usize], open: Option<String>, value: bool) {
        let fns: Vec<usize> = fns
            .iter()
            .copied()
            .filter(|&f| self.needs.of(self.names, f).is_some())
            .collect();
        if !fns.is_empty() {
            self.out.push(Place {
                at,
                fns,
                open,
                value,
                caller: self.caller.clone(),
            });
        }
    }

    /// A call that is not settled: a finding when a function with a `requires` that this code can name fits it.
    /// `shape`: the number of arguments, and whether it is a method call.
    fn record_open(
        &mut self,
        at: (u32, u32),
        name: &str,
        shape: Option<(usize, bool)>,
        why: String,
        value: bool,
    ) {
        let fits = |&f: &usize| {
            let item = &self.names.fns[f];
            let shape_fits = shape.is_none_or(|(n, dot)| {
                if dot {
                    item.method && item.arity == n + 1
                } else {
                    item.arity == n
                }
            });
            shape_fits && self.names.visible(f, &self.env.module)
        };
        let fns: Vec<usize> = self
            .needs
            .named(name)
            .iter()
            .copied()
            .filter(fits)
            .collect();
        self.record(at, &fns, Some(why), value);
    }
}

impl Ty {
    fn or_else_with(self, f: impl FnOnce() -> Self) -> Self {
        if self == Self::Unknown { f() } else { self }
    }
}

/// `a::B<T>::c` without its generic arguments.
fn strip_generics(path: &str) -> String {
    let (mut out, mut depth) = (String::new(), 0i32);
    for c in path.chars() {
        match c {
            '<' => depth += 1,
            '>' => depth -= 1,
            _ if depth == 0 => out.push(c),
            _ => {}
        }
    }
    out.replace("::::", "::").trim_end_matches("::").to_string()
}

fn plain_tree(name: &str) -> crate::parse::TypeTree {
    crate::parse::TypeTree {
        text: name.to_string(),
        ident: Some(name.to_string()),
        bare: true,
        children: Vec::new(),
    }
}

fn literal(l: &verus_syn::Lit) -> Ty {
    let name = match l {
        verus_syn::Lit::Str(_) => "str",
        verus_syn::Lit::ByteStr(_) | verus_syn::Lit::CStr(_) => {
            return Ty::ext("[]", vec![Ty::ext("u8", Vec::new())]);
        }
        verus_syn::Lit::Byte(_) => "u8",
        verus_syn::Lit::Char(_) => "char",
        verus_syn::Lit::Bool(_) => "bool",
        verus_syn::Lit::Int(i) if !i.suffix().is_empty() => return Ty::ext(i.suffix(), Vec::new()),
        verus_syn::Lit::Int(_) => "i32",
        verus_syn::Lit::Float(_) => "f64",
        _ => return Ty::Unknown,
    };
    Ty::ext(name, Vec::new())
}

/// What a call of the path `idents`, outside the workspace, returns. `of`: the type arguments before the last segment.
fn outside_call(idents: &[String], args: Option<&[Ty]>, of: Vec<Ty>) -> Ty {
    let outside = args.is_some_and(|a| a.iter().chain(&of).all(Ty::outside));
    // A path that is a trait's own (`Default::default()`), or `x.into()` by its name, gives what its place wants.
    let wanted = [
        "default",
        "from",
        "into",
        "try_into",
        "from_iter",
        "parse",
        "from_str",
    ];
    match outside_table(idents, args, of) {
        Ty::Unknown
            if outside
                && idents.len() > 1
                && !wanted.contains(&idents[idents.len() - 1].as_str()) =>
        {
            Ty::ext(OTHER, Vec::new())
        }
        t => t,
    }
}

/// [`outside_call`], for the paths it lists.
fn outside_table(idents: &[String], args: Option<&[Ty]>, of: Vec<Ty>) -> Ty {
    let last = idents.last().map_or("", String::as_str);
    let owner = idents
        .len()
        .checked_sub(2)
        .map_or("", |i| idents[i].as_str());
    let first = args.and_then(|a| a.first()).cloned().unwrap_or(Ty::Unknown);
    match (owner, last) {
        (_, "Some") => return Ty::ext("Option", vec![first]),
        (_, "None") => return Ty::ext("Option", vec![Ty::Unknown]),
        (_, "Ok") => return Ty::ext("Result", vec![first, Ty::Unknown]),
        (_, "Err") => return Ty::ext("Result", vec![Ty::Unknown, first]),
        ("mem", "take" | "replace")
        | ("Arc" | "Rc" | "Clone", "clone")
        | ("cmp", "min" | "max") => return first,
        ("iter", "once" | "repeat") => return Ty::iter(first),
        ("iter", "from_fn") => return Ty::iter(first.returned().unwrapped()),
        ("array", "from_fn") => return Ty::ext("[]", vec![first.returned()]),
        ("slice", "from_ref") => return Ty::ext("[]", vec![first]),
        ("str", "from_utf8") => {
            return Ty::ext("Result", vec![Ty::ext("str", Vec::new()), Ty::Unknown]);
        }
        _ => {}
    }
    if owner.is_empty()
        || !owner
            .chars()
            .next()
            .is_some_and(|c| c.is_uppercase() || c.is_ascii_lowercase() && idents.len() == 2)
    {
        return Ty::Unknown;
    }
    let holds = SMART.contains(&owner) || ["Mutex", "RwLock", "RefCell", "Cell"].contains(&owner);
    match last {
        "new" if holds => Ty::ext(owner, vec![first]),
        "new" | "with_capacity" | "default" | "from" | "from_iter" => {
            let of = if of.is_empty() {
                match owner {
                    "HashMap" | "BTreeMap" => vec![Ty::Unknown, Ty::Unknown],
                    "Vec" | "VecDeque" | "HashSet" | "BTreeSet" | "OnceLock" | "OnceCell" => {
                        vec![if last == "from" || last == "from_iter" {
                            first.item()
                        } else {
                            Ty::Unknown
                        }]
                    }
                    _ => of,
                }
            } else {
                of
            };
            Ty::ext(owner, of)
        }
        "try_from" => Ty::ext("Result", vec![Ty::ext(owner, of), Ty::Unknown]),
        _ => Ty::Unknown,
    }
}
