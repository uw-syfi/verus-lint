//! Parse a source file once into the immutable facts every rule reads.
//!
//! [`ParsedFile::parse`] lexes the file with `proc_macro2` (comments dropped, doc comments
//! dropped with them) into a flat token list, then parses the same tokens with `verus_syn`,
//! following `verus! { }` bodies, and records functions with their mode and span, `use` renames,
//! `type` aliases, module declarations, attributes, `reveal`/`hide`, `broadcast use`, macro
//! calls and the line spans of `#[cfg(test)]` items. A file the parser rejects keeps its tokens
//! and line counts and records the parse error; token rules still see it.

use proc_macro2::{Delimiter, Spacing, Span, TokenStream, TokenTree};
use verus_syn::visit::{self, Visit};

/// What a token is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TokKind {
    /// An identifier or keyword.
    Ident,
    /// One punctuation character; `joint` says the next one is part of the same operator.
    Punct {
        /// Joined to the next punctuation character (`:` of `::`).
        joint: bool,
    },
    /// A literal; `text` is its source spelling (quotes included for strings).
    Literal,
    /// The opening delimiter of a group (`(`, `[` or `{`).
    Open,
    /// The closing delimiter of a group.
    Close,
}

/// One token of the flat token list.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Tok {
    /// Kind.
    pub kind: TokKind,
    /// Text: the identifier, punctuation character, literal spelling or delimiter.
    pub text: String,
    /// 1-based line.
    pub line: u32,
    /// 1-based column.
    pub col: u32,
}

impl Tok {
    /// True for the identifier or keyword `s` (a raw identifier `r#s` counts).
    #[must_use]
    pub fn is_ident(&self, s: &str) -> bool {
        self.kind == TokKind::Ident && (self.text == s || self.text.strip_prefix("r#") == Some(s))
    }

    /// True for the punctuation character or delimiter `s`.
    #[must_use]
    pub fn is_punct(&self, s: &str) -> bool {
        matches!(
            self.kind,
            TokKind::Punct { .. } | TokKind::Open | TokKind::Close
        ) && self.text == s
    }
}

/// A function's mode.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FnMode {
    /// `spec fn`, `spec(checked) fn`, `open spec fn`, `closed spec fn`.
    Spec,
    /// `proof fn`, `axiom fn`, `broadcast proof fn`.
    Proof,
    /// `exec fn`, or a function with no mode (inside or outside `verus!`).
    Exec,
}

/// One function, method or trait method.
#[derive(Debug, Clone, PartialEq, Eq)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "independent facts about one function"
)]
pub struct FnInfo {
    /// The name.
    pub name: String,
    /// The mode.
    pub mode: FnMode,
    /// The mode was written (`exec fn`, `spec fn`, ...), not defaulted.
    pub explicit_mode: bool,
    /// Inside a `verus! { }` body.
    pub in_verus: bool,
    /// First line (attributes included).
    pub line: u32,
    /// Column of the `fn` keyword's line start.
    pub col: u32,
    /// Last line.
    pub end_line: u32,
    /// Signature tokens joined without spaces (`fnf(b:Seq<u8>)->bool`), from the name to the body.
    pub signature: String,
    /// The return type tokens joined without spaces (`bool`, `(r:bool)`), empty for `()`.
    pub output: String,
    /// The body is exactly the literal `true`.
    pub body_is_true: bool,
    /// The function has a body (a trait method declaration does not).
    pub has_body: bool,
}

/// A `use` binding that renames: `use a::b::Thing as Other;`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UseRename {
    /// The original name.
    pub name: String,
    /// The new name.
    pub rename: String,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// `type Alias = Target;`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeAlias {
    /// The alias.
    pub name: String,
    /// Identifiers the target type mentions.
    pub target_idents: Vec<String>,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// `mod name;` or `mod name { .. }`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModDecl {
    /// The module name.
    pub name: String,
    /// Declared without a body (`mod name;`).
    pub external: bool,
    /// Carries `#[cfg(test)]`.
    pub cfg_test: bool,
    /// The value of `#[path = ".."]`, if any.
    pub path_attr: Option<String>,
    /// Lines of the module's own (outer) attributes.
    pub attr_lines: Vec<u32>,
    /// Line of the `mod` keyword.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// An attribute: its path (`verifier::external_body`, `verifier`, `trigger`) and the
/// identifiers in its arguments (`rlimit` in `#[verifier::rlimit(20)]` and `#[verifier(rlimit(20))]`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AttrInfo {
    /// Path segments joined by `::`.
    pub path: String,
    /// Identifiers inside the arguments.
    pub arg_idents: Vec<String>,
    /// The arguments' tokens joined without spaces (`20` in `#[verifier::rlimit(20)]`).
    pub args: String,
    /// An inner attribute (`#![..]`).
    pub inner: bool,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// A macro invocation (`println!(..)`, `verus! { }`, `assert!(..)`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MacroCall {
    /// The last path segment.
    pub name: String,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// Facts of one parsed source file. Immutable after [`ParsedFile::parse`].
#[derive(Debug, Clone, Default)]
pub struct ParsedFile {
    /// Workspace-relative path, `/`-separated.
    pub path: String,
    /// Index of the owning crate in [`crate::Workspace::crates`], if any.
    pub crate_index: Option<usize>,
    /// The source text.
    pub source: String,
    /// The whole file is test code (it matches `[ast] test_files`).
    pub is_test_file: bool,
    /// Line spans `(first, last)` of `#[cfg(test)]` items.
    pub test_spans: Vec<(u32, u32)>,
    /// Lines in the file.
    pub lines: u32,
    /// Lines outside test code: 0 for a test file, else `lines` minus the lines of `test_spans`.
    pub non_test_lines: u32,
    /// Flat token list, comments and doc comments dropped.
    pub tokens: Vec<Tok>,
    /// Functions.
    pub fns: Vec<FnInfo>,
    /// Renaming `use` bindings.
    pub use_renames: Vec<UseRename>,
    /// `type` aliases.
    pub type_aliases: Vec<TypeAlias>,
    /// Module declarations.
    pub mods: Vec<ModDecl>,
    /// Attributes.
    pub attrs: Vec<AttrInfo>,
    /// Macro invocations.
    pub macros: Vec<MacroCall>,
    /// Lines and columns of `reveal`, `reveal_with_fuel` and `hide`.
    pub reveals: Vec<(u32, u32)>,
    /// Lines and columns of `broadcast use` items.
    pub broadcast_uses: Vec<(u32, u32)>,
    /// The parse error, if `verus_syn` rejected the file (`line:col: message`).
    pub parse_error: Option<String>,
}

/// Line count as editors show it: newlines, plus one for a last line without one.
#[must_use]
pub fn line_count(text: &str) -> u32 {
    let n = text.bytes().filter(|&b| b == b'\n').count();
    let extra = usize::from(!text.is_empty() && !text.ends_with('\n'));
    u32::try_from(n + extra).unwrap_or(u32::MAX)
}

fn pos(span: Span) -> (u32, u32) {
    let s = span.start();
    (
        u32::try_from(s.line).unwrap_or(u32::MAX),
        u32::try_from(s.column + 1).unwrap_or(u32::MAX),
    )
}

fn end_line(span: Span) -> u32 {
    u32::try_from(span.end().line).unwrap_or(u32::MAX)
}

/// Is this bracket group the body of a doc attribute (`#[doc = ".."]`, a lexed doc comment)?
fn is_doc_attr(group: &proc_macro2::Group) -> bool {
    group.delimiter() == Delimiter::Bracket
        && matches!(group.stream().into_iter().next(), Some(TokenTree::Ident(i)) if i == "doc")
}

fn flatten(ts: TokenStream, out: &mut Vec<Tok>) {
    let mut iter = ts.into_iter().peekable();
    while let Some(tt) = iter.next() {
        match tt {
            TokenTree::Ident(i) => {
                let (line, col) = pos(i.span());
                out.push(Tok {
                    kind: TokKind::Ident,
                    text: i.to_string(),
                    line,
                    col,
                });
            }
            TokenTree::Literal(l) => {
                let (line, col) = pos(l.span());
                out.push(Tok {
                    kind: TokKind::Literal,
                    text: l.to_string(),
                    line,
                    col,
                });
            }
            TokenTree::Punct(p) => {
                // `#[doc = ".."]` and `#![doc = ".."]` are comments: drop them whole.
                if p.as_char() == '#' {
                    let mut look = iter.clone();
                    if matches!(look.peek(), Some(TokenTree::Punct(b)) if b.as_char() == '!') {
                        look.next();
                    }
                    if let Some(TokenTree::Group(g)) = look.peek()
                        && is_doc_attr(g)
                    {
                        look.next();
                        iter = look;
                        continue;
                    }
                }
                let (line, col) = pos(p.span());
                out.push(Tok {
                    kind: TokKind::Punct {
                        joint: p.spacing() == Spacing::Joint,
                    },
                    text: p.as_char().to_string(),
                    line,
                    col,
                });
            }
            TokenTree::Group(g) => {
                let (open, close) = match g.delimiter() {
                    Delimiter::Parenthesis => ("(", ")"),
                    Delimiter::Bracket => ("[", "]"),
                    Delimiter::Brace => ("{", "}"),
                    Delimiter::None => ("", ""),
                };
                let (line, col) = pos(g.span_open());
                if !open.is_empty() {
                    out.push(Tok {
                        kind: TokKind::Open,
                        text: open.into(),
                        line,
                        col,
                    });
                }
                flatten(g.stream(), out);
                if !close.is_empty() {
                    let (line, col) = pos(g.span_close());
                    out.push(Tok {
                        kind: TokKind::Close,
                        text: close.into(),
                        line,
                        col,
                    });
                }
            }
        }
    }
}

/// Split the top-level `verus! { .. }` bodies out of a file's tokens: the file with each body
/// replaced by an empty group (same span), and the bodies.
fn split_verus(ts: TokenStream) -> (TokenStream, Vec<TokenStream>) {
    let trees: Vec<TokenTree> = ts.into_iter().collect();
    let mut bodies = Vec::new();
    let mut out = Vec::with_capacity(trees.len());
    for (i, tt) in trees.iter().enumerate() {
        if let TokenTree::Group(g) = tt
            && i >= 2
            && matches!(&trees[i - 1], TokenTree::Punct(p) if p.as_char() == '!')
            && matches!(&trees[i - 2], TokenTree::Ident(id) if id == "verus")
            && !(i >= 3 && matches!(&trees[i - 3], TokenTree::Punct(p) if p.as_char() == ':'))
        {
            bodies.push(g.stream());
            let mut empty = proc_macro2::Group::new(g.delimiter(), TokenStream::new());
            empty.set_span(g.span());
            out.push(TokenTree::Group(empty));
        } else {
            out.push(tt.clone());
        }
    }
    (out.into_iter().collect(), bodies)
}

/// Tokens of a syntax node joined without spaces.
fn compact(ts: TokenStream) -> String {
    let mut toks = Vec::new();
    flatten(ts, &mut toks);
    toks.iter().map(|t| t.text.as_str()).collect()
}

fn idents_in(ts: TokenStream, out: &mut Vec<String>) {
    for tt in ts {
        match tt {
            TokenTree::Ident(i) => out.push(i.to_string()),
            TokenTree::Group(g) => idents_in(g.stream(), out),
            _ => {}
        }
    }
}

fn path_string(p: &verus_syn::Path) -> String {
    p.segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect::<Vec<_>>()
        .join("::")
}

fn is_cfg_test(attrs: &[verus_syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("cfg")
            && matches!(&a.meta, verus_syn::Meta::List(l) if {
                let t: Vec<String> = l.tokens.clone().into_iter().map(|t| t.to_string()).collect();
                t == ["test"]
            })
    })
}

fn path_attr(attrs: &[verus_syn::Attribute]) -> Option<String> {
    attrs.iter().find_map(|a| match &a.meta {
        verus_syn::Meta::NameValue(nv) if nv.path.is_ident("path") => match &nv.value {
            verus_syn::Expr::Lit(verus_syn::ExprLit {
                lit: verus_syn::Lit::Str(s),
                ..
            }) => Some(s.value()),
            _ => None,
        },
        _ => None,
    })
}

#[derive(Default)]
struct Collector {
    in_verus: bool,
    out: ParsedFile,
    error: Option<String>,
}

impl Collector {
    /// `end`: the span of the item's last token (the body's closing brace, or a `;`).
    fn record_fn(
        &mut self,
        end: Span,
        sig: &verus_syn::Signature,
        block: Option<&verus_syn::Block>,
    ) {
        let (mode, explicit) = match &sig.mode {
            verus_syn::FnMode::Spec(_) | verus_syn::FnMode::SpecChecked(_) => (FnMode::Spec, true),
            verus_syn::FnMode::Proof(_) | verus_syn::FnMode::ProofAxiom(_) => (FnMode::Proof, true),
            verus_syn::FnMode::Exec(_) => (FnMode::Exec, true),
            verus_syn::FnMode::Default => (FnMode::Exec, false),
        };
        let line = pos(sig.fn_token.span).0;
        let col = pos(sig.ident.span()).1;
        let output = match &sig.output {
            verus_syn::ReturnType::Default => String::new(),
            verus_syn::ReturnType::Type(_, _, name, ty) => {
                let ty = compact(quote_tokens(ty.as_ref()));
                match name {
                    Some(n) => format!("({}:{ty})", compact(quote_tokens(&n.1))),
                    None => ty,
                }
            }
        };
        let body_is_true = block.is_some_and(|b| {
            matches!(b.stmts.as_slice(), [verus_syn::Stmt::Expr(verus_syn::Expr::Lit(verus_syn::ExprLit {
                lit: verus_syn::Lit::Bool(v), ..
            }), None)] if v.value)
        });
        let mut signature = String::from("fn");
        signature.push_str(&compact(quote_tokens(&sig.ident)));
        signature.push_str(&compact(quote_tokens(&sig.generics)));
        signature.push('(');
        signature.push_str(&compact(quote_tokens(&sig.inputs)));
        signature.push(')');
        if !output.is_empty() {
            signature.push_str("->");
            signature.push_str(&output);
        }
        self.out.fns.push(FnInfo {
            name: sig.ident.to_string(),
            mode,
            explicit_mode: explicit,
            in_verus: self.in_verus,
            line,
            col,
            end_line: end_line(end),
            signature,
            output,
            body_is_true,
            has_body: block.is_some(),
        });
    }

    fn verus_body(&mut self, body: TokenStream) {
        match verus_syn::parse2::<verus_syn::File>(body) {
            Ok(f) => {
                let was = std::mem::replace(&mut self.in_verus, true);
                self.visit_file(&f);
                self.in_verus = was;
            }
            Err(e) => {
                let (l, c) = pos(e.span());
                if self.error.is_none() {
                    self.error = Some(format!("{l}:{c}: verus! body: {e}"));
                }
            }
        }
    }

    /// Record a `#[cfg(test)]` item from its first attribute to `end` (its last token).
    fn test_item(&mut self, attrs: &[verus_syn::Attribute], end: impl FnOnce() -> Span) {
        if is_cfg_test(attrs)
            && let Some(first) = attrs.first()
        {
            self.out
                .test_spans
                .push((pos(first.pound_token.span).0, end_line(end())));
        }
    }
}

fn quote_tokens<T: quote::ToTokens + ?Sized>(t: &T) -> TokenStream {
    let mut ts = TokenStream::new();
    t.to_tokens(&mut ts);
    ts
}

fn use_renames(tree: &verus_syn::UseTree, out: &mut Vec<UseRename>) {
    match tree {
        verus_syn::UseTree::Path(p) => use_renames(&p.tree, out),
        verus_syn::UseTree::Rename(r) => {
            let (line, col) = pos(r.ident.span());
            out.push(UseRename {
                name: r.ident.to_string(),
                rename: r.rename.to_string(),
                line,
                col,
            });
        }
        verus_syn::UseTree::Group(g) => g.items.iter().for_each(|t| use_renames(t, out)),
        verus_syn::UseTree::Name(_) | verus_syn::UseTree::Glob(_) => {}
    }
}

impl<'ast> Visit<'ast> for Collector {
    fn visit_item_fn(&mut self, i: &'ast verus_syn::ItemFn) {
        let end = i
            .semi_token
            .map_or_else(|| i.block.brace_token.span.close(), |t| t.span);
        self.test_item(&i.attrs, || end);
        let body = if i.semi_token.is_some() && i.block.stmts.is_empty() {
            None
        } else {
            Some(&*i.block)
        };
        self.record_fn(end, &i.sig, body);
        visit::visit_item_fn(self, i);
    }

    fn visit_impl_item_fn(&mut self, i: &'ast verus_syn::ImplItemFn) {
        let end = i.block.brace_token.span.close();
        self.test_item(&i.attrs, || end);
        self.record_fn(end, &i.sig, Some(&i.block));
        visit::visit_impl_item_fn(self, i);
    }

    fn visit_trait_item_fn(&mut self, i: &'ast verus_syn::TraitItemFn) {
        let end = i
            .default
            .as_ref()
            .map(|b| b.brace_token.span.close())
            .or_else(|| i.semi_token.map(|t| t.span))
            .unwrap_or_else(|| i.sig.ident.span());
        self.record_fn(end, &i.sig, i.default.as_ref());
        visit::visit_trait_item_fn(self, i);
    }

    fn visit_item_impl(&mut self, i: &'ast verus_syn::ItemImpl) {
        self.test_item(&i.attrs, || i.brace_token.span.close());
        visit::visit_item_impl(self, i);
    }

    fn visit_item_mod(&mut self, i: &'ast verus_syn::ItemMod) {
        self.test_item(&i.attrs, || {
            i.content.as_ref().map_or_else(
                || i.semi.map_or_else(|| i.ident.span(), |t| t.span),
                |c| c.0.span.close(),
            )
        });
        let (line, col) = pos(i.mod_token.span);
        self.out.mods.push(ModDecl {
            name: i.ident.to_string(),
            external: i.content.is_none(),
            cfg_test: is_cfg_test(&i.attrs),
            path_attr: path_attr(&i.attrs),
            attr_lines: i.attrs.iter().map(|a| pos(a.pound_token.span).0).collect(),
            line,
            col,
        });
        visit::visit_item_mod(self, i);
    }

    fn visit_item_use(&mut self, i: &'ast verus_syn::ItemUse) {
        self.test_item(&i.attrs, || i.semi_token.span);
        use_renames(&i.tree, &mut self.out.use_renames);
        visit::visit_item_use(self, i);
    }

    fn visit_item_type(&mut self, i: &'ast verus_syn::ItemType) {
        let (line, col) = pos(i.ident.span());
        let mut target_idents = Vec::new();
        idents_in(quote_tokens(&i.ty), &mut target_idents);
        self.out.type_aliases.push(TypeAlias {
            name: i.ident.to_string(),
            target_idents,
            line,
            col,
        });
        visit::visit_item_type(self, i);
    }

    fn visit_attribute(&mut self, a: &'ast verus_syn::Attribute) {
        let (line, col) = pos(a.pound_token.span);
        let mut arg_idents = Vec::new();
        let args = match &a.meta {
            verus_syn::Meta::List(l) => {
                idents_in(l.tokens.clone(), &mut arg_idents);
                compact(l.tokens.clone())
            }
            verus_syn::Meta::NameValue(nv) => {
                idents_in(quote_tokens(&nv.value), &mut arg_idents);
                compact(quote_tokens(&nv.value))
            }
            verus_syn::Meta::Path(_) => String::new(),
        };
        self.out.attrs.push(AttrInfo {
            path: path_string(a.path()),
            arg_idents,
            args,
            inner: matches!(a.style, verus_syn::AttrStyle::Inner(_)),
            line,
            col,
        });
        visit::visit_attribute(self, a);
    }

    fn visit_reveal_hide(&mut self, i: &'ast verus_syn::RevealHide) {
        self.out.reveals.push(pos(i.paren_token.span.open()));
        visit::visit_reveal_hide(self, i);
    }

    fn visit_broadcast_use(&mut self, i: &'ast verus_syn::BroadcastUse) {
        self.out
            .broadcast_uses
            .push(pos(i.broadcast_use_tokens.0.span));
        visit::visit_broadcast_use(self, i);
    }

    fn visit_macro(&mut self, m: &'ast verus_syn::Macro) {
        let name = m
            .path
            .segments
            .last()
            .map(|s| s.ident.to_string())
            .unwrap_or_default();
        let (line, col) = m
            .path
            .segments
            .first()
            .map_or((0, 0), |s| pos(s.ident.span()));
        self.out.macros.push(MacroCall {
            name: name.clone(),
            line,
            col,
        });
        if name == "verus" {
            // A top-level body was taken out before parsing (empty here) and is parsed by
            // `verus_body`; a nested one (inside a module) is parsed now.
            if !m.tokens.is_empty() {
                self.verus_body(m.tokens.clone());
            }
        } else if m.delimiter_is_brace()
            && let Ok(f) = verus_syn::parse2::<verus_syn::File>(m.tokens.clone())
            && !f.items.is_empty()
        {
            // An item macro whose body is items (`cfg_if! { .. }`-style): read the items in place.
            self.visit_file(&f);
        }
        visit::visit_macro(self, m);
    }
}

trait BraceDelim {
    fn delimiter_is_brace(&self) -> bool;
}

impl BraceDelim for verus_syn::Macro {
    fn delimiter_is_brace(&self) -> bool {
        matches!(self.delimiter, verus_syn::MacroDelimiter::Brace(_))
    }
}

impl ParsedFile {
    /// Parse `source` (workspace-relative `path`) into facts. `is_test_file` comes from the
    /// workspace's `test_files` globs.
    #[must_use]
    pub fn parse(path: &str, source: String, is_test_file: bool) -> Self {
        let lines = line_count(&source);
        let mut tokens = Vec::new();
        let mut c = Collector::default();
        let text = source.strip_prefix('\u{feff}').unwrap_or(&source);
        // A shebang line is not Rust; blank it so line numbers stay.
        let owned;
        let text = if text.starts_with("#!") && !text.starts_with("#![") {
            owned = text
                .find('\n')
                .map_or_else(String::new, |i| text[i..].to_string());
            owned.as_str()
        } else {
            text
        };
        match text.parse::<TokenStream>() {
            Ok(ts) => {
                flatten(ts.clone(), &mut tokens);
                // Parse the top level with the `verus!` bodies taken out (a parser walks every
                // token of its input once to buffer it), then each body on its own.
                let (outer, bodies) = split_verus(ts);
                match verus_syn::parse2::<verus_syn::File>(outer) {
                    Ok(f) => c.visit_file(&f),
                    Err(e) => {
                        let (l, col) = pos(e.span());
                        c.error = Some(format!("{l}:{col}: {e}"));
                    }
                }
                for body in bodies {
                    c.verus_body(body);
                }
            }
            Err(e) => {
                let (l, col) = pos(e.span());
                c.error = Some(format!("{l}:{col}: {e}"));
            }
        }
        let mut out = c.out;
        out.parse_error = c.error;
        out.path = path.to_string();
        out.is_test_file = is_test_file;
        out.lines = lines;
        out.tokens = tokens;
        out.test_spans.sort_unstable();
        out.fns.sort_by_key(|f| f.line);
        out.mods.sort_by_key(|m| m.line);
        out.attrs.sort_by_key(|a| a.line);
        out.macros.sort_by_key(|m| m.line);
        out.non_test_lines = if is_test_file {
            0
        } else {
            lines.saturating_sub(span_lines(&out.test_spans))
        };
        out.source = source;
        out
    }

    /// Is `line` test code (a test file, or inside a `#[cfg(test)]` item)?
    #[must_use]
    pub fn is_test_line(&self, line: u32) -> bool {
        self.is_test_file || self.test_spans.iter().any(|&(a, b)| a <= line && line <= b)
    }

    /// The text of 1-based line `n` (empty when out of range).
    #[must_use]
    pub fn line_text(&self, n: u32) -> &str {
        self.source
            .lines()
            .nth((n as usize).saturating_sub(1))
            .unwrap_or("")
    }

    /// The file name (last path segment).
    #[must_use]
    pub fn file_name(&self) -> &str {
        self.path.rsplit('/').next().unwrap_or(&self.path)
    }
}

/// Lines covered by possibly nested or overlapping spans.
fn span_lines(spans: &[(u32, u32)]) -> u32 {
    let mut total = 0;
    let mut cur: Option<(u32, u32)> = None;
    for &(a, b) in spans {
        match cur {
            Some((ca, cb)) if a <= cb + 1 => cur = Some((ca, cb.max(b))),
            Some((ca, cb)) => {
                total += cb - ca + 1;
                cur = Some((a, b));
            }
            None => cur = Some((a, b)),
        }
    }
    if let Some((a, b)) = cur {
        total += b - a + 1;
    }
    total
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn modes_and_spans() {
        let src = "verus! {\n\
                   pub open spec fn s(b: Seq<u8>) -> bool { true }\n\
                   proof fn p() {}\n\
                   exec fn e() {}\n\
                   fn d() -> bool { true }\n\
                   }\n\
                   fn plain() {}\n\
                   #[cfg(test)]\nmod tests {\n  fn t() {}\n}\n";
        let f = ParsedFile::parse("a/src/lib.rs", src.into(), false);
        assert!(f.parse_error.is_none(), "{:?}", f.parse_error);
        let modes: Vec<_> = f
            .fns
            .iter()
            .map(|f| (f.name.as_str(), f.mode, f.explicit_mode, f.in_verus))
            .collect();
        assert_eq!(
            modes,
            [
                ("s", FnMode::Spec, true, true),
                ("p", FnMode::Proof, true, true),
                ("e", FnMode::Exec, true, true),
                ("d", FnMode::Exec, false, true),
                ("plain", FnMode::Exec, false, false),
                ("t", FnMode::Exec, false, false),
            ]
        );
        assert_eq!(f.fns[0].signature, "fns(b:Seq<u8>)->bool");
        assert!(f.fns[3].body_is_true);
        assert_eq!(f.test_spans, [(8, 11)]);
        assert_eq!(f.lines, 11);
        assert_eq!(f.non_test_lines, 7);
        assert!(f.is_test_line(10));
    }

    #[test]
    fn comments_and_doc_comments_are_not_tokens() {
        let src = "/// unsafe in a doc\n// unsafe here\nconst S: &str = \"unsafe\";\n";
        let f = ParsedFile::parse("x.rs", src.into(), false);
        assert!(!f.tokens.iter().any(|t| t.is_ident("unsafe")));
        assert!(
            f.tokens
                .iter()
                .any(|t| t.kind == TokKind::Literal && t.text.contains("unsafe"))
        );
    }

    #[test]
    fn renames_aliases_reveals_attrs() {
        let src = "use a::{B as C, d::E};\ntype T = Box<B>;\nverus! {\n\
                   #[verifier::rlimit(20)]\nproof fn p() { reveal(f); }\nbroadcast use g;\n}\n";
        let f = ParsedFile::parse("x.rs", src.into(), false);
        assert!(f.parse_error.is_none(), "{:?}", f.parse_error);
        assert_eq!(f.use_renames[0].name, "B");
        assert_eq!(f.use_renames[0].rename, "C");
        assert_eq!(f.type_aliases[0].target_idents, ["Box", "B"]);
        assert_eq!(f.reveals.len(), 1);
        assert_eq!(f.broadcast_uses.len(), 1);
        assert!(f.attrs.iter().any(|a| a.path == "verifier::rlimit"));
    }
}
