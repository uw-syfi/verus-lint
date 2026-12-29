//! Parse a source file once into the immutable facts every rule reads.
//!
//! [`ParsedFile::parse`] lexes the file with `proc_macro2` (comments dropped, doc comments
//! dropped with them) into a flat token list, then parses the same tokens with `verus_syn`,
//! following `verus! { }` bodies, and records functions with their mode and span, `use` renames,
//! `type` aliases, module declarations, attributes, `reveal`/`hide`, `broadcast use`, macro
//! calls and the line spans of `#[cfg(test)]` items. A file the parser rejects keeps its tokens
//! and line counts and records the parse error; token rules still see it.

use proc_macro2::{Delimiter, Spacing, Span, TokenStream, TokenTree};
use verus_syn::spanned::Spanned;
use verus_syn::visit::{self, Visit};

/// What a token is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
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
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Tok {
    /// Kind.
    pub kind: TokKind,
    /// Text: the identifier, punctuation character, literal spelling or delimiter.
    pub text: compact_str::CompactString,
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

    /// The contents of a string literal (`"..."`, `r#".."#`, `b".."`, `c".."`), escapes kept;
    /// `None` for any other token.
    #[must_use]
    pub fn str_value(&self) -> Option<&str> {
        if self.kind != TokKind::Literal {
            return None;
        }
        let s = self.text.trim_start_matches(['b', 'c']);
        let s = s.strip_prefix('r').map_or(s, |r| r.trim_matches('#'));
        s.strip_prefix('"')?.strip_suffix('"')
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
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum FnMode {
    /// `spec fn`, `spec(checked) fn`, `open spec fn`, `closed spec fn`.
    Spec,
    /// `proof fn`, `axiom fn`, `broadcast proof fn`.
    Proof,
    /// `exec fn`, or a function with no mode (inside or outside `verus!`).
    Exec,
}

/// One function, method or trait method.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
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
    /// Line of the `fn` keyword (attributes and doc comments above it are not included).
    pub line: u32,
    /// Column of the function's name.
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
    /// Declared `pub` (a trait method, or a method of a trait impl, counts as public too).
    pub public: bool,
    /// Declared with visibility exactly `pub` (not `pub(crate)`, not inherited from a trait).
    pub declared_pub: bool,
    /// Declared `open` (`open spec fn`; not `open(crate)`, `closed` or unmarked).
    pub open: bool,
    /// Declared `open(crate)` (or another restricted `open(..)`): the body is visible inside its crate.
    pub open_crate: bool,
    /// Declared `broadcast` (`broadcast proof fn`): its `ensures` is available wherever its group is used.
    pub broadcast: bool,
    /// The last identifier of the enclosing `impl`'s self type (`Foo` in `impl<T> Trait for a::Foo<T>`).
    pub impl_self: Option<String>,
    /// The last identifier of the trait an enclosing `impl` implements.
    pub impl_trait: Option<String>,
    /// Declared inside a `trait` body.
    pub in_trait: bool,
    /// Attribute paths on the function, normalized: `#[verifier::external_body]` and
    /// `#[verifier(external_body)]` are both `verifier::external_body`.
    pub attrs: Vec<String>,
    /// Attribute paths a `#[cfg_attr(pred, ..)]` on the function applies, whatever `pred`, normalized as `attrs`
    /// (`verifier::external_body` in `#[cfg_attr(verus_keep_ghost, verifier::external_body)]`).
    pub cfg_attrs: Vec<String>,
    /// Parameters other than `self`, in order.
    pub params: Vec<Param>,
    /// The tokens of the `ensures` clause (empty without one).
    pub ensures: Vec<Tok>,
    /// The tokens of the `requires` clause (empty without one).
    pub requires: Vec<Tok>,
    /// Declared `axiom fn`: a proof function Verus trusts without a body to check.
    pub axiom: bool,
    /// Position `(line, col)` of the parameter list's closing parenthesis.
    pub params_end: (u32, u32),
    /// Positions of the body's braces (`None` without a body).
    pub body_span: Option<((u32, u32), (u32, u32))>,
    /// The function's own generic type parameter names (`T` in `fn f<T, const N: usize>`).
    pub type_params: Vec<String>,
    /// The return type as a tree (`None` for `()`).
    pub output_tree: Option<TypeTree>,
    /// The return value is declared `tracked` (`-> tracked T`, `-> (tracked r: T)`).
    pub output_tracked: bool,
}

/// An `assume_specification[ path ](..) -> T` item: a trusted specification for a function the
/// verifier does not check.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct AssumeSpecInfo {
    /// The function path inside the brackets, tokens joined without spaces.
    pub path: String,
    /// The item's own generic type parameter names.
    pub type_params: Vec<String>,
    /// The return type as a tree (`None` for `()`).
    pub output_tree: Option<TypeTree>,
    /// The return value is declared `tracked`.
    pub output_tracked: bool,
    /// The tokens of the `ensures` clause (empty without one).
    pub ensures: Vec<Tok>,
    /// Line of the `assume_specification` keyword.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// A path used as an expression (`Tracked::assume_new`, the callee of a call or a function value).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ExprPathInfo {
    /// The segment identifiers joined by `::`, generic arguments dropped; a `<T as Tr>::f` or
    /// `<T>::f` qualifier contributes the last identifier of `T` first (`Tracked::assume_new`
    /// for `<Tracked<P>>::assume_new`).
    pub path: String,
    /// Every generic argument type written in the path (turbofish or qualifier), as trees.
    pub generic_args: Vec<TypeTree>,
    /// Inside a `verus! { }` body.
    pub in_verus: bool,
    /// In code that is not compiled, as [`FieldUseInfo::ghost`] says.
    pub ghost: bool,
    /// A path pattern (`E::V =>`, which syntax trees spell as a path expression), not an expression.
    pub in_pattern: bool,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// A name that a `let`, an `if let`, a `for`, a `match` arm or a closure binds in a body.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LocalInfo {
    /// The name.
    pub name: String,
    /// Its type when that is written: by an annotation, or by a struct literal it is set to (`let x = a::T { .. }`).
    pub ty: Option<TypeTree>,
    /// It comes out of a value that holds a `&mut` borrow or a call of `iter_mut` or another `.._mut` method.
    pub by_mut: bool,
    /// Line of the name.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// The type annotation of a `let` (`let x: T = ..`, `let tracked x: T = ..`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LetTypeInfo {
    /// The annotated type.
    pub tree: TypeTree,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// A `cfg` or `cfg_attr` attribute on a ghost statement.
///
/// A ghost statement is a `proof { }` block (expression or statement), a `let ghost` or a
/// `let tracked`. Verus ignores the attribute there, so the statement is kept whatever the
/// configuration.
// Deserialize: by hand in `crate::cache` (a `&'static str` field).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct CfgGhostStmt {
    /// The statement: `proof { }`, `let ghost` or `let tracked`.
    pub stmt: &'static str,
    /// The attribute, tokens joined without spaces (`cfg(not(feature="x"))`).
    pub attr: String,
    /// Line of the attribute's `#`.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// One function parameter.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct Param {
    /// The bound name, if the pattern is a plain identifier (`n` in `n: u64`, `mut n: u64`).
    pub name: Option<String>,
    /// The type, tokens joined without spaces.
    pub ty: String,
    /// The type as a tree.
    pub tree: TypeTree,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// The function enclosing a construct.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct FnCtx {
    /// Name.
    pub name: String,
    /// Mode.
    pub mode: FnMode,
    /// The enclosing `impl`'s self type (last identifier).
    pub impl_self: Option<String>,
}

/// A struct pattern that ignores fields: `Foo { a, .. }` (`tuple: false`) or `Foo(..)` / `Foo(a, ..)`
/// (`tuple: true`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct RestPattern {
    /// The struct or variant path, segments joined by `::`.
    pub path: String,
    /// A tuple-struct pattern.
    pub tuple: bool,
    /// Binds or matches at least one field (`Foo { a, .. }`), unlike `Foo { .. }`.
    pub binds: bool,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// A place an expression builds a value of a named type from its parts.
///
/// Either a struct expression (`Foo { a, b }`, `Self { .. }`, `E::V { .. }`), or a path used as a value or
/// callee whose last or second-to-last segment starts with an uppercase letter or is `Self` (`Foo(a)`, `Foo`,
/// `E::V(a)`, `Self(a)`): what a tuple-struct, unit-struct or enum-variant construction looks like (Rust names
/// types and variants in `CamelCase`). Inside a macro call's arguments every path counts, whatever its case: the
/// comma- or `;`-separated expressions (`vec![Foo { .. }; n]`), and the scrutinee and guard of a pattern-taking
/// macro (`matches!`), whose pattern builds nothing. A macro whose arguments do not parse as those is recorded in
/// [`ParsedFile::unparsed_macros`] instead.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ConstructionInfo {
    /// The path's segment identifiers joined by `::`, generic arguments dropped.
    pub path: String,
    /// A struct expression (`Foo { .. }`); else a path (`Foo(..)`, `Foo`, `E::V`).
    pub braced: bool,
    /// Inside a `verus! { }` body.
    pub in_verus: bool,
    /// In code that is not compiled, as [`FieldUseInfo::ghost`] says.
    pub ghost: bool,
    /// Line of the path's first segment.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// How an expression uses a field place ([`FieldUseInfo`]).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum FieldUse {
    /// The left side of an assignment, plain or compound (`x.f = ..`, `x.f += ..`, `x.f[i] = ..`).
    Assign,
    /// Borrowed mutably (`&mut x.f`).
    MutRef,
    /// The receiver of a method call, by its name (`x.f.clear()`); `write!` and `writeln!` count as `write_fmt`
    /// on their first argument.
    Method(String),
}

/// A field place an expression may change.
///
/// An assignment's left side, a `&mut` operand or a method call's receiver, rooted in a field access and reached
/// through field accesses, indexing, parentheses and dereferences.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct FieldUseInfo {
    /// The field names on the place, innermost first (`x.a.b` gives `b`, `a`); a positional field by its index.
    pub fields: Vec<String>,
    /// The place starts at `self` (`self.a.b`).
    pub on_self: bool,
    /// The identifier the place starts at, when it starts at a one-segment path (`p` in `p.0 = 1`, `self`).
    pub base: Option<String>,
    /// How it is used.
    pub how: FieldUse,
    /// Inside a `verus! { }` body.
    pub in_verus: bool,
    /// In code that is not compiled: the body of a `spec` or `proof` function, a contract clause, a loop's clause, an
    /// `assert` or `assume`, a `proof { }` block, a `let ghost` or `let tracked`.
    pub ghost: bool,
    /// Line of the place.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// A macro call whose arguments this parser cannot read as expressions (a `macro_rules!` definition, a
/// macro with its own syntax): what it names, so a rule can fail closed on it.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct UnparsedMacroInfo {
    /// The macro's name (last path segment).
    pub name: String,
    /// Every identifier in its arguments, sorted and deduplicated.
    pub idents: Vec<String>,
    /// What follows a `.` (field names as in `$s.n = 0`, numbers as in `$s.0`, and `$` as in `$s.$f`), sorted and
    /// deduplicated.
    pub dotted: Vec<String>,
    /// Those of `dotted` that no argument list follows, so a field and no method (`n` in `$s.n.len()`), and `$`.
    pub fields: Vec<String>,
    /// Inside a `verus! { }` body.
    pub in_verus: bool,
    /// Line of the macro name.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// The value a pattern is matched against ([`PatternBindInfo`]).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum Scrutinee {
    /// `self`.
    SelfValue,
    /// A `&mut` borrow (`&mut x`).
    MutRef,
    /// A dereference of a one-segment path (`*x`, `*self`).
    Deref(String),
    /// A one-segment path (`x`).
    Path(String),
    /// A place rooted in a field access, as [`FieldUseInfo`] reads it.
    Field {
        /// The field names on the place, innermost first.
        fields: Vec<String>,
        /// The identifier the place starts at, when a one-segment path.
        base: Option<String>,
    },
    /// Anything else (a call, a literal, ..).
    Other,
}

/// A pattern matched against a value (`let`, a `match` arm, `if let`, `while let`) that binds by `ref mut` or
/// destructures a struct or variant by name.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct PatternBindInfo {
    /// The paths of the struct and tuple-struct patterns in it that bind at least one field (`T` in
    /// `T { a, .. }`, `Self` in `Self(x)`, `E::V` in `E::V(n)`), segments joined by `::`.
    pub paths: Vec<String>,
    /// It binds something by `ref mut`.
    pub ref_mut: bool,
    /// What it is matched against.
    pub scrutinee: Scrutinee,
    /// Inside a `verus! { }` body.
    pub in_verus: bool,
    /// Line of the pattern.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// One `match` arm.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "independent facts about one arm"
)]
pub struct ArmInfo {
    /// The whole pattern is `_` (a catch-all).
    pub wildcard: bool,
    /// The whole pattern is a bare binding (`other =>`), also a catch-all.
    pub binding: bool,
    /// Has an `if` guard.
    pub guarded: bool,
    /// The body is a literal (`true`, `0`).
    pub body_is_lit: bool,
    /// Field-ignoring struct patterns anywhere in the arm's pattern.
    pub rests: Vec<RestPattern>,
    /// For a catch-all arm: the body's tokens joined without spaces, at most 120 characters.
    pub body: String,
    /// The enclosing function.
    pub func: Option<FnCtx>,
    /// Line of the pattern.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// What a closure's body is.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum ClosureBody {
    /// A single identifier (`|x| x`).
    Ident(String),
    /// A literal, as spelled (`|_| true`, `|_| 0`).
    Lit(String),
    /// Anything else.
    Other,
}

/// A closure that is not the operand of a quantifier (`forall|x| ..`, `exists`, `choose`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ClosureInfo {
    /// Each parameter's pattern, tokens joined without spaces and the type dropped (`x`, `_`).
    pub params: Vec<String>,
    /// The body.
    pub body: ClosureBody,
    /// The enclosing function.
    pub func: Option<FnCtx>,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
    /// Position `(line, col)` of the closure's last character.
    pub end: (u32, u32),
    /// The call this closure is a direct argument of: the called path's last segment, or the
    /// method's name (`run(|| ..)`, `x.run(t, || ..)`).
    pub arg_of: Option<String>,
    /// The local a `let name = |..| ..;` binds this closure to.
    pub bound_to: Option<String>,
}

/// A `reveal(..)`, `reveal_with_fuel(..)` or `hide(..)`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct RevealInfo {
    /// The revealed path, segments joined by `::`.
    pub path: String,
    /// A `hide`.
    pub hide: bool,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// One path a `use` item imports, groups expanded: `use a::{b::C, d::*};` gives `a::b::C` and `a::d::*`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct UsePath {
    /// Segments joined by `::` (a leading `::` dropped); a glob ends in `::*`.
    pub path: String,
    /// Written `pub` alone, not `pub(crate)`.
    pub public: bool,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// What a type definition is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum TypeKind {
    /// `struct`.
    Struct,
    /// `enum`.
    Enum,
    /// `type` alias.
    Alias,
}

impl TypeKind {
    /// The keyword.
    #[must_use]
    pub const fn keyword(self) -> &'static str {
        match self {
            Self::Struct => "struct",
            Self::Enum => "enum",
            Self::Alias => "type",
        }
    }
}

/// An item-level `struct`, `enum` or `type` definition.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TypeDef {
    /// Which.
    pub kind: TypeKind,
    /// The name.
    pub name: String,
    /// Declared `pub` (not `pub(crate)` or private).
    pub public: bool,
    /// For a struct with exactly one field: that field's type, tokens joined without spaces.
    pub single_field: Option<String>,
    /// For a struct: every field, named or positional, in order (empty for a unit struct).
    pub fields: Vec<StructField>,
    /// Traits named in the item's `#[derive(..)]` attributes (last path segment), in order.
    pub derives: Vec<DeriveInfo>,
    /// Traits a `#[cfg_attr(pred, derive(..))]` on the item derives, whatever `pred`, each at that attribute.
    pub cfg_derives: Vec<DeriveInfo>,
    /// The identifiers inside the item's `#[repr(..)]` attributes (`C`, `align` in
    /// `#[repr(C, align(8))]`), in order.
    pub repr: Vec<String>,
    /// The names of the generic parameters when every one is a type parameter; `None` when
    /// the item has a lifetime or a const parameter.
    pub type_params: Option<Vec<String>>,
    /// For a `type` alias: the target type, tokens joined without spaces.
    pub target: Option<String>,
    /// Declared inside a `verus!` body.
    pub in_verus: bool,
    /// Line of the name.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// One field of a struct, named (`pub a: u64`) or positional (`pub u64` in a tuple struct).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "independent facts about one field"
)]
pub struct StructField {
    /// The name; `None` for a positional field.
    pub name: Option<String>,
    /// The type, tokens joined without spaces.
    pub ty: String,
    /// The type as a tree.
    pub tree: TypeTree,
    /// The field itself is declared `pub` (not `pub(crate)` or private), whatever the struct's
    /// own visibility.
    pub public: bool,
    /// The field is declared with a restricted visibility (`pub(crate)`, `pub(super)`, `pub(in ..)`).
    pub restricted: bool,
    /// A ghost field: declared `ghost` or `tracked`, or of type `Ghost<..>` or `Tracked<..>` (by the last segment of
    /// its path).
    pub ghost: bool,
    /// Declared `tracked`: it holds its type's authority as `Tracked<..>` does.
    pub tracked: bool,
    /// Line of the name, or of the type for a positional field.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// A trait named in a `#[derive(..)]` attribute.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct DeriveInfo {
    /// The last path segment (`Clone` in `core::clone::Clone`).
    pub name: String,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// A top-level item of a file (outside any module, function or impl; the items of a top-level
/// `verus! { }` body count): what a crate root exports when the item is `pub`.
// Deserialize: by hand in `crate::cache` (a `&'static str` field).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
pub struct SurfaceItem {
    /// The item keyword: `mod`, `fn`, `struct`, `enum`, `union`, `type`, `trait`, `const`,
    /// `static` or `use`.
    pub keyword: &'static str,
    /// The name; for `use`, one imported path (groups expanded, a glob ends in `::*`).
    pub name: String,
    /// For `use .. as X`: the new name.
    pub rename: Option<String>,
    /// Declared `pub` (not `pub(crate)` or private).
    pub public: bool,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// A named struct field.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct FieldInfo {
    /// The struct.
    pub strukt: String,
    /// The field.
    pub name: String,
    /// The type, tokens joined without spaces.
    pub ty: String,
    /// Both the struct and the field are `pub`.
    pub public: bool,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// What a [`TypeSite`] is.
#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Serialize, serde::Deserialize,
)]
pub enum SiteKind {
    /// A function parameter (`owner` is the function).
    Param,
    /// A function's return type (`owner` is the function).
    Return,
    /// A struct field, named or positional, or an enum variant's field (`owner` is `S` or `E::V`).
    Field,
    /// A `type` alias's target (`owner` is the alias).
    Alias,
    /// A `const` item's or associated const's type (`owner` is the const).
    Const,
    /// A `static` item's type (`owner` is the static).
    Static,
}

/// One place where a type is written in an item's interface: a parameter, a return type, a field,
/// a `type` alias target, or a `const`/`static` type.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TypeSite {
    /// The position.
    pub kind: SiteKind,
    /// The function, struct (`S`), enum variant (`E::V`), alias, const or static.
    pub owner: String,
    /// The parameter or field name when it is a plain identifier (`None` for positional fields,
    /// patterns, returns, aliases, consts and statics).
    pub name: Option<String>,
    /// Field index for a positional field (`0` in `S(u8)`).
    pub index: Option<usize>,
    /// Visible outside the crate by the same test `FnInfo::public` and `FieldInfo::public` use.
    pub public: bool,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
    /// The written type and every type nested in it, tokens joined without spaces: see [`type_nodes`].
    pub nodes: Vec<String>,
    /// For a parameter or return type: the trait whose method this is, declared in a `trait` body
    /// or implemented by an enclosing `impl Trait for ..` (its last identifier).
    #[serde(default)]
    pub of_trait: Option<String>,
    /// The site is in a method declared in a `trait` body (not in an impl of it).
    #[serde(default)]
    pub in_trait_decl: bool,
}

/// The type `ty` and every type written inside it, each as tokens joined without spaces.
///
/// The walk goes through every wrapper (`&T`, `&mut T`, `[T]`, `[T; N]`, `*const T`, `*mut T`,
/// tuples, generic arguments and associated-type bindings, `impl Trait` and `dyn Trait` bounds,
/// function pointer and Verus `spec_fn` arguments and returns). A path type also contributes
/// each of its path suffixes (`std::vec::Vec<u8>` gives `vec::Vec<u8>` and `Vec<u8>`), so a
/// pattern written without the module path still matches. Whole nodes are compared, so the
/// lost space in `&mut Vec` (`&mutVec`) cannot hide the `Vec` inside.
#[must_use]
pub fn type_nodes(ty: &verus_syn::Type) -> Vec<String> {
    struct Walk(Vec<String>);
    impl<'ast> Visit<'ast> for Walk {
        fn visit_type(&mut self, t: &'ast verus_syn::Type) {
            self.0.push(compact(quote_tokens(t)));
            if let verus_syn::Type::Path(p) = t
                && p.qself.is_none()
            {
                let segs: Vec<String> = p
                    .path
                    .segments
                    .iter()
                    .map(|s| compact(quote_tokens(s)))
                    .collect();
                for k in 1..segs.len() {
                    self.0.push(segs[k..].join("::"));
                }
            }
            visit::visit_type(self, t);
        }
    }
    let mut w = Walk(Vec::new());
    w.visit_type(ty);
    w.0
}

/// A written type as a tree.
///
/// The type, and the types written directly inside it (generic arguments, the referent of a
/// reference, slice and array elements, tuple members, ...), each a tree of its own.
/// [`type_nodes`] lists the same types flat.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TypeTree {
    /// The type, tokens joined without spaces.
    pub text: String,
    /// For a path type (no `<T as Trait>::` qualifier): its last segment's identifier (`Vec` in
    /// `std::vec::Vec<u8>`).
    pub ident: Option<String>,
    /// A path type of one segment with no generic arguments (`u64`, `T`, `Count`).
    pub bare: bool,
    /// The types written directly inside it.
    pub children: Vec<Self>,
}

impl TypeTree {
    /// Does the tree, below its root, hold a node satisfying `p`?
    pub fn any_below(&self, p: &impl Fn(&Self) -> bool) -> bool {
        self.children.iter().any(|c| p(c) || c.any_below(p))
    }
}

/// The tree of a written type ([`TypeTree`]).
#[must_use]
pub fn type_tree(ty: &verus_syn::Type) -> TypeTree {
    struct Kids(Vec<TypeTree>);
    impl<'ast> Visit<'ast> for Kids {
        fn visit_type(&mut self, t: &'ast verus_syn::Type) {
            self.0.push(type_tree(t));
        }
    }
    let mut kids = Kids(Vec::new());
    visit::visit_type(&mut kids, ty);
    let (ident, bare) = match ty {
        verus_syn::Type::Path(p) if p.qself.is_none() => (
            p.path.segments.last().map(|s| s.ident.to_string()),
            p.path.leading_colon.is_none()
                && p.path.segments.len() == 1
                && p.path.segments[0].arguments.is_none(),
        ),
        _ => (None, false),
    };
    TypeTree {
        text: compact(quote_tokens(ty)),
        ident,
        bare,
        children: kids.0,
    }
}

/// A `use` binding that renames: `use a::b::Thing as Other;`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct UseRename {
    /// The original name.
    pub name: String,
    /// The path segments before the original name (`a`, `b`), as written.
    pub path: Vec<String>,
    /// The new name.
    pub rename: String,
    /// Visible outside its module (`pub`, `pub(crate)`, `pub(super)`, `pub(in ..)`).
    pub exported: bool,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// `type Alias = Target;`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TypeAlias {
    /// The alias.
    pub name: String,
    /// Identifiers the target type mentions.
    pub target_idents: Vec<String>,
    /// The segments of the target's path when the target is a plain path type (`a::B<T>` gives
    /// `a`, `B`; a reference, tuple or qualified path gives none).
    pub head: Vec<String>,
    /// Visible outside its module (`pub`, `pub(crate)`, `pub(super)`, `pub(in ..)`).
    pub exported: bool,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// `mod name;` or `mod name { .. }`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "independent facts of one declaration"
)]
pub struct ModDecl {
    /// The module name.
    pub name: String,
    /// Declared without a body (`mod name;`).
    pub external: bool,
    /// Carries `#[cfg(test)]`.
    pub cfg_test: bool,
    /// The features of a `#[cfg(feature = "x")]` or `#[cfg(any(test, feature = "x", ..))]` it carries
    /// (empty for any other cfg): test code when every one is in `[ast] test_features`.
    pub cfg_features: Vec<String>,
    /// The compiler cfgs one of which has to be set for it to compile ([`ParsedFile::cfg_spans`]).
    pub cfg_names: Vec<String>,
    /// The value of `#[path = ".."]`, if any.
    pub path_attr: Option<String>,
    /// The values of `#[cfg_attr(.., path = "..")]`: its file in some configurations.
    pub cfg_paths: Vec<String>,
    /// A `path` attribute here or on an enclosing inline module that this parser cannot settle.
    pub path_unclear: bool,
    /// In the arguments of a macro other than `verus!`, which may put it anywhere or nowhere.
    pub in_macro: bool,
    /// The inline modules around it, outermost first, each with its `#[path]` (a directory).
    pub inline: Vec<(String, Option<String>)>,
    /// Lines of the module's own (outer) attributes.
    pub attr_lines: Vec<u32>,
    /// Line of the `mod` keyword.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// An attribute: its path (`verifier::external_body`, `verifier`, `trigger`) and the
/// identifiers in its arguments (`rlimit` in `#[verifier::rlimit(20)]` and `#[verifier(rlimit(20))]`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct AttrInfo {
    /// Path segments joined by `::`.
    pub path: String,
    /// Identifiers inside the arguments.
    pub arg_idents: Vec<String>,
    /// The arguments' tokens joined without spaces (`20` in `#[verifier::rlimit(20)]`).
    pub args: String,
    /// An inner attribute (`#![..]`).
    pub inner: bool,
    /// For `#[cfg_attr(pred, a, b(..))]`: the attributes it applies (`a`, `b`), nested
    /// `cfg_attr`s flattened; empty otherwise.
    pub cfg_attr: Vec<NestedAttr>,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// An attribute a `cfg_attr` applies.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct NestedAttr {
    /// Path segments joined by `::`.
    pub path: String,
    /// Identifiers inside the arguments.
    pub arg_idents: Vec<String>,
}

/// A macro invocation (`println!(..)`, `verus! { }`, `assert!(..)`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct MacroCall {
    /// The last path segment.
    pub name: String,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// What a documentable item is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum ItemKind {
    /// `const` (free, associated or trait).
    Const,
    /// `static`.
    Static,
    /// `fn` (free, method or trait method).
    Fn,
    /// `struct`.
    Struct,
    /// `enum`.
    Enum,
    /// `type` alias.
    Type,
    /// `trait`.
    Trait,
    /// `mod`.
    Mod,
}

impl ItemKind {
    /// Every kind, in keyword order of the table above.
    pub const ALL: [Self; 8] = [
        Self::Const,
        Self::Static,
        Self::Fn,
        Self::Struct,
        Self::Enum,
        Self::Type,
        Self::Trait,
        Self::Mod,
    ];

    /// The keyword.
    #[must_use]
    pub const fn keyword(self) -> &'static str {
        match self {
            Self::Const => "const",
            Self::Static => "static",
            Self::Fn => "fn",
            Self::Struct => "struct",
            Self::Enum => "enum",
            Self::Type => "type",
            Self::Trait => "trait",
            Self::Mod => "mod",
        }
    }

    /// The kind whose keyword is `s`.
    #[must_use]
    pub fn from_keyword(s: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|k| k.keyword() == s)
    }
}

/// One `trait` definition and the items an impl must supply only in a Verus build.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TraitInfo {
    /// The trait's name.
    pub name: String,
    /// Inside a `verus! { }` body.
    pub in_verus: bool,
    /// Ghost items without a default: `spec fn` and `proof fn` declarations, and any item
    /// gated on `cfg(verus_keep_ghost)` (not under `not`). Plain Rust compiles none of them,
    /// so an impl must supply them only when Verus compiles the trait.
    pub ghost_required: Vec<String>,
    /// Exec methods (`exec fn` or no mode, not under `cfg(verus_keep_ghost)`) with a contract
    /// clause verified code relies on: `requires`, `ensures`, `returns` or `no_unwind`, in
    /// declaration order, with or without a default body. Plain Rust erases every clause.
    pub contract_fns: Vec<String>,
    /// Line of the trait's name.
    pub line: u32,
    /// Column of the trait's name.
    pub col: u32,
}

/// One `impl Trait for Type` block (negative impls excluded).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TraitImplInfo {
    /// The last identifier of the trait path (`Device` in `impl a::Device for X`).
    pub trait_name: String,
    /// The trait path as written, tokens joined without spaces (`a::Device<T>`).
    pub trait_path: String,
    /// The last identifier of the self type.
    pub self_type: Option<String>,
    /// Inside a `verus! { }` body.
    pub in_verus: bool,
    /// Names of the functions, constants and types the impl defines.
    pub items: Vec<String>,
    /// Line of the `impl` keyword.
    pub line: u32,
    /// Column of the `impl` keyword.
    pub col: u32,
}

/// A documentable item and its doc comment.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ItemDoc {
    /// Which kind of item.
    pub kind: ItemKind,
    /// The name (`_` for `const _: () = ..`).
    pub name: String,
    /// Declared `pub` (not `pub(crate)` or private).
    pub public: bool,
    /// The values of its `#[doc = ".."]` attributes (its `///` lines) joined by newlines; `None`
    /// when it has none. `#[doc(hidden)]` and other doc attributes that carry no text are not text.
    pub doc: Option<String>,
    /// Line of the name.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// One variant of an enum (rustdoc renders its doc on the enum's page).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct VariantInfo {
    /// The enum's name.
    pub enum_name: String,
    /// Line of the enum's name.
    pub enum_line: u32,
    /// The variant's name.
    pub name: String,
    /// The enum is declared `pub`.
    pub public: bool,
    /// The enum is gated on `cfg(verus_keep_ghost)` (not under `not`): plain Rust compiles it out.
    pub ghost_only: bool,
    /// Line of the variant's name.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// One `broadcast group` item. Plain Rust (Verus's erasure) keeps a stub of it, so rustdoc
/// renders its doc, unlike the doc of a `spec fn` or `proof fn`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct BroadcastGroupInfo {
    /// The group's name.
    pub name: String,
    /// Declared `pub` (not `pub(crate)` or private).
    pub public: bool,
    /// Gated on `cfg(verus_keep_ghost)` (not under `not`).
    pub ghost_only: bool,
    /// Line of the name.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// Why a numeric literal in a [`LiteralExempt`] span is not a magic number.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum ExemptReason {
    /// Inside a `const` item: its type (array lengths) and initializer.
    ConstItem,
    /// Inside a `static` item: its type and initializer.
    StaticItem,
    /// Inside an attribute (`#[verifier::rlimit(20)]`).
    Attribute,
    /// The right operand of `<<`, `>>`, `<<=` or `>>=`.
    ShiftOperand,
    /// The arguments of a call to the named method.
    MethodArgs(String),
    /// The body of an invocation of the named macro.
    MacroBody(String),
}

/// A source span, both ends inclusive, in which numeric literals carry an [`ExemptReason`].
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct LiteralExempt {
    /// First position `(line, col)`.
    pub from: (u32, u32),
    /// Last position `(line, col)`.
    pub to: (u32, u32),
    /// Why literals here are exempt.
    pub why: ExemptReason,
}

impl LiteralExempt {
    /// Does the span hold position `at`?
    #[must_use]
    pub fn contains(&self, at: (u32, u32)) -> bool {
        self.from <= at && at <= self.to
    }
}

/// One `broadcast use` item.
#[derive(Debug, Clone, serde::Serialize, serde::Deserialize)]
pub struct BroadcastUseInfo {
    /// Line of the `broadcast` keyword.
    pub line: u32,
    /// Column of the `broadcast` keyword.
    pub col: u32,
    /// Each path it names, tokens joined without spaces (`a::group_x_defs`).
    pub paths: Vec<String>,
    /// Inside a function body (a proof's own `broadcast use`), not at module scope.
    pub in_fn: bool,
}

/// One binder of a quantifier (`forall|x: T| ..`, `exists|..|`, `choose|..|`).
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct QuantBinder {
    /// The bound name (the pattern's tokens joined without spaces for a non-identifier pattern).
    pub name: String,
    /// The written type, tokens joined without spaces (`LoggedStore<PagedKv>`); `None` when untyped.
    pub ty: Option<String>,
    /// Every identifier of the written type (`LoggedStore`, `PagedKv`).
    pub ty_idents: Vec<String>,
    /// When the written type is a type parameter in scope (of the enclosing function, `impl` or
    /// `trait`): the last path segment of each of its trait bounds, inline or in a `where` clause.
    pub param_bounds: Option<Vec<String>>,
    /// Line.
    pub line: u32,
    /// Column.
    pub col: u32,
}

/// A call among the conjuncts of a quantifier's guard: `name(args..)`.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct GuardCall {
    /// The called path's last segment.
    pub name: String,
    /// The arguments that are a single identifier, by name.
    pub args: Vec<String>,
}

/// A quantifier (`forall`, `exists`, `choose`) with its binders and guard.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct QuantInfo {
    /// The binders, in order.
    pub binders: Vec<QuantBinder>,
    /// The calls among the `&&` / `&&&` conjuncts (through parentheses) of the antecedent of the
    /// body's top-level `==>`; empty when the body is no implication.
    pub guard: Vec<GuardCall>,
    /// The enclosing function.
    pub func: Option<FnCtx>,
    /// Line of the opening `|`.
    pub line: u32,
    /// Column of the opening `|`.
    pub col: u32,
}

/// Facts of one parsed source file. Immutable after [`ParsedFile::parse`].
#[derive(Debug, Clone, Default, serde::Serialize, serde::Deserialize)]
pub struct ParsedFile {
    /// Workspace-relative path, `/`-separated.
    pub path: String,
    /// Index of the owning crate in [`crate::Workspace::crates`], if any.
    #[serde(skip)]
    pub crate_index: Option<usize>,
    /// The source text.
    #[serde(skip)]
    pub source: String,
    /// The whole file is test code (it matches `[ast] test_files`).
    pub is_test_file: bool,
    /// Line spans `(first, last)` of `#[cfg(test)]` items.
    pub test_spans: Vec<(u32, u32)>,
    /// Line spans `(first, last, features)` of items gated by `#[cfg(feature = "x")]` or
    /// `#[cfg(any(test, feature = "x", ..))]`: test code when every feature is in `[ast] test_features`
    /// ([`crate::Workspace::apply_test_features`] moves them into `test_spans`).
    pub feature_spans: Vec<(u32, u32, Vec<String>)>,
    /// Line spans `(first, last, names)` of items, statements, fields, field values and match arms that
    /// compile only when one of the plain cfgs `names` is set: `#[cfg(x)]`, `#[cfg(any(x, y))]` with
    /// nothing but such alternatives, `#[cfg(all(x, ..))]`. `test` is a name like any other here, and
    /// `not(..)`, a feature or any `key = "value"` gives none.
    pub cfg_spans: Vec<(u32, u32, Vec<String>)>,
    /// Lines in the file.
    pub lines: u32,
    /// Lines outside test code: 0 for a test file, else `lines` minus the lines of `test_spans`.
    pub non_test_lines: u32,
    /// Flat token list, comments and doc comments dropped.
    pub tokens: Vec<Tok>,
    /// Token positions by text, built on first use ([`ParsedFile::positions`]).
    #[serde(skip)]
    token_index: std::sync::OnceLock<std::collections::HashMap<String, Vec<usize>>>,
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
    /// `broadcast use` items with their paths and whether they sit inside a function body.
    pub broadcast_use_items: Vec<BroadcastUseInfo>,
    /// `reveal`/`hide` targets.
    pub reveal_targets: Vec<RevealInfo>,
    /// `match` arms.
    pub arms: Vec<ArmInfo>,
    /// Closures (quantifier bodies excluded).
    pub closures: Vec<ClosureInfo>,
    /// Paths imported by `use` items.
    pub use_paths: Vec<UsePath>,
    /// Named struct fields.
    pub fields: Vec<FieldInfo>,
    /// `assume_specification` items.
    pub assume_specs: Vec<AssumeSpecInfo>,
    /// Quantifiers (`forall`, `exists`, `choose`) with their binders and guards.
    pub quantifiers: Vec<QuantInfo>,
    /// Paths used as expressions, in source order.
    pub expr_paths: Vec<ExprPathInfo>,
    /// Method calls with a turbofish (`x.parse::<T>()`): `path` is the method's name.
    pub turbofish_methods: Vec<ExprPathInfo>,
    /// The names bound in bodies, parameters aside.
    pub locals: Vec<LocalInfo>,
    /// Struct, tuple-struct, unit-struct and enum-variant constructions ([`ConstructionInfo`]).
    pub constructions: Vec<ConstructionInfo>,
    /// Field places an expression may change ([`FieldUseInfo`]).
    pub field_uses: Vec<FieldUseInfo>,
    /// Macro calls whose arguments do not parse as expressions ([`UnparsedMacroInfo`]).
    pub unparsed_macros: Vec<UnparsedMacroInfo>,
    /// Patterns that bind by `ref mut` or destructure a struct or variant by name ([`PatternBindInfo`]).
    pub pattern_binds: Vec<PatternBindInfo>,
    /// `let` type annotations, in source order.
    pub let_types: Vec<LetTypeInfo>,
    /// `cfg` and `cfg_attr` attributes on ghost statements (`proof { }`, `let ghost`, `let
    /// tracked`), in source order.
    pub cfg_ghost_stmts: Vec<CfgGhostStmt>,
    /// Every type written in an item interface: parameters, returns, struct and enum fields,
    /// `type` alias targets, `const` and `static` types.
    pub type_sites: Vec<TypeSite>,
    /// Item-level `struct`, `enum` and `type` definitions.
    pub types: Vec<TypeDef>,
    /// Top-level items, `pub` or not, in source order.
    pub surface: Vec<SurfaceItem>,
    /// Documentable items (consts, statics, functions, types, traits, modules) with their docs.
    pub items: Vec<ItemDoc>,
    /// Enum variants.
    pub variants: Vec<VariantInfo>,
    /// `broadcast group` items.
    pub broadcast_groups: Vec<BroadcastGroupInfo>,
    /// Trait definitions.
    pub traits: Vec<TraitInfo>,
    /// Trait impls.
    pub trait_impls: Vec<TraitImplInfo>,
    /// Spans in which numeric literals are exempt from magic-number rules, each with its reason.
    pub literal_exempt: Vec<LiteralExempt>,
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

/// Position `(line, col)` of a span's last character, 1-based like [`pos`].
fn last_pos(span: Span) -> (u32, u32) {
    let e = span.end();
    (
        u32::try_from(e.line).unwrap_or(u32::MAX),
        u32::try_from(e.column.max(1)).unwrap_or(u32::MAX),
    )
}

/// The text of an item's `#[doc = ".."]` attributes, joined by newlines.
fn doc_text(attrs: &[verus_syn::Attribute]) -> Option<String> {
    let lines: Vec<String> = attrs
        .iter()
        .filter(|a| a.path().is_ident("doc"))
        .filter_map(|a| match &a.meta {
            verus_syn::Meta::NameValue(nv) => match &nv.value {
                verus_syn::Expr::Lit(verus_syn::ExprLit {
                    lit: verus_syn::Lit::Str(s),
                    ..
                }) => Some(s.value()),
                _ => None,
            },
            _ => None,
        })
        .collect();
    if lines.is_empty() {
        None
    } else {
        Some(lines.join("\n"))
    }
}

/// The open and close positions of a macro's delimiters.
fn macro_delims(m: &verus_syn::Macro) -> ((u32, u32), (u32, u32)) {
    let d = match &m.delimiter {
        verus_syn::MacroDelimiter::Paren(p) => p.span,
        verus_syn::MacroDelimiter::Brace(b) => b.span,
        verus_syn::MacroDelimiter::Bracket(b) => b.span,
    };
    (pos(d.open()), last_pos(d.close()))
}

/// Is this bracket group the body of `#[doc = ".."]`, a lexed doc comment? Any other `#[doc ..]` holds code: a macro
/// can match its tokens and use them elsewhere.
fn is_doc_attr(group: &proc_macro2::Group) -> bool {
    group.delimiter() == Delimiter::Bracket
        && matches!(
            group.stream().into_iter().collect::<Vec<_>>().as_slice(),
            [TokenTree::Ident(i), TokenTree::Punct(p), TokenTree::Literal(_)] if i == "doc" && p.as_char() == '='
        )
}

/// The flat tokens of a `requires` or `ensures` clause (empty without one).
fn clause_tokens(c: Option<&verus_syn::Specification>) -> Vec<Tok> {
    let mut out = Vec::new();
    if let Some(c) = c {
        flatten(quote_tokens(c), &mut out);
    }
    out
}

fn flatten(ts: TokenStream, out: &mut Vec<Tok>) {
    let mut iter = ts.into_iter().peekable();
    while let Some(tt) = iter.next() {
        match tt {
            TokenTree::Ident(i) => {
                let (line, col) = pos(i.span());
                out.push(Tok {
                    kind: TokKind::Ident,
                    text: compact_str::format_compact!("{i}"),
                    line,
                    col,
                });
            }
            TokenTree::Literal(l) => {
                let (line, col) = pos(l.span());
                out.push(Tok {
                    kind: TokKind::Literal,
                    text: compact_str::format_compact!("{l}"),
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
                    text: compact_str::format_compact!("{}", p.as_char()),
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

/// The identifiers inside every `#[repr(..)]` among `attrs`.
fn repr_idents(attrs: &[verus_syn::Attribute]) -> Vec<String> {
    let mut out = Vec::new();
    for a in attrs {
        if a.path().is_ident("repr")
            && let verus_syn::Meta::List(l) = &a.meta
        {
            idents_in(l.tokens.clone(), &mut out);
        }
    }
    out
}

fn path_string(p: &verus_syn::Path) -> String {
    p.segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect::<Vec<_>>()
        .join("::")
}

fn last_ident_of_type(ty: &verus_syn::Type) -> Option<String> {
    match ty {
        verus_syn::Type::Path(p) => p.path.segments.last().map(|s| s.ident.to_string()),
        verus_syn::Type::Reference(r) => last_ident_of_type(&r.elem),
        verus_syn::Type::Paren(p) => last_ident_of_type(&p.elem),
        verus_syn::Type::Group(g) => last_ident_of_type(&g.elem),
        _ => None,
    }
}

/// Normalized attribute names: `verifier::x` for both `#[verifier::x]` and `#[verifier(x, y)]`.
fn attr_names(a: &verus_syn::Attribute) -> Vec<String> {
    let path = path_string(a.path());
    match &a.meta {
        verus_syn::Meta::List(l) if path == "verifier" => {
            let mut idents = Vec::new();
            idents_in(l.tokens.clone(), &mut idents);
            idents
                .into_iter()
                .take(1)
                .map(|i| format!("verifier::{i}"))
                .collect()
        }
        _ => vec![path],
    }
}

const fn is_pub(v: &verus_syn::Visibility) -> bool {
    matches!(v, verus_syn::Visibility::Public(_))
}

/// Position of a pattern's first identifier, cheaply (no re-tokenizing).
fn pat_pos(p: &verus_syn::Pat) -> Option<(u32, u32)> {
    match p {
        verus_syn::Pat::Ident(i) => Some(pos(i.ident.span())),
        verus_syn::Pat::Wild(w) => Some(pos(w.underscore_token.span)),
        verus_syn::Pat::Struct(s) => s.path.segments.first().map(|x| pos(x.ident.span())),
        verus_syn::Pat::TupleStruct(s) => s.path.segments.first().map(|x| pos(x.ident.span())),
        verus_syn::Pat::Path(s) => s.path.segments.first().map(|x| pos(x.ident.span())),
        verus_syn::Pat::Tuple(t) => Some(pos(t.paren_token.span.open())),
        verus_syn::Pat::Reference(r) => Some(pos(r.and_token.span)),
        verus_syn::Pat::Type(t) => pat_pos(&t.pat),
        verus_syn::Pat::Or(o) => o.cases.first().and_then(pat_pos),
        verus_syn::Pat::Paren(p) => pat_pos(&p.pat),
        verus_syn::Pat::Slice(s) => Some(pos(s.bracket_token.span.open())),
        verus_syn::Pat::Lit(l) => Some(pos(l.lit.span())),
        _ => None,
    }
}

/// Field-ignoring struct patterns inside a pattern.
struct RestFinder(Vec<RestPattern>);

impl<'ast> Visit<'ast> for RestFinder {
    fn visit_pat_struct(&mut self, i: &'ast verus_syn::PatStruct) {
        if let (Some(_), Some(first)) = (&i.rest, i.path.segments.first()) {
            let (line, col) = pos(first.ident.span());
            self.0.push(RestPattern {
                path: path_string(&i.path),
                tuple: false,
                binds: !i.fields.is_empty(),
                line,
                col,
            });
        }
        visit::visit_pat_struct(self, i);
    }

    fn visit_pat_tuple_struct(&mut self, i: &'ast verus_syn::PatTupleStruct) {
        if i.elems.iter().any(|e| matches!(e, verus_syn::Pat::Rest(_)))
            && let Some(first) = i.path.segments.first()
        {
            let (line, col) = pos(first.ident.span());
            self.0.push(RestPattern {
                path: path_string(&i.path),
                tuple: true,
                binds: i
                    .elems
                    .iter()
                    .any(|e| !matches!(e, verus_syn::Pat::Rest(_))),
                line,
                col,
            });
        }
        visit::visit_pat_tuple_struct(self, i);
    }
}

/// Macros whose arguments are a scrutinee, a pattern and an optional guard: the pattern matches a value, it
/// builds none.
const PATTERN_MACROS: [&str; 3] = ["matches", "assert_matches", "debug_assert_matches"];

/// The construction a path expression may be ([`ConstructionInfo`]): `None` unless `any_case` or its last or
/// second-to-last segment is capitalized or `Self`.
fn path_construction(
    p: &verus_syn::Path,
    in_verus: bool,
    ghost: bool,
    any_case: bool,
) -> Option<ConstructionInfo> {
    let segs: Vec<String> = p.segments.iter().map(|s| s.ident.to_string()).collect();
    let typeish = |s: &String| s == "Self" || s.starts_with(|c: char| c.is_ascii_uppercase());
    let n = segs.len();
    if !(any_case || segs.last().is_some_and(typeish) || (n >= 2 && typeish(&segs[n - 2]))) {
        return None;
    }
    let (line, col) = pos(p.segments.first()?.ident.span());
    Some(ConstructionInfo {
        path: segs.join("::"),
        braced: false,
        in_verus,
        ghost,
        line,
        col,
    })
}

/// The construction of a struct expression.
fn struct_construction(
    e: &verus_syn::ExprStruct,
    in_verus: bool,
    ghost: bool,
) -> Option<ConstructionInfo> {
    let (line, col) = pos(e.path.segments.first()?.ident.span());
    Some(ConstructionInfo {
        path: path_string(&e.path),
        braced: true,
        in_verus,
        ghost,
        line,
        col,
    })
}

/// The field names on a place (innermost first) and the identifier it starts at when that is a one-segment path:
/// field accesses, indexing, parentheses, groups and dereferences are followed.
fn place_fields(mut e: &verus_syn::Expr) -> (Vec<String>, Option<String>) {
    let mut out = Vec::new();
    loop {
        match e {
            verus_syn::Expr::Field(f) => {
                out.push(match &f.member {
                    verus_syn::Member::Named(i) => i.to_string(),
                    verus_syn::Member::Unnamed(i) => i.index.to_string(),
                });
                e = &f.base;
            }
            verus_syn::Expr::Index(i) => e = &i.expr,
            verus_syn::Expr::Paren(p) => e = &p.expr,
            verus_syn::Expr::Group(g) => e = &g.expr,
            verus_syn::Expr::Unary(u) if matches!(u.op, verus_syn::UnOp::Deref(_)) => e = &u.expr,
            verus_syn::Expr::Path(p) if p.qself.is_none() && p.path.segments.len() == 1 => {
                return (out, p.path.get_ident().map(ToString::to_string));
            }
            _ => return (out, None),
        }
    }
}

/// The field use of `place` ([`FieldUseInfo`]), `None` when it is not rooted in a field access.
fn field_use(
    place: &verus_syn::Expr,
    how: FieldUse,
    in_verus: bool,
    ghost: bool,
) -> Option<FieldUseInfo> {
    let (fields, base) = place_fields(place);
    if fields.is_empty() {
        return None;
    }
    let (line, col) = pos(place.span());
    Some(FieldUseInfo {
        fields,
        on_self: base.as_deref() == Some("self"),
        base,
        how,
        in_verus,
        ghost,
        line,
        col,
    })
}

/// The field uses of an assignment's left side: one place, or each place of a pattern (`(x.a, [y.b, ..]) = ..`).
fn assigned(left: &verus_syn::Expr, in_verus: bool, ghost: bool) -> Vec<FieldUseInfo> {
    let mut out = Vec::new();
    let mut todo = vec![left];
    while let Some(e) = todo.pop() {
        match strip_parens(e) {
            verus_syn::Expr::Tuple(t) => todo.extend(&t.elems),
            verus_syn::Expr::Array(a) => todo.extend(&a.elems),
            verus_syn::Expr::Call(c) => todo.extend(&c.args),
            verus_syn::Expr::Struct(s) => todo.extend(s.fields.iter().map(|f| &f.expr)),
            e => out.extend(field_use(e, FieldUse::Assign, in_verus, ghost)),
        }
    }
    out
}

/// Compound assignment operators (`+=` and the rest).
const fn is_compound_assign(op: &verus_syn::BinOp) -> bool {
    use verus_syn::BinOp as B;
    matches!(
        op,
        B::AddAssign(_)
            | B::SubAssign(_)
            | B::MulAssign(_)
            | B::DivAssign(_)
            | B::RemAssign(_)
            | B::BitXorAssign(_)
            | B::BitAndAssign(_)
            | B::BitOrAssign(_)
            | B::ShlAssign(_)
            | B::ShrAssign(_)
    )
}

/// Every identifier in a token stream, groups included, and what follows a `.`: an identifier, a number (a
/// positional field), or `$` (a field a macro argument names, as in `$s.$f`), with whether no argument list and no
/// turbofish follows it.
fn stream_idents(ts: TokenStream, out: &mut Vec<String>, dotted: &mut Vec<(String, bool)>) {
    // A `.` is a field access unless it is part of `..` (a range), whose second dot ends it.
    let (mut after_dot, mut prev_dot) = (false, false);
    let mut ts = ts.into_iter().peekable();
    while let Some(t) = ts.next() {
        let dot = matches!(&t, TokenTree::Punct(p) if p.as_char() == '.');
        let field = match ts.peek() {
            Some(TokenTree::Group(g)) => g.delimiter() != proc_macro2::Delimiter::Parenthesis,
            Some(TokenTree::Punct(p)) => {
                p.as_char() != ':' || p.spacing() != proc_macro2::Spacing::Joint
            }
            _ => true,
        };
        match t {
            TokenTree::Ident(i) => {
                if after_dot {
                    dotted.push((i.to_string(), field));
                }
                out.push(i.to_string());
            }
            TokenTree::Group(g) => stream_idents(g.stream(), out, dotted),
            TokenTree::Punct(p) if after_dot && p.as_char() == '$' => {
                dotted.push(("$".to_string(), true));
            }
            TokenTree::Literal(l) if after_dot => dotted.push((l.to_string(), true)),
            TokenTree::Punct(_) | TokenTree::Literal(_) => {}
        }
        after_dot = dot && !prev_dot;
        prev_dot = dot;
    }
}

/// The attribute paths the `cfg_attr`s in `attrs` apply, whatever their predicates, normalized as [`attr_names`]
/// (`verifier(x)` and `verifier::x` are both `verifier::x`).
fn cfg_attr_names(attrs: &[verus_syn::Attribute]) -> Vec<String> {
    let mut nested = Vec::new();
    for a in attrs.iter().filter(|a| a.path().is_ident("cfg_attr")) {
        if let verus_syn::Meta::List(l) = &a.meta {
            cfg_attr_metas(l.tokens.clone(), &mut nested);
        }
    }
    nested
        .into_iter()
        .map(|n| match n.arg_idents.first() {
            Some(i) if n.path == "verifier" => format!("verifier::{i}"),
            _ => n.path,
        })
        .collect()
}

/// The traits the `cfg_attr(.., derive(..))`s in `attrs` derive, whatever their predicates, each at its attribute.
fn cfg_derives(attrs: &[verus_syn::Attribute]) -> Vec<DeriveInfo> {
    let mut out = Vec::new();
    for a in attrs.iter().filter(|a| a.path().is_ident("cfg_attr")) {
        let verus_syn::Meta::List(l) = &a.meta else {
            continue;
        };
        let mut nested = Vec::new();
        cfg_attr_metas(l.tokens.clone(), &mut nested);
        let (line, col) = pos(a.pound_token.span);
        for n in nested.into_iter().filter(|n| n.path == "derive") {
            out.extend(
                n.arg_idents
                    .into_iter()
                    .map(|name| DeriveInfo { name, line, col }),
            );
        }
    }
    out
}

/// What a pattern is matched against ([`Scrutinee`]).
fn scrutinee(e: &verus_syn::Expr) -> Scrutinee {
    let one = |e: &verus_syn::Expr| match strip_parens(e) {
        verus_syn::Expr::Path(p) if p.qself.is_none() => {
            p.path.get_ident().map(ToString::to_string)
        }
        _ => None,
    };
    match strip_parens(e) {
        verus_syn::Expr::Reference(r) if r.mutability.is_some() => Scrutinee::MutRef,
        verus_syn::Expr::Unary(u) if matches!(u.op, verus_syn::UnOp::Deref(_)) => {
            one(&u.expr).map_or(Scrutinee::Other, Scrutinee::Deref)
        }
        x if gives_mut(x) => Scrutinee::MutRef,
        x => match one(x) {
            Some(s) if s == "self" => Scrutinee::SelfValue,
            Some(s) => Scrutinee::Path(s),
            None => {
                let (fields, base) = place_fields(x);
                if fields.is_empty() {
                    Scrutinee::Other
                } else {
                    Scrutinee::Field { fields, base }
                }
            }
        },
    }
}

/// Does `e` hold a `&mut` borrow, or a call of a method named `.._mut`, whose results may be written through?
fn gives_mut(e: &verus_syn::Expr) -> bool {
    struct Finder(bool);
    impl<'ast> Visit<'ast> for Finder {
        fn visit_expr_reference(&mut self, e: &'ast verus_syn::ExprReference) {
            self.0 |= e.mutability.is_some();
            visit::visit_expr_reference(self, e);
        }
        fn visit_expr_method_call(&mut self, e: &'ast verus_syn::ExprMethodCall) {
            self.0 |= e.method.to_string().ends_with("_mut");
            visit::visit_expr_method_call(self, e);
        }
        // A block and a closure have places of their own; what they give is not followed.
        fn visit_expr_block(&mut self, _: &'ast verus_syn::ExprBlock) {}
        fn visit_expr_closure(&mut self, _: &'ast verus_syn::ExprClosure) {}
    }
    let mut f = Finder(false);
    f.visit_expr(e);
    f.0
}

/// The names `pat` binds ([`LocalInfo`]), matched against `value` if that is known.
fn locals(pat: &verus_syn::Pat, value: Option<&verus_syn::Expr>, out: &mut Vec<LocalInfo>) {
    struct Names(Vec<proc_macro2::Ident>);
    impl<'ast> Visit<'ast> for Names {
        fn visit_pat_ident(&mut self, i: &'ast verus_syn::PatIdent) {
            self.0.push(i.ident.clone());
            visit::visit_pat_ident(self, i);
        }
    }
    let (whole, written) = match pat {
        verus_syn::Pat::Type(t) => (&*t.pat, Some(&*t.ty)),
        p => (p, None),
    };
    let by_mut = value.is_some_and(gives_mut)
        || matches!(written, Some(verus_syn::Type::Reference(r)) if r.mutability.is_some());
    let ty = match (whole, written, value.map(strip_parens)) {
        (verus_syn::Pat::Ident(_), Some(t), _) => Some(type_tree(t)),
        (verus_syn::Pat::Ident(_), None, Some(verus_syn::Expr::Struct(s))) => {
            let path = verus_syn::TypePath {
                qself: None,
                path: s.path.clone(),
            };
            Some(type_tree(&verus_syn::Type::Path(path)))
        }
        _ => None,
    };
    let mut names = Names(Vec::new());
    names.visit_pat(whole);
    out.extend(names.0.into_iter().map(|i| {
        let (line, col) = pos(i.span());
        LocalInfo {
            name: i.to_string(),
            ty: ty.clone(),
            by_mut,
            line,
            col,
        }
    }));
}

/// The struct paths a pattern destructures by name with a binding, and whether it binds by `ref mut`.
#[derive(Default)]
struct BindFinder {
    paths: Vec<String>,
    ref_mut: bool,
}

impl<'ast> Visit<'ast> for BindFinder {
    fn visit_pat_struct(&mut self, i: &'ast verus_syn::PatStruct) {
        if !i.fields.is_empty() {
            self.paths.push(path_string(&i.path));
        }
        visit::visit_pat_struct(self, i);
    }

    fn visit_pat_tuple_struct(&mut self, i: &'ast verus_syn::PatTupleStruct) {
        if i.elems
            .iter()
            .any(|e| !matches!(e, verus_syn::Pat::Wild(_) | verus_syn::Pat::Rest(_)))
        {
            self.paths.push(path_string(&i.path));
        }
        visit::visit_pat_tuple_struct(self, i);
    }

    fn visit_pat_ident(&mut self, i: &'ast verus_syn::PatIdent) {
        if i.by_ref.is_some() && i.mutability.is_some() {
            self.ref_mut = true;
        }
        visit::visit_pat_ident(self, i);
    }
}

/// The [`PatternBindInfo`] of `pat` matched against `value`, `None` when it neither binds by `ref mut` nor
/// destructures by name.
fn pattern_bind(
    pat: &verus_syn::Pat,
    value: &verus_syn::Expr,
    in_verus: bool,
) -> Option<PatternBindInfo> {
    pattern_bind_at(pat, scrutinee(value), pos(value.span()), in_verus)
}

/// [`pattern_bind`] against a value known by its `scrutinee`; `at` is the place when the pattern has none.
fn pattern_bind_at(
    pat: &verus_syn::Pat,
    scrutinee: Scrutinee,
    at: (u32, u32),
    in_verus: bool,
) -> Option<PatternBindInfo> {
    let mut b = BindFinder::default();
    b.visit_pat(pat);
    if b.paths.is_empty() && !b.ref_mut {
        return None;
    }
    let (line, col) = pat_pos(pat).unwrap_or(at);
    Some(PatternBindInfo {
        paths: b.paths,
        ref_mut: b.ref_mut,
        scrutinee,
        in_verus,
        line,
        col,
    })
}

/// The [`PatternBindInfo`] of a parameter's pattern `pat` of type `ty`, whose value is behind a `&mut` when `ty` is one.
fn typed_bind(
    pat: &verus_syn::Pat,
    ty: &verus_syn::Type,
    in_verus: bool,
) -> Option<PatternBindInfo> {
    let by = match ty {
        verus_syn::Type::Reference(r) if r.mutability.is_some() => Scrutinee::MutRef,
        _ => Scrutinee::Other,
    };
    pattern_bind_at(pat, by, pos(ty.span()), in_verus)
}

/// A macro's arguments as the expressions they may build values in: comma-separated expressions; an element
/// and a length separated by `;` (`vec![e; n]`); or, for a pattern-taking macro, the scrutinee and the guard
/// (and any trailing expressions). `None` when they parse as none of these.
fn macro_arg_exprs(m: &verus_syn::Macro, name: &str) -> Option<Vec<verus_syn::Expr>> {
    use verus_syn::parse::{ParseStream, Parser};
    use verus_syn::{Expr, Token};
    if PATTERN_MACROS.contains(&name) {
        let parser = |input: ParseStream| -> verus_syn::Result<Vec<Expr>> {
            let mut out = vec![input.parse::<Expr>()?];
            input.parse::<Token![,]>()?;
            verus_syn::Pat::parse_multi_with_leading_vert(input)?;
            if input.peek(Token![if]) {
                input.parse::<Token![if]>()?;
                out.push(input.parse()?);
            }
            while input.peek(Token![,]) {
                input.parse::<Token![,]>()?;
                if input.is_empty() {
                    break;
                }
                out.push(input.parse()?);
            }
            Ok(out)
        };
        return parser.parse2(m.tokens.clone()).ok();
    }
    let comma = verus_syn::punctuated::Punctuated::<Expr, Token![,]>::parse_terminated;
    if let Ok(args) = comma.parse2(m.tokens.clone()) {
        return Some(args.into_iter().collect());
    }
    let repeat = |input: ParseStream| -> verus_syn::Result<Vec<Expr>> {
        let elem = input.parse::<Expr>()?;
        input.parse::<Token![;]>()?;
        let len = input.parse::<Expr>()?;
        Ok(vec![elem, len])
    };
    repeat.parse2(m.tokens.clone()).ok()
}

/// What a macro call's arguments hold ([`macro_arg_exprs`]): their constructions (every path, any case) and
/// field uses, nested macro calls included; or, when they do not parse, the call itself as unparsed. A
/// `verus!` body is not an argument list; the caller parses it.
fn macro_facts(m: &verus_syn::Macro, in_verus: bool, ghost: bool, out: &mut MacroFacts) {
    let name = m
        .path
        .segments
        .last()
        .map(|s| s.ident.to_string())
        .unwrap_or_default();
    let Some(args) = macro_arg_exprs(m, &name) else {
        let (mut idents, mut dotted) = (Vec::new(), Vec::new());
        stream_idents(m.tokens.clone(), &mut idents, &mut dotted);
        idents.sort_unstable();
        idents.dedup();
        let names = |all: bool| {
            let kept = dotted.iter().filter(|(_, field)| all || *field);
            let set: std::collections::BTreeSet<&String> = kept.map(|(n, _)| n).collect();
            set.into_iter().cloned().collect::<Vec<_>>()
        };
        let (line, col) = m
            .path
            .segments
            .first()
            .map_or((0, 0), |s| pos(s.ident.span()));
        out.unparsed.push(UnparsedMacroInfo {
            name,
            idents,
            dotted: names(true),
            fields: names(false),
            in_verus,
            line,
            col,
        });
        return;
    };
    if matches!(name.as_str(), "write" | "writeln")
        && let Some(dst) = args.first()
    {
        out.fields.extend(field_use(
            dst,
            FieldUse::Method("write_fmt".to_string()),
            in_verus,
            ghost,
        ));
    }
    let mut f = MacroArgFinder {
        in_verus,
        ghost,
        in_pat: false,
        out,
    };
    for a in &args {
        f.visit_expr(a);
    }
}

/// The facts of a macro call's arguments.
#[derive(Default)]
struct MacroFacts {
    ctors: Vec<ConstructionInfo>,
    fields: Vec<FieldUseInfo>,
    unparsed: Vec<UnparsedMacroInfo>,
    locals: Vec<LocalInfo>,
}

/// Visits a macro call's argument expressions ([`macro_facts`]).
struct MacroArgFinder<'a> {
    in_verus: bool,
    ghost: bool,
    /// Inside a pattern: a path there matches a value, it builds none.
    in_pat: bool,
    out: &'a mut MacroFacts,
}

impl<'ast> Visit<'ast> for MacroArgFinder<'_> {
    fn visit_expr_struct(&mut self, e: &'ast verus_syn::ExprStruct) {
        self.out
            .ctors
            .extend(struct_construction(e, self.in_verus, self.ghost));
        visit::visit_expr_struct(self, e);
    }

    fn visit_expr_path(&mut self, e: &'ast verus_syn::ExprPath) {
        if e.qself.is_none() && !self.in_pat {
            self.out
                .ctors
                .extend(path_construction(&e.path, self.in_verus, self.ghost, true));
        }
        visit::visit_expr_path(self, e);
    }

    fn visit_pat(&mut self, p: &'ast verus_syn::Pat) {
        let was = std::mem::replace(&mut self.in_pat, true);
        visit::visit_pat(self, p);
        self.in_pat = was;
    }

    fn visit_expr_assign(&mut self, e: &'ast verus_syn::ExprAssign) {
        self.out
            .fields
            .extend(assigned(&e.left, self.in_verus, self.ghost));
        visit::visit_expr_assign(self, e);
    }

    fn visit_expr_binary(&mut self, e: &'ast verus_syn::ExprBinary) {
        if is_compound_assign(&e.op) {
            self.out.fields.extend(field_use(
                &e.left,
                FieldUse::Assign,
                self.in_verus,
                self.ghost,
            ));
        }
        visit::visit_expr_binary(self, e);
    }

    fn visit_expr_reference(&mut self, e: &'ast verus_syn::ExprReference) {
        if e.mutability.is_some() {
            self.out.fields.extend(field_use(
                &e.expr,
                FieldUse::MutRef,
                self.in_verus,
                self.ghost,
            ));
        }
        visit::visit_expr_reference(self, e);
    }

    fn visit_expr_method_call(&mut self, e: &'ast verus_syn::ExprMethodCall) {
        let how = FieldUse::Method(e.method.to_string());
        self.out
            .fields
            .extend(field_use(&e.receiver, how, self.in_verus, self.ghost));
        visit::visit_expr_method_call(self, e);
    }

    fn visit_local(&mut self, l: &'ast verus_syn::Local) {
        let init = l.init.as_ref().map(|i| &*i.expr);
        locals(&l.pat, init, &mut self.out.locals);
        visit::visit_local(self, l);
    }

    fn visit_expr_let(&mut self, e: &'ast verus_syn::ExprLet) {
        locals(&e.pat, Some(&e.expr), &mut self.out.locals);
        visit::visit_expr_let(self, e);
    }

    fn visit_expr_for_loop(&mut self, e: &'ast verus_syn::ExprForLoop) {
        locals(&e.pat, Some(&e.expr), &mut self.out.locals);
        visit::visit_expr_for_loop(self, e);
    }

    fn visit_expr_match(&mut self, e: &'ast verus_syn::ExprMatch) {
        for a in &e.arms {
            locals(&a.pat, Some(&e.expr), &mut self.out.locals);
        }
        visit::visit_expr_match(self, e);
    }

    fn visit_expr_closure(&mut self, c: &'ast verus_syn::ExprClosure) {
        for i in &c.inputs {
            locals(&i.pat, None, &mut self.out.locals);
        }
        visit::visit_expr_closure(self, c);
    }

    fn visit_macro(&mut self, m: &'ast verus_syn::Macro) {
        macro_facts(m, self.in_verus, self.ghost, self.out);
    }
}

fn use_paths(tree: &verus_syn::UseTree, prefix: &str, public: bool, out: &mut Vec<UsePath>) {
    let join = |seg: &str| {
        if prefix.is_empty() {
            seg.to_string()
        } else {
            format!("{prefix}::{seg}")
        }
    };
    match tree {
        verus_syn::UseTree::Path(p) => {
            use_paths(&p.tree, &join(&p.ident.to_string()), public, out);
        }
        verus_syn::UseTree::Name(n) => {
            let (line, col) = pos(n.ident.span());
            out.push(UsePath {
                path: join(&n.ident.to_string()),
                public,
                line,
                col,
            });
        }
        verus_syn::UseTree::Rename(r) => {
            let (line, col) = pos(r.ident.span());
            out.push(UsePath {
                path: join(&r.ident.to_string()),
                public,
                line,
                col,
            });
        }
        verus_syn::UseTree::Glob(g) => {
            let (line, col) = pos(g.star_token.span);
            out.push(UsePath {
                path: join("*"),
                public,
                line,
                col,
            });
        }
        verus_syn::UseTree::Group(g) => g
            .items
            .iter()
            .for_each(|t| use_paths(t, prefix, public, out)),
    }
}

/// The features of a `#[cfg(feature = "x")]`, or of a `#[cfg(any(..))]` whose every alternative is
/// `test` or `feature = ".."` and names at least one feature; `None` for any other cfg (or none).
fn cfg_test_features(attrs: &[verus_syn::Attribute]) -> Option<Vec<String>> {
    fn feature(ts: &[TokenTree]) -> Option<String> {
        match ts {
            [
                TokenTree::Ident(i),
                TokenTree::Punct(p),
                TokenTree::Literal(l),
            ] if i == "feature" && p.as_char() == '=' => {
                let s = l.to_string();
                s.strip_prefix('"')
                    .and_then(|s| s.strip_suffix('"'))
                    .map(String::from)
            }
            _ => None,
        }
    }
    attrs.iter().find_map(|a| {
        if !a.path().is_ident("cfg") {
            return None;
        }
        let verus_syn::Meta::List(l) = &a.meta else {
            return None;
        };
        let ts: Vec<TokenTree> = l.tokens.clone().into_iter().collect();
        if let Some(f) = feature(&ts) {
            return Some(vec![f]);
        }
        let [TokenTree::Ident(any), TokenTree::Group(g)] = ts.as_slice() else {
            return None;
        };
        if any != "any" {
            return None;
        }
        let inner: Vec<TokenTree> = g.stream().into_iter().collect();
        let mut out = Vec::new();
        for alt in inner.split(|t| matches!(t, TokenTree::Punct(p) if p.as_char() == ',')) {
            match alt {
                [] => {}
                [TokenTree::Ident(i)] if i == "test" => {}
                _ => out.push(feature(alt)?),
            }
        }
        (!out.is_empty()).then_some(out)
    })
}

/// The plain cfgs one of which has to be set for what `attrs` stand on to compile (none known: `None`).
fn cfg_names(attrs: &[verus_syn::Attribute]) -> Option<Vec<String>> {
    fn needs(ts: &[TokenTree]) -> Option<Vec<String>> {
        match ts {
            [TokenTree::Ident(i)] => Some(vec![i.to_string()]),
            [TokenTree::Ident(op), TokenTree::Group(g)] => {
                let inner: Vec<TokenTree> = g.stream().into_iter().collect();
                let mut parts = inner
                    .split(|t| matches!(t, TokenTree::Punct(p) if p.as_char() == ','))
                    .filter(|p| !p.is_empty());
                if op == "all" {
                    parts.find_map(needs)
                } else if op == "any" {
                    let all: Option<Vec<Vec<String>>> = parts.map(needs).collect();
                    all.map(|v| v.concat()).filter(|v| !v.is_empty())
                } else {
                    None
                }
            }
            _ => None,
        }
    }
    attrs.iter().find_map(|a| match &a.meta {
        verus_syn::Meta::List(l) if a.path().is_ident("cfg") => {
            needs(&l.tokens.clone().into_iter().collect::<Vec<_>>())
        }
        _ => None,
    })
}

/// The attributes of an expression that stands as a statement (the parser puts them on its leftmost part).
fn statement_attrs(e: &verus_syn::Expr) -> &[verus_syn::Attribute] {
    use verus_syn::Expr;
    match e {
        Expr::Assign(x) => statement_attrs(&x.left),
        Expr::Binary(x) => statement_attrs(&x.left),
        Expr::Cast(x) => statement_attrs(&x.expr),
        Expr::Block(x) => &x.attrs,
        Expr::Call(x) => &x.attrs,
        Expr::Field(x) => &x.attrs,
        Expr::ForLoop(x) => &x.attrs,
        Expr::If(x) => &x.attrs,
        Expr::Index(x) => &x.attrs,
        Expr::Loop(x) => &x.attrs,
        Expr::Macro(x) => &x.attrs,
        Expr::Match(x) => &x.attrs,
        Expr::MethodCall(x) => &x.attrs,
        Expr::Path(x) => &x.attrs,
        Expr::Return(x) => &x.attrs,
        Expr::Struct(x) => &x.attrs,
        Expr::Try(x) => &x.attrs,
        Expr::Unary(x) => &x.attrs,
        Expr::Unsafe(x) => &x.attrs,
        Expr::While(x) => &x.attrs,
        _ => &[],
    }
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

/// A `#[cfg(..)]` naming `verus_keep_ghost` and no `not`: the item exists only when Verus
/// compiles the crate.
fn is_cfg_ghost(attrs: &[verus_syn::Attribute]) -> bool {
    attrs.iter().any(|a| {
        a.path().is_ident("cfg")
            && matches!(&a.meta, verus_syn::Meta::List(l) if {
                let mut idents = Vec::new();
                idents_in(l.tokens.clone(), &mut idents);
                idents.iter().any(|i| i == "verus_keep_ghost") && !idents.iter().any(|i| i == "not")
            })
    })
}

/// The ghost items of a trait an impl must supply ([`TraitInfo::ghost_required`]).
fn ghost_required(items: &[verus_syn::TraitItem]) -> Vec<String> {
    items
        .iter()
        .filter_map(|it| match it {
            verus_syn::TraitItem::Fn(f) if f.default.is_none() => {
                let ghost_mode = matches!(
                    f.sig.mode,
                    verus_syn::FnMode::Spec(_)
                        | verus_syn::FnMode::SpecChecked(_)
                        | verus_syn::FnMode::Proof(_)
                        | verus_syn::FnMode::ProofAxiom(_)
                );
                (ghost_mode || is_cfg_ghost(&f.attrs)).then(|| f.sig.ident.to_string())
            }
            verus_syn::TraitItem::Type(t) if t.default.is_none() && is_cfg_ghost(&t.attrs) => {
                Some(t.ident.to_string())
            }
            verus_syn::TraitItem::Const(c) if c.default.is_none() && is_cfg_ghost(&c.attrs) => {
                Some(c.ident.to_string())
            }
            _ => None,
        })
        .collect()
}

/// The exec methods of a trait that state a contract ([`TraitInfo::contract_fns`]).
fn contract_fns(items: &[verus_syn::TraitItem]) -> Vec<String> {
    items
        .iter()
        .filter_map(|it| match it {
            verus_syn::TraitItem::Fn(f)
                if matches!(
                    f.sig.mode,
                    verus_syn::FnMode::Exec(_) | verus_syn::FnMode::Default
                ) && !is_cfg_ghost(&f.attrs) =>
            {
                let s = &f.sig.spec;
                (s.requires.is_some()
                    || s.ensures.is_some()
                    || s.returns.is_some()
                    || s.unwind.is_some())
                .then(|| f.sig.ident.to_string())
            }
            _ => None,
        })
        .collect()
}

/// Traits named in `#[derive(..)]` attributes.
fn derives(attrs: &[verus_syn::Attribute]) -> Vec<DeriveInfo> {
    let mut out = Vec::new();
    for a in attrs.iter().filter(|a| a.path().is_ident("derive")) {
        let Ok(paths) = a.parse_args_with(
            verus_syn::punctuated::Punctuated::<verus_syn::Path, verus_syn::Token![,]>::parse_terminated,
        ) else {
            continue;
        };
        for p in paths {
            if let Some(last) = p.segments.last() {
                let (line, col) = pos(last.ident.span());
                out.push(DeriveInfo {
                    name: last.ident.to_string(),
                    line,
                    col,
                });
            }
        }
    }
    out
}

/// Each identifier in a compact token string (`LoggedStore<PagedKv>` -> `LoggedStore`, `PagedKv`).
fn idents_of(s: &str) -> Vec<String> {
    s.split(|ch: char| !(ch.is_alphanumeric() || ch == '_'))
        .filter(|w| {
            w.chars()
                .next()
                .is_some_and(|ch| ch.is_alphabetic() || ch == '_')
        })
        .map(str::to_string)
        .collect()
}

/// Type parameters of `g` with the last segment of each trait bound, inline or in its `where`
/// clause.
fn generic_bounds(g: &verus_syn::Generics) -> Vec<(String, Vec<String>)> {
    let bound_names = |bs: &verus_syn::punctuated::Punctuated<
        verus_syn::TypeParamBound,
        verus_syn::Token![+],
    >| {
        bs.iter()
            .filter_map(|b| match b {
                verus_syn::TypeParamBound::Trait(t) => {
                    t.path.segments.last().map(|x| x.ident.to_string())
                }
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    let mut out: Vec<(String, Vec<String>)> = g
        .params
        .iter()
        .filter_map(|p| match p {
            verus_syn::GenericParam::Type(t) => Some((t.ident.to_string(), bound_names(&t.bounds))),
            _ => None,
        })
        .collect();
    for pred in g.where_clause.iter().flat_map(|w| w.predicates.iter()) {
        if let verus_syn::WherePredicate::Type(pt) = pred
            && let verus_syn::Type::Path(tp) = &pt.bounded_ty
            && tp.qself.is_none()
            && tp.path.segments.len() == 1
        {
            let name = tp.path.segments[0].ident.to_string();
            let extra = bound_names(&pt.bounds);
            if let Some(e) = out.iter_mut().find(|(n, _)| *n == name) {
                e.1.extend(extra);
            } else {
                out.push((name, extra));
            }
        }
    }
    out
}

/// `e` without enclosing parentheses, invisible groups or a block holding only it.
fn strip_parens(e: &verus_syn::Expr) -> &verus_syn::Expr {
    match e {
        verus_syn::Expr::Paren(p) => strip_parens(&p.expr),
        verus_syn::Expr::Group(g) => strip_parens(&g.expr),
        verus_syn::Expr::Block(b) if b.label.is_none() && b.block.stmts.len() == 1 => {
            match &b.block.stmts[0] {
                verus_syn::Stmt::Expr(x, None) => strip_parens(x),
                _ => e,
            }
        }
        _ => e,
    }
}

/// The conjuncts of `e`, split at `&&` and `&&&` through parentheses.
fn conjuncts<'a>(e: &'a verus_syn::Expr, out: &mut Vec<&'a verus_syn::Expr>) {
    match strip_parens(e) {
        verus_syn::Expr::Binary(b) if matches!(b.op, verus_syn::BinOp::And(_)) => {
            conjuncts(&b.left, out);
            conjuncts(&b.right, out);
        }
        verus_syn::Expr::BigAnd(b) => {
            for x in &b.exprs {
                conjuncts(&x.expr, out);
            }
        }
        x => out.push(x),
    }
}

/// The calls among the conjuncts of the antecedent of `body`'s top-level `==>`.
fn guard_calls(body: &verus_syn::Expr) -> Vec<GuardCall> {
    let verus_syn::Expr::Binary(b) = strip_parens(body) else {
        return Vec::new();
    };
    if !matches!(b.op, verus_syn::BinOp::Imply(_)) {
        return Vec::new();
    }
    let mut cs = Vec::new();
    conjuncts(&b.left, &mut cs);
    cs.into_iter()
        .filter_map(|c| match c {
            verus_syn::Expr::Call(call) => match strip_parens(&call.func) {
                verus_syn::Expr::Path(p) => p.path.segments.last().map(|seg| GuardCall {
                    name: seg.ident.to_string(),
                    args: call
                        .args
                        .iter()
                        .filter_map(|a| match strip_parens(a) {
                            verus_syn::Expr::Path(ap)
                                if ap.qself.is_none() && ap.path.segments.len() == 1 =>
                            {
                                Some(ap.path.segments[0].ident.to_string())
                            }
                            _ => None,
                        })
                        .collect(),
                }),
                _ => None,
            },
            _ => None,
        })
        .collect()
}

/// The type parameters' names, skipping lifetimes and const parameters.
fn fn_type_params(g: &verus_syn::Generics) -> Vec<String> {
    g.params
        .iter()
        .filter_map(|p| match p {
            verus_syn::GenericParam::Type(t) => Some(t.ident.to_string()),
            _ => None,
        })
        .collect()
}

/// A return type's tree and whether the value is declared `tracked`.
fn output_facts(out: &verus_syn::ReturnType) -> (Option<TypeTree>, bool) {
    match out {
        verus_syn::ReturnType::Default => (None, false),
        verus_syn::ReturnType::Type(_, tracked, name, ty) => {
            let named_tracked = name
                .as_ref()
                .is_some_and(|n| compact(quote_tokens(&n.1)).starts_with("tracked"));
            (Some(type_tree(ty)), tracked.is_some() || named_tracked)
        }
    }
}

/// The generic parameters' names when all are type parameters ([`TypeDef::type_params`]).
fn type_params(g: &verus_syn::Generics) -> Option<Vec<String>> {
    g.params
        .iter()
        .map(|p| match p {
            verus_syn::GenericParam::Type(t) => Some(t.ident.to_string()),
            _ => None,
        })
        .collect()
}

/// Is `f` a ghost field: declared `ghost` or `tracked`, or of type `Ghost<..>` or `Tracked<..>`?
fn ghost_field(f: &verus_syn::Field) -> bool {
    let typed = match &f.ty {
        verus_syn::Type::Path(p) => p
            .path
            .segments
            .last()
            .is_some_and(|s| s.ident == "Ghost" || s.ident == "Tracked"),
        _ => false,
    };
    typed
        || matches!(
            f.mode,
            verus_syn::DataMode::Ghost(_) | verus_syn::DataMode::Tracked(_)
        )
}

/// Every field of a struct ([`TypeDef::fields`]).
fn struct_fields(fields: &verus_syn::Fields) -> Vec<StructField> {
    fields
        .iter()
        .map(|f| {
            let (line, col) = f
                .ident
                .as_ref()
                .map_or_else(|| pos(f.ty.span()), |i| pos(i.span()));
            StructField {
                name: f.ident.as_ref().map(ToString::to_string),
                ty: compact(quote_tokens(&f.ty)),
                tree: type_tree(&f.ty),
                public: is_pub(&f.vis),
                restricted: matches!(f.vis, verus_syn::Visibility::Restricted(_)),
                ghost: ghost_field(f),
                tracked: matches!(f.mode, verus_syn::DataMode::Tracked(_)),
                line,
                col,
            }
        })
        .collect()
}

/// The attributes a `cfg_attr`'s arguments apply, nested `cfg_attr`s flattened.
fn cfg_attr_metas(tokens: TokenStream, out: &mut Vec<NestedAttr>) {
    use verus_syn::parse::Parser;
    let parser =
        verus_syn::punctuated::Punctuated::<verus_syn::Meta, verus_syn::Token![,]>::parse_terminated;
    let Ok(metas) = parser.parse2(tokens) else {
        return;
    };
    for m in metas.into_iter().skip(1) {
        let path = path_string(m.path());
        let mut arg_idents = Vec::new();
        match &m {
            verus_syn::Meta::List(l) if path == "cfg_attr" => {
                cfg_attr_metas(l.tokens.clone(), out);
                continue;
            }
            verus_syn::Meta::List(l) => idents_in(l.tokens.clone(), &mut arg_idents),
            verus_syn::Meta::NameValue(nv) => idents_in(quote_tokens(&nv.value), &mut arg_idents),
            verus_syn::Meta::Path(_) => {}
        }
        out.push(NestedAttr { path, arg_idents });
    }
}

/// Record the paths a `use` tree imports, with renames, as surface items.
fn surface_use(tree: &verus_syn::UseTree, prefix: &str, public: bool, out: &mut Vec<SurfaceItem>) {
    let join = |seg: &str| {
        if prefix.is_empty() {
            seg.to_string()
        } else {
            format!("{prefix}::{seg}")
        }
    };
    let mut push = |name: String, rename: Option<String>, span: Span| {
        let (line, col) = pos(span);
        out.push(SurfaceItem {
            keyword: "use",
            name,
            rename,
            public,
            line,
            col,
        });
    };
    match tree {
        verus_syn::UseTree::Path(p) => {
            surface_use(&p.tree, &join(&p.ident.to_string()), public, out);
        }
        verus_syn::UseTree::Name(n) => push(join(&n.ident.to_string()), None, n.ident.span()),
        verus_syn::UseTree::Rename(r) => push(
            join(&r.ident.to_string()),
            Some(r.rename.to_string()),
            r.ident.span(),
        ),
        verus_syn::UseTree::Glob(g) => push(join("*"), None, g.star_token.span),
        verus_syn::UseTree::Group(g) => g
            .items
            .iter()
            .for_each(|t| surface_use(t, prefix, public, out)),
    }
}

/// The top-level items of a file or of a top-level `verus! { }` body ([`ParsedFile::surface`]).
fn surface_items(items: &[verus_syn::Item], out: &mut Vec<SurfaceItem>) {
    for it in items {
        let (keyword, vis, ident) = match it {
            verus_syn::Item::Use(u) => {
                surface_use(&u.tree, "", is_pub(&u.vis), out);
                continue;
            }
            verus_syn::Item::Mod(i) => ("mod", &i.vis, &i.ident),
            verus_syn::Item::Fn(i) => ("fn", &i.vis, &i.sig.ident),
            verus_syn::Item::Struct(i) => ("struct", &i.vis, &i.ident),
            verus_syn::Item::Enum(i) => ("enum", &i.vis, &i.ident),
            verus_syn::Item::Union(i) => ("union", &i.vis, &i.ident),
            verus_syn::Item::Type(i) => ("type", &i.vis, &i.ident),
            verus_syn::Item::Trait(i) => ("trait", &i.vis, &i.ident),
            verus_syn::Item::Const(i) => ("const", &i.vis, &i.ident),
            verus_syn::Item::Static(i) => ("static", &i.vis, &i.ident),
            _ => continue,
        };
        let (line, col) = pos(ident.span());
        out.push(SurfaceItem {
            keyword,
            name: ident.to_string(),
            rename: None,
            public: is_pub(vis),
            line,
            col,
        });
    }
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

/// The `path = ".."` values inside the `cfg_attr`s of `attrs`, and whether some `path` attribute has a value
/// that is not one string.
fn cfg_paths(attrs: &[verus_syn::Attribute]) -> (Vec<String>, bool) {
    let mut out = Vec::new();
    let mut unclear = attrs.iter().any(|a| a.path().is_ident("path")) && path_attr(attrs).is_none();
    for a in attrs.iter().filter(|a| a.path().is_ident("cfg_attr")) {
        let mut toks = Vec::new();
        flatten(quote_tokens(&a.meta), &mut toks);
        for i in (0..toks.len()).filter(|&i| toks[i].is_ident("path")) {
            let value = toks.get(i + 1).filter(|t| t.text == "=").and_then(|_| {
                let end = toks
                    .get(i + 3)
                    .is_some_and(|t| matches!(t.text.as_str(), "," | ")"));
                verus_syn::parse_str::<verus_syn::LitStr>(&toks.get(i + 2).filter(|_| end)?.text)
                    .ok()
            });
            match value {
                Some(v) => out.push(v.value()),
                None => unclear = true,
            }
        }
    }
    (out, unclear)
}

#[derive(Default)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "independent flags of the visitor's position: in `verus!`, in a trait, the trait is `pub`, next closure is a quantifier"
)]
struct Collector {
    in_verus: bool,
    /// Inside a pattern: a path there matches a value, it builds none.
    in_pat: bool,
    out: ParsedFile,
    error: Option<String>,
    /// Enclosing `impl` (self type, trait).
    impl_ctx: Option<(Option<String>, Option<String>)>,
    in_trait: bool,
    /// The name of the enclosing `trait` (with `in_trait`).
    trait_decl_name: Option<String>,
    /// The enclosing trait is declared `pub`: its items are as visible as it is.
    trait_pub: bool,
    /// Enclosing function.
    func: Option<FnCtx>,
    /// The next closure is a quantifier body.
    quantifier: bool,
    /// Type parameters in scope with their trait bounds, innermost scope last (`impl`, `trait`, function).
    generics: Vec<Vec<(String, Vec<String>)>>,
    /// Closures by the position of their opening `|`: the call they are a direct argument of
    /// (`Ok`) or the local they are bound to (`Err`), recorded before the closure is visited.
    closure_ctx: Vec<((u32, u32), Result<String, String>)>,
    /// In the arguments of a macro other than `verus!`.
    in_macro: bool,
    /// The inline modules around this place, outermost first, each with its `#[path]`.
    inline: Vec<(String, Option<String>)>,
    /// Some module of `inline` has a `path` attribute that depends on a `cfg` or is no string.
    inline_unclear: bool,
    /// Inside a clause, an `assert`, a `proof { }` or a ghost `let` ([`Collector::is_ghost`]).
    ghost: bool,
}

impl Collector {
    /// Record one interface type position.
    #[allow(clippy::too_many_arguments, reason = "one plain record")]
    fn type_site(
        &mut self,
        kind: SiteKind,
        owner: String,
        name: Option<String>,
        index: Option<usize>,
        public: bool,
        (line, col): (u32, u32),
        ty: &verus_syn::Type,
    ) {
        let method = matches!(kind, SiteKind::Param | SiteKind::Return);
        let of_trait = if !method {
            None
        } else if self.in_trait {
            self.trait_decl_name.clone()
        } else {
            self.impl_ctx.as_ref().and_then(|c| c.1.clone())
        };
        self.out.type_sites.push(TypeSite {
            kind,
            owner,
            name,
            index,
            public,
            line,
            col,
            nodes: type_nodes(ty),
            of_trait,
            in_trait_decl: method && self.in_trait,
        });
    }

    /// Record the fields of a struct (`owner` `S`) or enum variant (`owner` `E::V`).
    fn field_sites(
        &mut self,
        owner: &str,
        fields: &verus_syn::Fields,
        public: bool,
        vis_counts: bool,
    ) {
        for (ix, f) in fields.iter().enumerate() {
            let (name, index, at) = f.ident.as_ref().map_or_else(
                || (None, Some(ix), pos(f.ty.span())),
                |id| (Some(id.to_string()), None, pos(id.span())),
            );
            let public = public && (!vis_counts || is_pub(&f.vis));
            self.type_site(
                SiteKind::Field,
                owner.to_string(),
                name,
                index,
                public,
                at,
                &f.ty,
            );
        }
    }

    /// Record a function's parameter and return type positions.
    fn fn_sites(
        &mut self,
        sig: &verus_syn::Signature,
        params: &[Param],
        public: bool,
        (line, col): (u32, u32),
    ) {
        let fname = sig.ident.to_string();
        for (a, p) in sig
            .inputs
            .iter()
            .filter_map(|a| match &a.kind {
                verus_syn::FnArgKind::Typed(t) => Some(t),
                verus_syn::FnArgKind::Receiver(_) => None,
            })
            .zip(params)
        {
            self.type_site(
                SiteKind::Param,
                fname.clone(),
                p.name.clone(),
                None,
                public,
                (p.line, p.col),
                &a.ty,
            );
        }
        if let verus_syn::ReturnType::Type(_, _, _, ty) = &sig.output {
            self.type_site(SiteKind::Return, fname, None, None, public, (line, col), ty);
        }
    }

    /// `end`: the span of the item's last token (the body's closing brace, or a `;`).
    fn record_fn(
        &mut self,
        end: Span,
        sig: &verus_syn::Signature,
        block: Option<&verus_syn::Block>,
        attrs: &[verus_syn::Attribute],
        public: bool,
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
        let params: Vec<Param> = sig
            .inputs
            .iter()
            .filter_map(|a| match &a.kind {
                verus_syn::FnArgKind::Typed(t) => {
                    let (line, col) = pat_pos(&t.pat).unwrap_or_else(|| pos(sig.ident.span()));
                    Some(Param {
                        name: match &*t.pat {
                            verus_syn::Pat::Ident(i) if i.subpat.is_none() => {
                                Some(i.ident.to_string())
                            }
                            _ => None,
                        },
                        tree: type_tree(&t.ty),
                        ty: compact(quote_tokens(&*t.ty)),
                        line,
                        col,
                    })
                }
                verus_syn::FnArgKind::Receiver(_) => None,
            })
            .collect();
        let ensures = clause_tokens(sig.spec.ensures.as_ref().map(|e| &e.exprs));
        let requires = clause_tokens(sig.spec.requires.as_ref().map(|r| &r.exprs));
        let (impl_self, impl_trait) = self.impl_ctx.clone().unwrap_or((None, None));
        let in_trait_impl = impl_trait.is_some();
        let declared_pub = public && !self.in_trait;
        let public = public || self.in_trait || in_trait_impl;
        self.fn_sites(sig, &params, public, (line, col));
        let (output_tree, output_tracked) = output_facts(&sig.output);
        self.out.fns.push(FnInfo {
            type_params: fn_type_params(&sig.generics),
            output_tree,
            output_tracked,
            public,
            declared_pub,
            open: matches!(sig.publish, verus_syn::Publish::Open(_)),
            open_crate: matches!(sig.publish, verus_syn::Publish::OpenRestricted(_)),
            broadcast: sig.broadcast.is_some(),
            impl_self,
            impl_trait,
            in_trait: self.in_trait,
            attrs: attrs.iter().flat_map(attr_names).collect(),
            cfg_attrs: cfg_attr_names(attrs),
            params,
            ensures,
            requires,
            axiom: matches!(sig.mode, verus_syn::FnMode::ProofAxiom(_)),
            params_end: pos(sig.paren_token.span.close()),
            body_span: block.map(|b| {
                (
                    pos(b.brace_token.span.open()),
                    pos(b.brace_token.span.close()),
                )
            }),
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

    /// Enter a function body: returns the outer context to restore.
    fn enter_fn(&mut self, sig: &verus_syn::Signature) -> Option<FnCtx> {
        let mode = match &sig.mode {
            verus_syn::FnMode::Spec(_) | verus_syn::FnMode::SpecChecked(_) => FnMode::Spec,
            verus_syn::FnMode::Proof(_) | verus_syn::FnMode::ProofAxiom(_) => FnMode::Proof,
            verus_syn::FnMode::Exec(_) | verus_syn::FnMode::Default => FnMode::Exec,
        };
        let ctx = FnCtx {
            name: sig.ident.to_string(),
            mode,
            impl_self: self.impl_ctx.as_ref().and_then(|c| c.0.clone()),
        };
        self.func.replace(ctx)
    }

    /// The trait bounds of type parameter `name`, from the innermost scope that declares it.
    fn param_bounds(&self, name: &str) -> Option<Vec<String>> {
        self.generics.iter().rev().find_map(|scope| {
            scope
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, b)| b.clone())
        })
    }

    /// Note each closure among `args` as a direct argument of the call `callee`.
    fn closure_args<'a>(&mut self, callee: &str, args: impl Iterator<Item = &'a verus_syn::Expr>) {
        for a in args {
            if let verus_syn::Expr::Closure(c) = strip_parens(a) {
                self.closure_ctx
                    .push((pos(c.or1_token.span), Ok(callee.to_string())));
            }
        }
    }

    /// Record a quantifier whose operand is closure `c`.
    fn record_quantifier(&mut self, c: &verus_syn::ExprClosure) {
        let binders = c
            .inputs
            .iter()
            .map(|a| {
                let (pat, ty) = match &a.pat {
                    verus_syn::Pat::Type(t) => (&*t.pat, Some(&*t.ty)),
                    p => (p, None),
                };
                let (line, col) = pos(verus_syn::spanned::Spanned::span(pat));
                let ty_text = ty.map(|t| compact(quote_tokens(t)));
                let ty_idents = ty_text.as_deref().map(idents_of).unwrap_or_default();
                let param_bounds = match ty {
                    Some(verus_syn::Type::Path(tp))
                        if tp.qself.is_none() && tp.path.segments.len() == 1 =>
                    {
                        self.param_bounds(&tp.path.segments[0].ident.to_string())
                    }
                    _ => None,
                };
                QuantBinder {
                    name: compact(quote_tokens(pat)),
                    ty: ty_text,
                    ty_idents,
                    param_bounds,
                    line,
                    col,
                }
            })
            .collect();
        let (line, col) = pos(c.or1_token.span);
        self.out.quantifiers.push(QuantInfo {
            binders,
            guard: guard_calls(&c.body),
            func: self.func.clone(),
            line,
            col,
        });
    }

    /// Parse and visit a `verus! { }` body; `top`: a top-level body, whose items are the
    /// file's surface.
    fn verus_body(&mut self, body: TokenStream, top: bool) {
        match verus_syn::parse2::<verus_syn::File>(body) {
            Ok(f) => {
                if top {
                    surface_items(&f.items, &mut self.out.surface);
                }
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

    /// Record a documentable item.
    fn record_item(
        &mut self,
        kind: ItemKind,
        ident: &proc_macro2::Ident,
        attrs: &[verus_syn::Attribute],
        public: bool,
    ) {
        let (line, col) = pos(ident.span());
        self.out.items.push(ItemDoc {
            kind,
            name: ident.to_string(),
            public,
            doc: doc_text(attrs),
            line,
            col,
        });
    }

    /// Record each `cfg` or `cfg_attr` attribute among `attrs` of ghost statement `stmt`.
    fn cfg_ghost_stmt<'a>(
        &mut self,
        stmt: &'static str,
        attrs: impl Iterator<Item = &'a verus_syn::Attribute>,
    ) {
        for a in attrs {
            if a.path().is_ident("cfg") || a.path().is_ident("cfg_attr") {
                let (line, col) = pos(a.pound_token.span);
                self.out.cfg_ghost_stmts.push(CfgGhostStmt {
                    stmt,
                    attr: compact(quote_tokens(&a.meta)),
                    line,
                    col,
                });
            }
        }
    }

    /// Record a `const` or `static` item's exempt span: from its keyword to its last token.
    fn exempt_item(&mut self, why: ExemptReason, keyword: Span, end: Span) {
        self.out.literal_exempt.push(LiteralExempt {
            from: pos(keyword),
            to: last_pos(end),
            why,
        });
    }

    /// Record a `#[cfg(test)]` item from its first attribute to `end` (its last token).
    fn test_item(&mut self, attrs: &[verus_syn::Attribute], end: impl FnOnce() -> Span) {
        let Some(first) = attrs.first() else { return };
        let from = pos(first.pound_token.span).0;
        if is_cfg_test(attrs) {
            self.out.test_spans.push((from, end_line(end())));
        } else if let Some(features) = cfg_test_features(attrs) {
            self.out
                .feature_spans
                .push((from, end_line(end()), features));
        } else if let Some(names) = cfg_names(attrs) {
            self.out.cfg_spans.push((from, end_line(end()), names));
        }
    }

    /// Record `whole`, a part of an item with attributes `attrs`, when plain cfgs gate it.
    fn cfg_part<T: quote::ToTokens>(&mut self, attrs: &[verus_syn::Attribute], whole: &T) {
        if let (Some(first), Some(names)) = (attrs.first(), cfg_names(attrs)) {
            let last = quote_tokens(whole).into_iter().last();
            let end = last.map_or_else(Span::call_site, |t| match t {
                TokenTree::Group(g) => g.span_close(),
                t => t.span(),
            });
            let from = pos(first.pound_token.span).0;
            self.out
                .cfg_spans
                .push((from, end_line(end).max(from), names));
        }
    }
}

fn quote_tokens<T: quote::ToTokens + ?Sized>(t: &T) -> TokenStream {
    let mut ts = TokenStream::new();
    t.to_tokens(&mut ts);
    ts
}

fn use_renames(
    tree: &verus_syn::UseTree,
    path: &mut Vec<String>,
    exported: bool,
    out: &mut Vec<UseRename>,
) {
    match tree {
        verus_syn::UseTree::Path(p) => {
            path.push(p.ident.to_string());
            use_renames(&p.tree, path, exported, out);
            path.pop();
        }
        verus_syn::UseTree::Rename(r) => {
            let (line, col) = pos(r.ident.span());
            out.push(UseRename {
                name: r.ident.to_string(),
                path: path.clone(),
                rename: r.rename.to_string(),
                exported,
                line,
                col,
            });
        }
        verus_syn::UseTree::Group(g) => g
            .items
            .iter()
            .for_each(|t| use_renames(t, path, exported, out)),
        verus_syn::UseTree::Name(_) | verus_syn::UseTree::Glob(_) => {}
    }
}

impl Collector {
    /// Visit `what` as code that is not compiled ([`FieldUseInfo::ghost`]).
    fn as_ghost(&mut self, what: impl FnOnce(&mut Self)) {
        let was = std::mem::replace(&mut self.ghost, true);
        what(self);
        self.ghost = was;
    }

    /// Whether this place is not compiled: said by the code around it, or by its function's mode.
    fn is_ghost(&self) -> bool {
        self.ghost || (self.func.as_ref()).is_some_and(|f| f.mode != FnMode::Exec)
    }
}

impl<'ast> Visit<'ast> for Collector {
    fn visit_signature_spec(&mut self, i: &'ast verus_syn::SignatureSpec) {
        self.as_ghost(|v| visit::visit_signature_spec(v, i));
    }

    fn visit_specification(&mut self, i: &'ast verus_syn::Specification) {
        self.as_ghost(|v| visit::visit_specification(v, i));
    }

    fn visit_assert(&mut self, i: &'ast verus_syn::Assert) {
        self.as_ghost(|v| visit::visit_assert(v, i));
    }

    fn visit_assert_forall(&mut self, i: &'ast verus_syn::AssertForall) {
        self.as_ghost(|v| visit::visit_assert_forall(v, i));
    }

    fn visit_assume(&mut self, i: &'ast verus_syn::Assume) {
        self.as_ghost(|v| visit::visit_assume(v, i));
    }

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
        self.record_fn(end, &i.sig, body, &i.attrs, is_pub(&i.vis));
        self.record_item(ItemKind::Fn, &i.sig.ident, &i.attrs, is_pub(&i.vis));
        let saved = self.enter_fn(&i.sig);
        self.generics.push(generic_bounds(&i.sig.generics));
        visit::visit_item_fn(self, i);
        self.generics.pop();
        self.func = saved;
    }

    fn visit_impl_item_fn(&mut self, i: &'ast verus_syn::ImplItemFn) {
        let end = i.block.brace_token.span.close();
        self.test_item(&i.attrs, || end);
        self.record_fn(end, &i.sig, Some(&i.block), &i.attrs, is_pub(&i.vis));
        self.record_item(ItemKind::Fn, &i.sig.ident, &i.attrs, is_pub(&i.vis));
        let saved = self.enter_fn(&i.sig);
        self.generics.push(generic_bounds(&i.sig.generics));
        visit::visit_impl_item_fn(self, i);
        self.generics.pop();
        self.func = saved;
    }

    fn visit_trait_item_fn(&mut self, i: &'ast verus_syn::TraitItemFn) {
        let end = i
            .default
            .as_ref()
            .map(|b| b.brace_token.span.close())
            .or_else(|| i.semi_token.map(|t| t.span))
            .unwrap_or_else(|| i.sig.ident.span());
        self.test_item(&i.attrs, || end);
        self.record_fn(end, &i.sig, i.default.as_ref(), &i.attrs, true);
        self.record_item(ItemKind::Fn, &i.sig.ident, &i.attrs, self.trait_pub);
        let saved = self.enter_fn(&i.sig);
        self.generics.push(generic_bounds(&i.sig.generics));
        visit::visit_trait_item_fn(self, i);
        self.generics.pop();
        self.func = saved;
    }

    fn visit_item_impl(&mut self, i: &'ast verus_syn::ItemImpl) {
        self.test_item(&i.attrs, || i.brace_token.span.close());
        let ctx = (
            last_ident_of_type(&i.self_ty),
            i.trait_
                .as_ref()
                .and_then(|t| t.1.segments.last().map(|s| s.ident.to_string())),
        );
        if let Some((None, path, _)) = &i.trait_
            && let Some(last) = path.segments.last()
        {
            let (line, col) = pos(i.impl_token.span);
            self.out.trait_impls.push(TraitImplInfo {
                trait_name: last.ident.to_string(),
                trait_path: compact(quote_tokens(path)),
                self_type: ctx.0.clone(),
                in_verus: self.in_verus,
                items: i
                    .items
                    .iter()
                    .filter_map(|it| match it {
                        verus_syn::ImplItem::Fn(f) => Some(f.sig.ident.to_string()),
                        verus_syn::ImplItem::Const(c) => Some(c.ident.to_string()),
                        verus_syn::ImplItem::Type(t) => Some(t.ident.to_string()),
                        _ => None,
                    })
                    .collect(),
                line,
                col,
            });
        }
        let saved = self.impl_ctx.replace(ctx);
        let saved_trait = std::mem::replace(&mut self.in_trait, false);
        self.generics.push(generic_bounds(&i.generics));
        visit::visit_item_impl(self, i);
        self.generics.pop();
        self.impl_ctx = saved;
        self.in_trait = saved_trait;
    }

    fn visit_item_trait(&mut self, i: &'ast verus_syn::ItemTrait) {
        self.test_item(&i.attrs, || i.brace_token.span.close());
        self.record_item(ItemKind::Trait, &i.ident, &i.attrs, is_pub(&i.vis));
        let (line, col) = pos(i.ident.span());
        self.out.traits.push(TraitInfo {
            name: i.ident.to_string(),
            in_verus: self.in_verus,
            ghost_required: ghost_required(&i.items),
            contract_fns: contract_fns(&i.items),
            line,
            col,
        });
        let saved = self.impl_ctx.take();
        let saved_trait = std::mem::replace(&mut self.in_trait, true);
        let saved_name = self.trait_decl_name.replace(i.ident.to_string());
        let saved_pub = std::mem::replace(&mut self.trait_pub, is_pub(&i.vis));
        self.generics.push(generic_bounds(&i.generics));
        visit::visit_item_trait(self, i);
        self.generics.pop();
        self.impl_ctx = saved;
        self.in_trait = saved_trait;
        self.trait_decl_name = saved_name;
        self.trait_pub = saved_pub;
    }

    fn visit_item_macro(&mut self, i: &'ast verus_syn::ItemMacro) {
        self.test_item(&i.attrs, || {
            i.semi_token.map_or_else(
                || match &i.mac.delimiter {
                    verus_syn::MacroDelimiter::Paren(p) => p.span.close(),
                    verus_syn::MacroDelimiter::Brace(b) => b.span.close(),
                    verus_syn::MacroDelimiter::Bracket(b) => b.span.close(),
                },
                |t| t.span,
            )
        });
        visit::visit_item_macro(self, i);
    }

    fn visit_item_struct(&mut self, i: &'ast verus_syn::ItemStruct) {
        let end = i.semi_token.map_or_else(
            || match &i.fields {
                verus_syn::Fields::Named(n) => n.brace_token.span.close(),
                verus_syn::Fields::Unnamed(u) => u.paren_token.span.close(),
                verus_syn::Fields::Unit => i.ident.span(),
            },
            |t| t.span,
        );
        self.test_item(&i.attrs, || end);
        let public = is_pub(&i.vis);
        let single_field = match &i.fields {
            verus_syn::Fields::Named(n) if n.named.len() == 1 => {
                Some(compact(quote_tokens(&n.named[0].ty)))
            }
            verus_syn::Fields::Unnamed(u) if u.unnamed.len() == 1 => {
                Some(compact(quote_tokens(&u.unnamed[0].ty)))
            }
            _ => None,
        };
        self.record_item(ItemKind::Struct, &i.ident, &i.attrs, public);
        let (line, col) = pos(i.ident.span());
        self.out.types.push(TypeDef {
            kind: TypeKind::Struct,
            name: i.ident.to_string(),
            public,
            single_field,
            fields: struct_fields(&i.fields),
            derives: derives(&i.attrs),
            cfg_derives: cfg_derives(&i.attrs),
            repr: repr_idents(&i.attrs),
            type_params: type_params(&i.generics),
            target: None,
            in_verus: self.in_verus,
            line,
            col,
        });
        self.field_sites(&i.ident.to_string(), &i.fields, public, true);
        if let verus_syn::Fields::Named(n) = &i.fields {
            for f in &n.named {
                if let Some(id) = &f.ident {
                    let (line, col) = pos(id.span());
                    self.out.fields.push(FieldInfo {
                        strukt: i.ident.to_string(),
                        name: id.to_string(),
                        ty: compact(quote_tokens(&f.ty)),
                        public: public && is_pub(&f.vis),
                        line,
                        col,
                    });
                }
            }
        }
        visit::visit_item_struct(self, i);
    }

    fn visit_arm(&mut self, a: &'ast verus_syn::Arm) {
        self.cfg_part(&a.attrs, a);
        let mut rf = RestFinder(Vec::new());
        rf.visit_pat(&a.pat);
        let wildcard = matches!(a.pat, verus_syn::Pat::Wild(_));
        let binding = matches!(&a.pat, verus_syn::Pat::Ident(i) if i.subpat.is_none()
            && i.ident.to_string().starts_with(|c: char| c.is_lowercase() || c == '_'));
        let (line, col) = pat_pos(&a.pat).unwrap_or_else(|| pos(a.fat_arrow_token.spans[0]));
        let body = if wildcard || binding {
            let mut b = compact(quote_tokens(&*a.body));
            if b.len() > 120 {
                let mut cut = 120;
                while !b.is_char_boundary(cut) {
                    cut -= 1;
                }
                b.truncate(cut);
            }
            b
        } else {
            String::new()
        };
        self.out.arms.push(ArmInfo {
            wildcard,
            binding,
            guarded: a.guard.is_some(),
            body_is_lit: matches!(&*a.body, verus_syn::Expr::Lit(_)),
            rests: rf.0,
            body,
            func: self.func.clone(),
            line,
            col,
        });
        visit::visit_arm(self, a);
    }

    fn visit_expr_unary(&mut self, e: &'ast verus_syn::ExprUnary) {
        if matches!(e.op, verus_syn::UnOp::Proof(_)) {
            // A statement-level `#[a] proof { }` keeps `#[a]` on the inner block; an expression
            // one keeps it on the unary.
            let inner: &[verus_syn::Attribute] = match &*e.expr {
                verus_syn::Expr::Block(b) => &b.attrs,
                _ => &[],
            };
            self.cfg_ghost_stmt("proof { }", e.attrs.iter().chain(inner));
        }
        if matches!(
            e.op,
            verus_syn::UnOp::Forall(_) | verus_syn::UnOp::Exists(_) | verus_syn::UnOp::Choose(_)
        ) {
            self.quantifier = true;
        }
        if matches!(e.op, verus_syn::UnOp::Proof(_)) {
            self.as_ghost(|v| visit::visit_expr_unary(v, e));
        } else {
            visit::visit_expr_unary(self, e);
        }
        self.quantifier = false;
    }

    fn visit_signature(&mut self, i: &'ast verus_syn::Signature) {
        for a in &i.inputs {
            if let verus_syn::FnArgKind::Typed(t) = &a.kind {
                self.out
                    .pattern_binds
                    .extend(typed_bind(&t.pat, &t.ty, self.in_verus));
            }
        }
        visit::visit_signature(self, i);
    }

    fn visit_expr_closure(&mut self, c: &'ast verus_syn::ExprClosure) {
        for i in &c.inputs {
            locals(&i.pat, None, &mut self.out.locals);
            if let verus_syn::Pat::Type(t) = &i.pat {
                self.out
                    .pattern_binds
                    .extend(typed_bind(&t.pat, &t.ty, self.in_verus));
            }
        }
        if std::mem::replace(&mut self.quantifier, false) {
            self.record_quantifier(c);
            visit::visit_expr_closure(self, c);
            return;
        }
        let params = c
            .inputs
            .iter()
            .map(|a| match &a.pat {
                verus_syn::Pat::Type(t) => compact(quote_tokens(&*t.pat)),
                p => compact(quote_tokens(p)),
            })
            .collect();
        let body = match &*c.body {
            verus_syn::Expr::Path(p) if p.qself.is_none() && p.path.segments.len() == 1 => {
                ClosureBody::Ident(p.path.segments[0].ident.to_string())
            }
            verus_syn::Expr::Lit(l) => ClosureBody::Lit(compact(quote_tokens(&l.lit))),
            _ => ClosureBody::Other,
        };
        let (line, col) = pos(c.or1_token.span);
        let ctx = self
            .closure_ctx
            .iter()
            .rev()
            .find(|(at, _)| *at == (line, col))
            .map(|(_, x)| x.clone());
        self.out.closures.push(ClosureInfo {
            params,
            body,
            func: self.func.clone(),
            line,
            col,
            end: last_pos(c.span()),
            arg_of: ctx.clone().and_then(Result::ok),
            bound_to: ctx.and_then(Result::err),
        });
        visit::visit_expr_closure(self, c);
    }

    fn visit_item_mod(&mut self, i: &'ast verus_syn::ItemMod) {
        self.test_item(&i.attrs, || {
            i.content.as_ref().map_or_else(
                || i.semi.map_or_else(|| i.ident.span(), |t| t.span),
                |c| c.0.span.close(),
            )
        });
        self.record_item(ItemKind::Mod, &i.ident, &i.attrs, is_pub(&i.vis));
        let (line, col) = pos(i.mod_token.span);
        let (cfg_paths, unclear) = cfg_paths(&i.attrs);
        let was = self.inline_unclear;
        self.inline_unclear |= i.content.is_some() && (unclear || !cfg_paths.is_empty());
        self.out.mods.push(ModDecl {
            name: i.ident.to_string(),
            external: i.content.is_none(),
            cfg_test: is_cfg_test(&i.attrs),
            cfg_features: cfg_test_features(&i.attrs).unwrap_or_default(),
            cfg_names: cfg_names(&i.attrs).unwrap_or_default(),
            path_attr: path_attr(&i.attrs),
            cfg_paths,
            path_unclear: unclear || self.inline_unclear,
            in_macro: self.in_macro,
            inline: self.inline.clone(),
            attr_lines: i.attrs.iter().map(|a| pos(a.pound_token.span).0).collect(),
            line,
            col,
        });
        let name = i.ident.to_string().trim_start_matches("r#").to_string();
        self.inline.push((name, path_attr(&i.attrs)));
        visit::visit_item_mod(self, i);
        self.inline.pop();
        self.inline_unclear = was;
    }

    fn visit_item_use(&mut self, i: &'ast verus_syn::ItemUse) {
        self.test_item(&i.attrs, || i.semi_token.span);
        use_renames(
            &i.tree,
            &mut Vec::new(),
            !matches!(i.vis, verus_syn::Visibility::Inherited),
            &mut self.out.use_renames,
        );
        use_paths(&i.tree, "", is_pub(&i.vis), &mut self.out.use_paths);
        visit::visit_item_use(self, i);
    }

    fn visit_item_enum(&mut self, i: &'ast verus_syn::ItemEnum) {
        self.test_item(&i.attrs, || i.brace_token.span.close());
        self.record_item(ItemKind::Enum, &i.ident, &i.attrs, is_pub(&i.vis));
        let (line, col) = pos(i.ident.span());
        self.out.types.push(TypeDef {
            kind: TypeKind::Enum,
            name: i.ident.to_string(),
            public: is_pub(&i.vis),
            single_field: None,
            fields: Vec::new(),
            derives: derives(&i.attrs),
            cfg_derives: cfg_derives(&i.attrs),
            repr: repr_idents(&i.attrs),
            type_params: type_params(&i.generics),
            target: None,
            in_verus: self.in_verus,
            line,
            col,
        });
        let ghost_only = is_cfg_ghost(&i.attrs);
        for v in &i.variants {
            let owner = format!("{}::{}", i.ident, v.ident);
            self.field_sites(&owner, &v.fields, is_pub(&i.vis), false);
            let (vline, vcol) = pos(v.ident.span());
            self.out.variants.push(VariantInfo {
                enum_name: i.ident.to_string(),
                enum_line: line,
                name: v.ident.to_string(),
                public: is_pub(&i.vis),
                ghost_only,
                line: vline,
                col: vcol,
            });
        }
        visit::visit_item_enum(self, i);
    }

    fn visit_item_type(&mut self, i: &'ast verus_syn::ItemType) {
        self.test_item(&i.attrs, || i.semi_token.span);
        self.record_item(ItemKind::Type, &i.ident, &i.attrs, is_pub(&i.vis));
        let (line, col) = pos(i.ident.span());
        self.out.types.push(TypeDef {
            kind: TypeKind::Alias,
            name: i.ident.to_string(),
            public: is_pub(&i.vis),
            single_field: None,
            fields: Vec::new(),
            derives: Vec::new(),
            cfg_derives: Vec::new(),
            repr: Vec::new(),
            type_params: type_params(&i.generics),
            target: Some(compact(quote_tokens(&i.ty))),
            in_verus: self.in_verus,
            line,
            col,
        });
        self.type_site(
            SiteKind::Alias,
            i.ident.to_string(),
            None,
            None,
            is_pub(&i.vis),
            (line, col),
            &i.ty,
        );
        let mut target_idents = Vec::new();
        idents_in(quote_tokens(&i.ty), &mut target_idents);
        let head = match &*i.ty {
            verus_syn::Type::Path(tp) if tp.qself.is_none() => tp
                .path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect(),
            _ => Vec::new(),
        };
        self.out.type_aliases.push(TypeAlias {
            name: i.ident.to_string(),
            target_idents,
            head,
            exported: !matches!(i.vis, verus_syn::Visibility::Inherited),
            line,
            col,
        });
        visit::visit_item_type(self, i);
    }

    fn visit_item_const(&mut self, i: &'ast verus_syn::ItemConst) {
        let end = i
            .semi_token
            .map(|t| t.span)
            .or_else(|| i.block.as_ref().map(|b| b.brace_token.span.close()))
            .unwrap_or_else(|| i.ident.span());
        self.test_item(&i.attrs, || end);
        self.record_item(ItemKind::Const, &i.ident, &i.attrs, is_pub(&i.vis));
        self.exempt_item(ExemptReason::ConstItem, i.const_token.span, end);
        let at = pos(i.ident.span());
        self.type_site(
            SiteKind::Const,
            i.ident.to_string(),
            None,
            None,
            is_pub(&i.vis),
            at,
            &i.ty,
        );
        visit::visit_item_const(self, i);
    }

    fn visit_impl_item_const(&mut self, i: &'ast verus_syn::ImplItemConst) {
        let end = i
            .semi_token
            .map(|t| t.span)
            .or_else(|| i.block.as_ref().map(|b| b.brace_token.span.close()))
            .unwrap_or_else(|| i.ident.span());
        self.test_item(&i.attrs, || end);
        self.record_item(ItemKind::Const, &i.ident, &i.attrs, is_pub(&i.vis));
        self.exempt_item(ExemptReason::ConstItem, i.const_token.span, end);
        let public = is_pub(&i.vis) || self.impl_ctx.as_ref().is_some_and(|c| c.1.is_some());
        let at = pos(i.ident.span());
        self.type_site(
            SiteKind::Const,
            i.ident.to_string(),
            None,
            None,
            public,
            at,
            &i.ty,
        );
        visit::visit_impl_item_const(self, i);
    }

    fn visit_trait_item_type(&mut self, i: &'ast verus_syn::TraitItemType) {
        self.test_item(&i.attrs, || i.semi_token.span);
        visit::visit_trait_item_type(self, i);
    }

    fn visit_impl_item_type(&mut self, i: &'ast verus_syn::ImplItemType) {
        self.test_item(&i.attrs, || i.semi_token.span);
        visit::visit_impl_item_type(self, i);
    }

    fn visit_trait_item_const(&mut self, i: &'ast verus_syn::TraitItemConst) {
        self.test_item(&i.attrs, || i.semi_token.span);
        self.record_item(ItemKind::Const, &i.ident, &i.attrs, self.trait_pub);
        let at = pos(i.ident.span());
        self.type_site(
            SiteKind::Const,
            i.ident.to_string(),
            None,
            None,
            true,
            at,
            &i.ty,
        );
        self.exempt_item(
            ExemptReason::ConstItem,
            i.const_token.span,
            i.semi_token.span,
        );
        visit::visit_trait_item_const(self, i);
    }

    fn visit_item_static(&mut self, i: &'ast verus_syn::ItemStatic) {
        let end = i
            .semi_token
            .map(|t| t.span)
            .or_else(|| i.block.as_ref().map(|b| b.brace_token.span.close()))
            .unwrap_or_else(|| i.ident.span());
        self.test_item(&i.attrs, || end);
        self.record_item(ItemKind::Static, &i.ident, &i.attrs, is_pub(&i.vis));
        self.exempt_item(ExemptReason::StaticItem, i.static_token.span, end);
        let at = pos(i.ident.span());
        self.type_site(
            SiteKind::Static,
            i.ident.to_string(),
            None,
            None,
            is_pub(&i.vis),
            at,
            &i.ty,
        );
        visit::visit_item_static(self, i);
    }

    fn visit_expr_binary(&mut self, e: &'ast verus_syn::ExprBinary) {
        if matches!(
            e.op,
            verus_syn::BinOp::Shl(_)
                | verus_syn::BinOp::Shr(_)
                | verus_syn::BinOp::ShlAssign(_)
                | verus_syn::BinOp::ShrAssign(_)
        ) {
            let span = e.right.span();
            self.out.literal_exempt.push(LiteralExempt {
                from: pos(span),
                to: last_pos(span),
                why: ExemptReason::ShiftOperand,
            });
        }
        if is_compound_assign(&e.op) {
            self.out.field_uses.extend(field_use(
                &e.left,
                FieldUse::Assign,
                self.in_verus,
                self.is_ghost(),
            ));
        }
        visit::visit_expr_binary(self, e);
    }

    fn visit_expr_assign(&mut self, e: &'ast verus_syn::ExprAssign) {
        let ghost = self.is_ghost();
        self.out
            .field_uses
            .extend(assigned(&e.left, self.in_verus, ghost));
        visit::visit_expr_assign(self, e);
    }

    fn visit_expr_reference(&mut self, e: &'ast verus_syn::ExprReference) {
        if e.mutability.is_some() {
            self.out.field_uses.extend(field_use(
                &e.expr,
                FieldUse::MutRef,
                self.in_verus,
                self.is_ghost(),
            ));
        }
        visit::visit_expr_reference(self, e);
    }

    fn visit_assume_specification(&mut self, i: &'ast verus_syn::AssumeSpecification) {
        let (line, col) = pos(i.assume_specification.span);
        let (output_tree, output_tracked) = output_facts(&i.output);
        self.out.assume_specs.push(AssumeSpecInfo {
            path: compact(quote_tokens(&i.path)),
            type_params: fn_type_params(&i.generics),
            output_tree,
            output_tracked,
            ensures: clause_tokens(i.ensures.as_ref().map(|e| &e.exprs)),
            line,
            col,
        });
        visit::visit_assume_specification(self, i);
    }

    fn visit_expr_path(&mut self, e: &'ast verus_syn::ExprPath) {
        let mut segs = Vec::new();
        let mut generic_args = Vec::new();
        if let Some(q) = &e.qself {
            if let Some(id) = last_ident_of_type(&q.ty) {
                segs.push(id);
            }
            generic_args.push(type_tree(&q.ty));
        }
        for s in &e.path.segments {
            segs.push(s.ident.to_string());
            if let verus_syn::PathArguments::AngleBracketed(a) = &s.arguments {
                for g in &a.args {
                    if let verus_syn::GenericArgument::Type(t) = g {
                        generic_args.push(type_tree(t));
                    }
                }
            }
        }
        let (line, col) = pos(e.span());
        self.out.expr_paths.push(ExprPathInfo {
            path: segs.join("::"),
            generic_args,
            in_verus: self.in_verus,
            ghost: self.is_ghost(),
            in_pattern: self.in_pat,
            line,
            col,
        });
        if e.qself.is_none() && !self.in_pat {
            self.out.constructions.extend(path_construction(
                &e.path,
                self.in_verus,
                self.is_ghost(),
                false,
            ));
        }
        visit::visit_expr_path(self, e);
    }

    fn visit_stmt(&mut self, s: &'ast verus_syn::Stmt) {
        let attrs = match s {
            verus_syn::Stmt::Local(l) => &l.attrs,
            verus_syn::Stmt::Expr(e, _) => statement_attrs(e),
            verus_syn::Stmt::Macro(m) => &m.attrs,
            verus_syn::Stmt::Item(_) => &[][..],
        };
        self.cfg_part(attrs, s);
        visit::visit_stmt(self, s);
    }

    fn visit_field(&mut self, f: &'ast verus_syn::Field) {
        self.cfg_part(&f.attrs, f);
        visit::visit_field(self, f);
    }

    fn visit_field_value(&mut self, f: &'ast verus_syn::FieldValue) {
        self.cfg_part(&f.attrs, f);
        visit::visit_field_value(self, f);
    }

    fn visit_expr_struct(&mut self, e: &'ast verus_syn::ExprStruct) {
        self.out
            .constructions
            .extend(struct_construction(e, self.in_verus, self.is_ghost()));
        visit::visit_expr_struct(self, e);
    }

    fn visit_local(&mut self, l: &'ast verus_syn::Local) {
        if let (Some(init), verus_syn::Pat::Ident(id)) = (&l.init, &l.pat)
            && let verus_syn::Expr::Closure(c) = strip_parens(&init.expr)
        {
            self.closure_ctx
                .push((pos(c.or1_token.span), Err(id.ident.to_string())));
        }
        if l.ghost.is_some() {
            self.cfg_ghost_stmt("let ghost", l.attrs.iter());
        } else if l.tracked.is_some() {
            self.cfg_ghost_stmt("let tracked", l.attrs.iter());
        }
        if let verus_syn::Pat::Type(t) = &l.pat {
            let (line, col) = pos(t.ty.span());
            self.out.let_types.push(LetTypeInfo {
                tree: type_tree(&t.ty),
                line,
                col,
            });
        }
        if let Some(init) = &l.init {
            self.out
                .pattern_binds
                .extend(pattern_bind(&l.pat, &init.expr, self.in_verus));
        }
        let init = l.init.as_ref().map(|i| &*i.expr);
        locals(&l.pat, init, &mut self.out.locals);
        if l.ghost.is_some() || l.tracked.is_some() {
            self.as_ghost(|v| visit::visit_local(v, l));
        } else {
            visit::visit_local(self, l);
        }
    }

    fn visit_pat(&mut self, p: &'ast verus_syn::Pat) {
        let was = std::mem::replace(&mut self.in_pat, true);
        visit::visit_pat(self, p);
        self.in_pat = was;
    }

    fn visit_expr_match(&mut self, e: &'ast verus_syn::ExprMatch) {
        for a in &e.arms {
            self.out
                .pattern_binds
                .extend(pattern_bind(&a.pat, &e.expr, self.in_verus));
            locals(&a.pat, Some(&e.expr), &mut self.out.locals);
        }
        visit::visit_expr_match(self, e);
    }

    fn visit_expr_let(&mut self, e: &'ast verus_syn::ExprLet) {
        self.out
            .pattern_binds
            .extend(pattern_bind(&e.pat, &e.expr, self.in_verus));
        locals(&e.pat, Some(&e.expr), &mut self.out.locals);
        visit::visit_expr_let(self, e);
    }

    fn visit_expr_for_loop(&mut self, e: &'ast verus_syn::ExprForLoop) {
        self.out
            .pattern_binds
            .extend(pattern_bind(&e.pat, &e.expr, self.in_verus));
        locals(&e.pat, Some(&e.expr), &mut self.out.locals);
        visit::visit_expr_for_loop(self, e);
    }

    fn visit_expr_call(&mut self, e: &'ast verus_syn::ExprCall) {
        if let verus_syn::Expr::Path(p) = strip_parens(&e.func)
            && let Some(seg) = p.path.segments.last()
        {
            self.closure_args(&seg.ident.to_string(), e.args.iter());
        }
        visit::visit_expr_call(self, e);
    }

    fn visit_expr_method_call(&mut self, e: &'ast verus_syn::ExprMethodCall) {
        let how = FieldUse::Method(e.method.to_string());
        self.out
            .field_uses
            .extend(field_use(&e.receiver, how, self.in_verus, self.is_ghost()));
        self.closure_args(&e.method.to_string(), e.args.iter());
        for a in &e.args {
            if let verus_syn::Expr::Closure(c) = strip_parens(a) {
                let untyped =
                    |i: &&verus_syn::ClosureArg| !matches!(i.pat, verus_syn::Pat::Type(_));
                for i in c.inputs.iter().filter(untyped) {
                    self.out
                        .pattern_binds
                        .extend(pattern_bind(&i.pat, &e.receiver, self.in_verus));
                    locals(&i.pat, Some(&e.receiver), &mut self.out.locals);
                }
            }
        }
        if let Some(t) = &e.turbofish {
            let types = t.args.iter().filter_map(|g| match g {
                verus_syn::GenericArgument::Type(t) => Some(type_tree(t)),
                _ => None,
            });
            let (line, col) = pos(e.method.span());
            let call = ExprPathInfo {
                path: e.method.to_string(),
                generic_args: types.collect(),
                in_verus: self.in_verus,
                ghost: self.is_ghost(),
                in_pattern: false,
                line,
                col,
            };
            self.out.turbofish_methods.push(call);
        }
        self.out.literal_exempt.push(LiteralExempt {
            from: pos(e.paren_token.span.open()),
            to: last_pos(e.paren_token.span.close()),
            why: ExemptReason::MethodArgs(e.method.to_string()),
        });
        visit::visit_expr_method_call(self, e);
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
        let mut cfg_attr = Vec::new();
        if let verus_syn::Meta::List(l) = &a.meta
            && a.path().is_ident("cfg_attr")
        {
            cfg_attr_metas(l.tokens.clone(), &mut cfg_attr);
        }
        // A doc attribute (`///`) holds no tokens a rule reads: it is dropped from the token list.
        if !a.path().is_ident("doc") {
            self.out.literal_exempt.push(LiteralExempt {
                from: (line, col),
                to: last_pos(a.bracket_token.span.close()),
                why: ExemptReason::Attribute,
            });
        }
        self.out.attrs.push(AttrInfo {
            path: path_string(a.path()),
            arg_idents,
            args,
            inner: matches!(a.style, verus_syn::AttrStyle::Inner(_)),
            cfg_attr,
            line,
            col,
        });
        visit::visit_attribute(self, a);
    }

    fn visit_reveal_hide(&mut self, i: &'ast verus_syn::RevealHide) {
        self.out.reveals.push(pos(i.paren_token.span.open()));
        let (line, col) = i
            .path
            .path
            .segments
            .first()
            .map_or_else(|| pos(i.paren_token.span.open()), |s| pos(s.ident.span()));
        self.out.reveal_targets.push(RevealInfo {
            path: path_string(&i.path.path),
            hide: i.hide_token.is_some(),
            line,
            col,
        });
        visit::visit_reveal_hide(self, i);
    }

    fn visit_item_broadcast_group(&mut self, i: &'ast verus_syn::ItemBroadcastGroup) {
        let (line, col) = pos(i.ident.span());
        self.out.broadcast_groups.push(BroadcastGroupInfo {
            name: i.ident.to_string(),
            public: is_pub(&i.vis),
            ghost_only: is_cfg_ghost(&i.attrs),
            line,
            col,
        });
        visit::visit_item_broadcast_group(self, i);
    }

    fn visit_broadcast_use(&mut self, i: &'ast verus_syn::BroadcastUse) {
        let (line, col) = pos(i.broadcast_use_tokens.0.span);
        self.out.broadcast_uses.push((line, col));
        self.out.broadcast_use_items.push(BroadcastUseInfo {
            line,
            col,
            paths: i.paths.iter().map(|p| compact(quote_tokens(p))).collect(),
            in_fn: self.func.is_some(),
        });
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
        let (from, to) = macro_delims(m);
        self.out.literal_exempt.push(LiteralExempt {
            from,
            to,
            why: ExemptReason::MacroBody(name.clone()),
        });
        if name == "verus" {
            // A top-level body was taken out before parsing (empty here) and is parsed by
            // `verus_body`; a nested one (inside a module) is parsed now.
            if !m.tokens.is_empty() {
                self.verus_body(m.tokens.clone(), false);
            }
        } else if m.delimiter_is_brace()
            && let Ok(f) = verus_syn::parse2::<verus_syn::File>(m.tokens.clone())
            && !f.items.is_empty()
        {
            // An item macro whose body is items (`cfg_if! { .. }`-style): read the items in place.
            let was = std::mem::replace(&mut self.in_macro, true);
            self.visit_file(&f);
            self.in_macro = was;
        } else {
            // An expression macro (`vec![..]`, `assert_eq!(..)`): its arguments may build values.
            let mut facts = MacroFacts::default();
            macro_facts(m, self.in_verus, self.is_ghost(), &mut facts);
            self.out.constructions.extend(facts.ctors);
            self.out.field_uses.extend(facts.fields);
            self.out.unparsed_macros.extend(facts.unparsed);
            self.out.locals.extend(facts.locals);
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
    /// The positions in [`ParsedFile::tokens`] of the identifiers (`r#` dropped) and literals
    /// spelled `text`, and of `$` for `"$"`, in order.
    #[must_use]
    pub fn positions(&self, text: &str) -> &[usize] {
        self.token_index
            .get_or_init(|| {
                let mut m: std::collections::HashMap<String, Vec<usize>> =
                    std::collections::HashMap::new();
                for (i, t) in self.tokens.iter().enumerate() {
                    let key = match t.kind {
                        TokKind::Ident => t.text.strip_prefix("r#").unwrap_or(&t.text),
                        TokKind::Literal => &t.text,
                        _ if t.text == "$" => "$",
                        _ => continue,
                    };
                    m.entry(key.to_string()).or_default().push(i);
                }
                m
            })
            .get(text)
            .map_or(&[], Vec::as_slice)
    }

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
                    Ok(f) => {
                        surface_items(&f.items, &mut c.out.surface);
                        c.visit_file(&f);
                    }
                    Err(e) => {
                        let (l, col) = pos(e.span());
                        c.error = Some(format!("{l}:{col}: {e}"));
                    }
                }
                for body in bodies {
                    c.verus_body(body, true);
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
        out.feature_spans.sort_unstable();
        out.cfg_spans.sort_unstable();
        out.fns.sort_by_key(|f| f.line);
        out.mods.sort_by_key(|m| m.line);
        out.attrs.sort_by_key(|a| a.line);
        out.macros.sort_by_key(|m| m.line);
        out.arms.sort_by_key(|a| (a.line, a.col));
        out.closures.sort_by_key(|c| (c.line, c.col));
        out.constructions.sort_by_key(|c| (c.line, c.col));
        out.field_uses.sort_by_key(|c| (c.line, c.col));
        out.unparsed_macros.sort_by_key(|c| (c.line, c.col));
        out.pattern_binds.sort_by_key(|c| (c.line, c.col));
        out.reveal_targets.sort_by_key(|r| (r.line, r.col));
        out.items.sort_by_key(|i| (i.line, i.col));
        out.surface.sort_by_key(|i| (i.line, i.col));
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

    /// Index of the first token at or after `(line, col)`.
    #[must_use]
    pub fn token_index(&self, at: (u32, u32)) -> usize {
        self.tokens.partition_point(|t| (t.line, t.col) < at)
    }

    /// Tokens strictly between two positions (a body's braces, say).
    #[must_use]
    pub fn tokens_between(&self, from: (u32, u32), to: (u32, u32)) -> &[Tok] {
        let a = self.tokens.partition_point(|t| (t.line, t.col) <= from);
        let b = self.tokens.partition_point(|t| (t.line, t.col) < to).max(a);
        &self.tokens[a..b]
    }

    /// The file name (last path segment).
    #[must_use]
    pub fn file_name(&self) -> &str {
        self.path.rsplit('/').next().unwrap_or(&self.path)
    }
}

/// Lines covered by possibly nested or overlapping spans.
pub(crate) fn span_lines(spans: &[(u32, u32)]) -> u32 {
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

    /// Items gated by a feature alone, or by `any(test, feature ..)`, are recorded with their
    /// features; any other cfg (an `all`, a non-feature alternative, `cfg(test)` itself) is not.
    #[test]
    fn feature_gated_items_are_recorded_with_their_features() {
        let src = "#[cfg(feature = \"test-support\")]\npub fn a() {}\n\
                   #[cfg(any(test, feature = \"test-support\", feature = \"fake\"))]\nfn b() {}\n\
                   #[cfg(all(test, feature = \"x\"))]\nfn c() {}\n\
                   #[cfg(any(feature = \"x\", unix))]\nfn d() {}\n\
                   #[cfg(test)]\nfn e() {}\n\
                   #[cfg(any(test, feature = \"test-support\"))]\npub mod test_support;\n\
                   #[cfg(unix)]\nmod plain;\n";
        let f = ParsedFile::parse("x.rs", src.into(), false);
        assert_eq!(
            f.feature_spans,
            [
                (1, 2, vec!["test-support".to_string()]),
                (3, 4, vec!["test-support".to_string(), "fake".to_string()]),
                (11, 12, vec!["test-support".to_string()]),
            ]
        );
        assert_eq!(f.test_spans, [(9, 10)]);
        let feats: Vec<(&str, &[String])> = f
            .mods
            .iter()
            .map(|m| (m.name.as_str(), m.cfg_features.as_slice()))
            .collect();
        assert_eq!(
            feats,
            [
                ("test_support", &["test-support".to_string()][..]),
                ("plain", &[][..])
            ]
        );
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
