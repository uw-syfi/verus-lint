//! `no_magic_literal`: a large number in code gets a name.
//!
//! An integer or float literal (Rust and Verus suffixes alike: `4096u32`, `0int`, `1nat`,
//! `1.5real`) whose absolute value is at least `min` is refused unless it sits where a bare
//! number is the clearest spelling: inside a `const` or `static` item (its type and initializer,
//! where the number gets its name), inside an attribute (`#[verifier::rlimit(20)]`), as the right
//! operand of `<<`, `>>`, `<<=` or `>>=`, as an argument of a configured method
//! (`rotate_right(18)`), or inside an invocation of a configured macro (a table whose syntax
//! already names each value). A tuple index (`x.16`) is a field name, not a number.
//!
//! The rule reads the token stream, not only parsed expressions, so literals inside other macro
//! bodies (`seq![..]`, `assert!(..)`, `verus! { .. }`) are judged, and the method, macro and shift
//! exemptions apply inside them too. A `const` written inside a `macro_rules!` body is tokens, not
//! an item, so its value is judged. A leading `-` does not change the absolute value, and a
//! negative index or a range bound such as `-16..=16` is judged like any other use. String,
//! character and byte literals are not numbers. Test code follows the instance's `tests` setting,
//! and `overridable = true` honors a `// verus-lint: allow(<id>): <reason>` line, as for every
//! rule. Each file is checked in one pass over its tokens and its sorted, merged exempt spans.
//!
//! * `min`: smallest absolute value judged (default 16).
//! * `methods`: methods whose arguments are exempt (`rotate_left`, `rotate_right`).
//! * `exempt_macros`: macros whose bodies are exempt (last path segment, without `!`).
//!
//! ```toml
//! [ast.rules.magic-numbers]
//! kind = "no_magic_literal"
//! min = 16
//! methods = ["rotate_left", "rotate_right"]
//! exempt_macros = ["bind_kernel", "kernel_signature"]
//! ```

use crate::diag::Diagnostic;
use crate::names::{NameKind, NameParam};
use crate::parse::{ExemptReason, ParsedFile, Tok, TokKind};
use crate::registry::{AstRule, params};
use crate::workspace::WorkspaceCtx;
use anyhow::Result;
use serde::Deserialize;

/// Rule id.
pub const ID: &str = "no_magic_literal";
/// One-line summary.
pub const SUMMARY: &str = "numeric literals at or above `min` outside const/static items, attributes, shift amounts and configured methods and macros";
/// The parameters that hold names of the workspace.
pub const NAMES: &[NameParam] = &[
    NameParam::new("methods", NameKind::Words),
    NameParam::new("exempt_macros", NameKind::Words),
];

/// The default `min`: one past the largest single hexadecimal digit.
const DEFAULT_MIN: u64 = 16;

const fn default_min() -> u64 {
    DEFAULT_MIN
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Params {
    #[serde(default = "default_min")]
    min: u64,
    #[serde(default)]
    methods: Vec<String>,
    #[serde(default)]
    exempt_macros: Vec<String>,
}

struct Rule {
    p: Params,
}

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    Ok(Box::new(Rule { p: params(ID, t)? }))
}

/// Integer type suffixes, Rust's and Verus's (`0int`, `1nat`).
const INT_SUFFIXES: [&str; 14] = [
    "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize", "int",
    "nat",
];

/// Float type suffixes, Rust's and Verus's (`1.5real`).
const FLOAT_SUFFIXES: [&str; 5] = ["f16", "f32", "f64", "f128", "real"];

/// The absolute value of a numeric literal.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Magnitude {
    /// An integer; `None` when it does not fit in `u128`.
    Int(Option<u128>),
    /// A float.
    Float(f64),
}

impl Magnitude {
    /// Is the value at least `min`?
    fn at_least(self, min: u64) -> bool {
        match self {
            Self::Int(v) => v.is_none_or(|v| v >= u128::from(min)),
            #[allow(
                clippy::cast_precision_loss,
                reason = "a threshold compared with a float literal's value"
            )]
            Self::Float(v) => v >= min as f64,
        }
    }
}

/// An integer's digits in `radix`: its value, `Int(None)` past `u128`, `None` when they do not
/// spell a number.
fn int(digits: &str, radix: u32) -> Option<Magnitude> {
    match u128::from_str_radix(digits, radix) {
        Ok(v) => Some(Magnitude::Int(Some(v))),
        Err(e) if *e.kind() == std::num::IntErrorKind::PosOverflow => Some(Magnitude::Int(None)),
        Err(_) => None,
    }
}

/// The absolute value of numeric literal spelling `text` (`4_096u32`, `0x1F`, `0int`,
/// `1.5e3f64`, `100.0real`), or `None` when the literal is not a number (a string, a character, a
/// byte) or its digits do not spell one.
fn magnitude(text: &str) -> Option<Magnitude> {
    if !text.starts_with(|c: char| c.is_ascii_digit()) {
        return None;
    }
    let t: String = text.chars().filter(|&c| c != '_').collect();
    let radix = match t.get(..2) {
        Some("0x") => 16,
        Some("0o") => 8,
        Some("0b") => 2,
        _ => 10,
    };
    if radix != 10 {
        // Only whole integer suffixes are cut: `0x1f32` is the hexadecimal number 0x1f32.
        let body = &t[2..];
        let digits = INT_SUFFIXES
            .iter()
            .find_map(|s| body.strip_suffix(s))
            .unwrap_or(body);
        return int(digits, radix);
    }
    if let Some(body) = FLOAT_SUFFIXES.iter().find_map(|s| t.strip_suffix(s)) {
        return body.parse::<f64>().ok().map(|v| Magnitude::Float(v.abs()));
    }
    let body = INT_SUFFIXES
        .iter()
        .find_map(|s| t.strip_suffix(s))
        .unwrap_or(&t);
    if body.contains(['.', 'e', 'E']) {
        return body.parse::<f64>().ok().map(|v| Magnitude::Float(v.abs()));
    }
    int(body, radix)
}

/// Is token `i` the operand right after a shift operator (`<<`, `>>`, `<<=`, `>>=`)? This
/// catches shifts inside macro bodies, which have no parsed expression. The operator's characters
/// are joined: `A<A<u8>> = 4096` is a type and an assignment, not `>>=`.
fn after_shift(tokens: &[Tok], i: usize) -> bool {
    let joint = |t: &Tok| matches!(t.kind, TokKind::Punct { joint: true });
    let angle_pair = |a: usize| {
        let (x, y) = (&tokens[a], &tokens[a + 1]);
        joint(x)
            && (x.text == "<" || x.text == ">")
            && y.text == x.text
            && matches!(y.kind, TokKind::Punct { .. })
    };
    if i >= 2 && angle_pair(i - 2) && !joint(&tokens[i - 1]) {
        return true;
    }
    i >= 3 && tokens[i - 1].is_punct("=") && joint(&tokens[i - 2]) && angle_pair(i - 3)
}

/// Is token `i` a standalone `.` (a field or method access), not part of a `..` or `..=`?
fn lone_dot(tokens: &[Tok], i: usize) -> bool {
    let joint_dot = |t: &Tok| t.is_punct(".") && matches!(t.kind, TokKind::Punct { joint: true });
    tokens[i].is_punct(".") && !joint_dot(&tokens[i]) && !(i >= 1 && joint_dot(&tokens[i - 1]))
}

/// Is token `i` a tuple index (`x.16`, `x.16.0`): right after a standalone `.`, not the `..` of
/// a range?
fn tuple_index(tokens: &[Tok], i: usize) -> bool {
    i >= 2 && lone_dot(tokens, i - 1)
}

/// For each opening delimiter token, the index of its closing token.
fn matching_closes(tokens: &[Tok]) -> Vec<Option<usize>> {
    let mut close = vec![None; tokens.len()];
    let mut open = Vec::new();
    for (i, t) in tokens.iter().enumerate() {
        match t.kind {
            TokKind::Open => open.push(i),
            TokKind::Close => {
                if let Some(o) = open.pop() {
                    close[o] = Some(i);
                }
            }
            _ => {}
        }
    }
    close
}

impl Rule {
    /// The spans in which this instance exempts literals, sorted and merged into disjoint ranges:
    /// the parsed exempt spans whose reason this instance accepts, plus configured method calls
    /// and macro invocations found in the token stream (inside unparsed macro bodies too).
    fn active_spans(&self, f: &ParsedFile) -> Vec<((u32, u32), (u32, u32))> {
        let mut spans: Vec<_> = f
            .literal_exempt
            .iter()
            .filter(|s| match &s.why {
                ExemptReason::ConstItem
                | ExemptReason::StaticItem
                | ExemptReason::Attribute
                | ExemptReason::ShiftOperand => true,
                ExemptReason::MethodArgs(m) => self.p.methods.contains(m),
                ExemptReason::MacroBody(m) => self.p.exempt_macros.contains(m),
            })
            .map(|s| (s.from, s.to))
            .collect();
        if !self.p.methods.is_empty() || !self.p.exempt_macros.is_empty() {
            let t = &f.tokens;
            let close = matching_closes(t);
            for i in 0..t.len().saturating_sub(2) {
                let call = lone_dot(t, i)
                    && self.p.methods.iter().any(|m| t[i + 1].is_ident(m))
                    && t[i + 2].is_punct("(");
                let mac = t[i].kind == TokKind::Ident
                    && self.p.exempt_macros.iter().any(|m| t[i].is_ident(m))
                    && t[i + 1].is_punct("!")
                    && t[i + 2].kind == TokKind::Open;
                if (call || mac)
                    && let Some(c) = close[i + 2]
                {
                    spans.push(((t[i + 2].line, t[i + 2].col), (t[c].line, t[c].col)));
                }
            }
        }
        spans.sort_unstable();
        let mut merged: Vec<((u32, u32), (u32, u32))> = Vec::with_capacity(spans.len());
        for (from, to) in spans {
            match merged.last_mut() {
                Some(last) if from <= last.1 => last.1 = last.1.max(to),
                _ => merged.push((from, to)),
            }
        }
        merged
    }
}

impl AstRule for Rule {
    fn id(&self) -> &'static str {
        ID
    }

    fn check_file(&self, f: &ParsedFile, _: &WorkspaceCtx<'_>, out: &mut Vec<Diagnostic>) {
        let spans = self.active_spans(f);
        // Tokens come in source order and the spans are disjoint and sorted: one sweep.
        let mut next = 0;
        for (i, t) in f.tokens.iter().enumerate() {
            if t.kind != TokKind::Literal {
                continue;
            }
            let Some(v) = magnitude(&t.text) else {
                continue;
            };
            let at = (t.line, t.col);
            while next < spans.len() && spans[next].1 < at {
                next += 1;
            }
            let exempt = next < spans.len() && spans[next].0 <= at;
            if !v.at_least(self.p.min)
                || exempt
                || after_shift(&f.tokens, i)
                || tuple_index(&f.tokens, i)
            {
                continue;
            }
            out.push(
                Diagnostic::at(&f.path, t.line, t.col, format!("magic number `{}`", t.text)).help(
                    "name it: a documented `const` (or the type's own constant, such as `u32::MAX`) says what the value means",
                ),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    /// No finding.
    const NONE: [u32; 0] = [];

    use super::Magnitude::{Float, Int};
    use super::magnitude;
    use crate::check_snippet;
    use std::fmt::Write as _;

    fn lits(instance: &str, src: &str) -> Vec<(u32, u32)> {
        check_snippet("no_magic_literal", instance, &[("lib/a/src/lib.rs", src)])
            .unwrap()
            .iter()
            .map(|d| (d.line, d.col))
            .collect()
    }

    fn lines(instance: &str, src: &str) -> Vec<u32> {
        lits(instance, src).into_iter().map(|(l, _)| l).collect()
    }

    #[test]
    fn literal_spellings() {
        assert_eq!(magnitude("16"), Some(Int(Some(16))));
        assert_eq!(magnitude("4_096u32"), Some(Int(Some(4096))));
        assert_eq!(magnitude("0x1F"), Some(Int(Some(31))));
        assert_eq!(magnitude("0xFFu8"), Some(Int(Some(255))));
        assert_eq!(magnitude("0b1_0000"), Some(Int(Some(16))));
        assert_eq!(magnitude("0o20"), Some(Int(Some(16))));
        assert_eq!(magnitude("1.5e3f64"), Some(Float(1500.0)));
        assert_eq!(magnitude("2.5"), Some(Float(2.5)));
        assert_eq!(magnitude("1e400"), Some(Float(f64::INFINITY)));
        assert_eq!(
            magnitude("340282366920938463463374607431768211456"),
            Some(Int(None))
        );
        assert_eq!(magnitude("\"4096\""), None);
        assert_eq!(magnitude("'a'"), None);
        assert_eq!(magnitude("b'H'"), None);
        assert_eq!(magnitude("b\"HTTP\""), None);
    }

    #[test]
    fn verus_and_float_suffixes() {
        assert_eq!(magnitude("0int"), Some(Int(Some(0))));
        assert_eq!(magnitude("1nat"), Some(Int(Some(1))));
        assert_eq!(magnitude("0x1nat"), Some(Int(Some(1))));
        assert_eq!(magnitude("0xFFu8"), Some(Int(Some(255))));
        assert_eq!(magnitude("0x1f32"), Some(Int(Some(0x1f32))));
        assert_eq!(magnitude("100.0real"), Some(Float(100.0)));
        assert_eq!(magnitude("0f16"), Some(Float(0.0)));
        assert_eq!(magnitude("16f128"), Some(Float(16.0)));
        // Digits that spell no number are skipped, not taken as an overflow.
        assert_eq!(magnitude("0b2"), None);
        let src = "verus! {\n    spec fn z() -> int { 0int + 1nat + 15int }\n    spec fn w() -> int { 4096int }\n}\n";
        assert_eq!(lines("", src), [3]);
    }

    #[test]
    fn tuple_indices_are_not_numbers() {
        let src = "fn f(x: ((u8, u8),), y: [u8; 4]) -> u8 {\n    x.16.0 + x.17 + y[..16].len() as u8\n}\n";
        assert_eq!(lits("", src), [(2, 25)]);
    }

    #[test]
    fn a_type_closing_before_an_assignment_is_not_a_shift() {
        let src = "fn f() {\n    let a: Vec<Vec<u8>>= vec![];\n    let b: Option<Option<u32>> = Some(Some(4096));\n}\n";
        assert_eq!(lines("", src), [3]);
        assert_eq!(
            lines("", "fn f(mut x: u64) { x >>= 4096; }\n"),
            Vec::<u32>::new()
        );
        assert_eq!(
            lines(
                "",
                "fn f() -> u64 { let _: Vec<Vec<u8>> = vec![]; 0 }\nconst X: [u8; 2] = [0; 2];\nstatic Y: Option<Option<u8>> = None;\nfn g() { let _: Option<Option<u64>> = Some(Some(4096)); }\n"
            ),
            [4]
        );
        // `>>` closing a type, then a separate `=`: an assignment, so the literal is judged.
        assert_eq!(
            lines(
                "",
                "type A<T> = u64;\nfn f() {\n    let _: A<A<u8>> = 4096;\n}\n"
            ),
            [3]
        );
    }

    #[test]
    fn a_range_is_not_a_method_call() {
        let src = "fn f(a: u32) {\n    let _ = a..rotate_right(18);\n    let _ = a.rotate_right(18);\n}\n";
        assert_eq!(lines(r#"methods = ["rotate_right"]"#, src), [2]);
    }

    #[test]
    fn exemptions_apply_inside_unparsed_macro_bodies() {
        let inst = r#"methods = ["rotate_right"]
exempt_macros = ["bind_kernel"]"#;
        let src = "fn f(x: u32) {\n    assert_eq!(x.rotate_right(18), 0);\n    assert!(bind_kernel!(n == 4608));\n    assert_eq!(x, 4096);\n}\n";
        assert_eq!(lines(inst, src), [4]);
    }

    #[test]
    fn interleaved_spans_and_literals_sweep_in_order() {
        // Exempt and judged literals alternate across many spans: the one-pass sweep must keep
        // its place in both lists.
        let mut src = String::new();
        for i in 0..300 {
            writeln!(
                src,
                "/// Value {i}.\nconst C{i}: u64 = {};\nfn f{i}(x: u64) -> u64 {{ x.rotate_right(20) + {} }}",
                1000 + i,
                1000 + i
            )
            .unwrap();
        }
        let got = lines(r#"methods = ["rotate_right"]"#, &src);
        assert_eq!(got, (0..300).map(|i| 3 * i + 3).collect::<Vec<u32>>());
    }

    #[test]
    fn bare_literal_is_refused() {
        let src = "fn f(x: u64) -> u64 {\n    x * 4096 + 15 + 16\n}\n";
        assert_eq!(lits("", src), [(2, 9), (2, 21)]);
    }

    #[test]
    fn min_is_configurable() {
        assert_eq!(lines("min = 4096", "fn f() -> u64 { 4095 + 4096 }\n"), [1]);
    }

    #[test]
    fn floats_and_suffixes_are_judged() {
        assert_eq!(
            lines(
                "",
                "fn f() -> f64 { 0.5 + 16.0 + 1e3 }\nfn g() -> u8 { 0xFFu8 }\n"
            ),
            [1, 1, 2]
        );
    }

    #[test]
    fn const_and_static_items_are_exempt() {
        let src = "const PAGE: usize = 4096;\nstatic TABLE: [u8; 32] = [0; 32];\n\
                   struct S;\nimpl S {\n    const W: u32 = 64;\n}\ntrait T {\n    const D: u32 = 100;\n}\n\
                   verus! {\n    spec const K: nat = 1000;\n}\n";
        assert_eq!(lines("", src), NONE);
    }

    #[test]
    fn array_length_outside_a_const_is_judged() {
        assert_eq!(lines("", "fn f() -> [u8; 32] {\n    [0; 32]\n}\n"), [1, 2]);
    }

    #[test]
    fn attributes_are_exempt() {
        assert_eq!(
            lines(
                "",
                "#[verifier::rlimit(20)]\n#[repr(align(64))]\nfn f() {}\n"
            ),
            NONE
        );
    }

    #[test]
    fn shift_amounts_are_exempt() {
        let src = "fn f(mut x: u64) -> u64 {\n    x <<= 20;\n    x >>= 32;\n    (x << 48) | (x >> (64 - 1))\n}\n";
        assert_eq!(lines("", src), NONE);
    }

    #[test]
    fn shifted_literal_is_judged() {
        assert_eq!(lines("", "fn f(n: u32) -> u64 { 4096 << n }\n"), [1]);
    }

    #[test]
    fn configured_methods_are_exempt() {
        let src = "fn f(x: u32) -> u32 {\n    x.rotate_right(18) ^ x.wrapping_mul(31)\n}\n";
        assert_eq!(lines("", src), [2, 2]);
        assert_eq!(lines(r#"methods = ["rotate_right"]"#, src), [2]);
    }

    #[test]
    fn configured_macros_are_exempt_and_others_judged() {
        let src = "fn f() {\n    bind_kernel!(n == 4608, rows [1, 4096]);\n    let s = seq![72, 84, 84, 80];\n}\n";
        assert_eq!(
            lines(r#"exempt_macros = ["bind_kernel"]"#, src),
            [3, 3, 3, 3]
        );
        assert_eq!(lines("", src).len(), 6);
    }

    #[test]
    fn shift_inside_a_macro_body_is_exempt() {
        assert_eq!(lines("", "fn f(x: u64) { assert!(x >> 32 == 0); }\n"), NONE);
    }

    #[test]
    fn negative_values_are_judged() {
        let src = "fn f(a: &[i32], i: i64) -> bool {\n    a[-16] == 0 && (-16..=16).contains(&i) && i != -15\n}\n";
        assert_eq!(lits("", src), [(2, 8), (2, 22), (2, 27)]);
    }

    #[test]
    fn strings_chars_and_bytes_are_not_numbers() {
        assert_eq!(
            lines(
                "",
                "fn f() -> (&'static str, char, u8, &'static [u8]) { (\"4096\", 'x', b'H', b\"HTTP\") }\n"
            ),
            NONE
        );
    }

    #[test]
    fn verus_bodies_are_judged() {
        assert_eq!(
            lines("", "verus! {\n    spec fn page() -> nat { 4096 }\n}\n"),
            [2]
        );
    }

    #[test]
    fn cfg_test_associated_types_are_not_judged() {
        let src = "trait V {\n    #[cfg(test)]\n    type A: Bound<[u8; 64]>;\n}\nstruct S;\nimpl V for S {\n    #[cfg(test)]\n    type A = [u8; 64];\n}\n";
        assert_eq!(lines("", src), NONE, "{:?}", lines("", src));
        assert_eq!(lines("tests = true", src), [3, 8]);
    }

    #[test]
    fn cfg_test_items_of_every_kind_are_not_judged() {
        let src = "#[cfg(test)]\nstruct S([u8; 64]);\n#[cfg(test)]\nenum E { A = 100 }\n#[cfg(test)]\ntype T = [u8; 32];\n\
                   #[cfg(test)]\ntrait Tr { fn f() -> u64 { 4096 } }\ntrait U {\n    #[cfg(test)]\n    fn g() -> u64 { 4096 }\n}\n\
                   #[cfg(test)]\nverus! {\n    spec fn h() -> nat { 4096 }\n}\n#[cfg(test)]\nmacro_rules! m { () => { 4096 } }\n";
        assert_eq!(lines("", src), NONE, "{:?}", lines("", src));
        assert_eq!(lines("tests = true", src).len(), 7);
    }

    #[test]
    fn test_code_is_not_judged() {
        let src = "#[cfg(test)]\nmod tests {\n    fn t() -> u64 { 4096 }\n}\n";
        assert_eq!(lines("", src), NONE);
        assert_eq!(lines("tests = true", src), [3]);
    }

    #[test]
    fn allow_with_a_reason_suppresses_when_overridable() {
        let src = "fn f() -> u64 {\n    // verus-lint: allow(no_magic_literal): HTTP status code\n    404\n}\n\
                   fn g() -> u64 {\n    // verus-lint: allow(no_magic_literal):\n    500\n}\n";
        assert_eq!(lines("", src), [3, 7]);
        let d = check_snippet(
            "no_magic_literal",
            "overridable = true",
            &[("lib/a/src/lib.rs", src)],
        )
        .unwrap();
        assert_eq!(d.iter().map(|d| d.line).collect::<Vec<_>>(), [7], "{d:#?}");
        assert!(d[0].message.contains("gives no reason"), "{d:#?}");
    }

    #[test]
    fn bad_params_are_errors() {
        let src = [("lib/a/src/lib.rs", "")];
        assert!(check_snippet("no_magic_literal", "min = -1", &src).is_err());
        assert!(check_snippet("no_magic_literal", "max = 3", &src).is_err());
    }
}
