//! What a crate's own text says that is believed without a proof. Neither of the two compiled files tells it: Verus' has no private
//! function and no mark of an admitted proof, and rustc's has no private ghost function and no ghost body.

use std::collections::{BTreeSet, HashSet};

use rustc_lexer::{FrontmatterAllowed, TokenKind};

/// Any of these in the head of a function, or of the trait or impl around it, makes what it says trusted.
const TRUSTED: [&str; 5] = [
    "axiom",
    "external_body",
    "assume_specification",
    "external_fn_specification",
    "external_trait_specification",
];

/// What the files of one crate say.
#[derive(Default, Debug)]
pub struct Text {
    /// Every name in it.
    pub names: HashSet<String>,
    /// Where it admits a proof, and by which word.
    pub admits: Option<String>,
    /// Other names: `use .. as X` and `type X = ..`, with the names that X stands for.
    pub renamed: Vec<(String, HashSet<String>)>,
    pub trusted: Vec<Trusted>,
}

/// The head of a function that is believed.
#[derive(Debug)]
pub struct Trusted {
    pub who: String,
    /// Each name in its head and in those around it.
    pub names: HashSet<String>,
    /// A macro's text: what its parameters stand for is not known.
    pub of_macro: bool,
}

impl Text {
    /// Adds a file, `at` its name for a message.
    pub fn add(&mut self, at: &str, text: &str) {
        let words = words(text);
        let word = |i: usize| words.get(i).map_or("", |(_, w)| *w);
        let names = |from: usize, to: usize| -> HashSet<String> {
            let part = words[from..to.min(words.len())].iter();
            part.filter(|(is_name, _)| *is_name)
                .map(|(_, w)| (*w).to_owned())
                .collect()
        };
        self.names.extend(names(0, words.len()));
        if self.admits.is_none() {
            self.admits = (0..words.len())
                .find_map(|i| admits(&word, i))
                .map(|w| format!("{at} has `{w}`"));
        }
        // The heads of the braces that are open, and where the item that is read begins.
        let (mut around, mut from): (Vec<(usize, usize)>, usize) = (vec![], 0);
        for i in 0..words.len() {
            match word(i) {
                "{" => around.push((from, i)),
                "}" => {
                    around.pop();
                }
                ";" => {}
                "as" if words[i].0 && words.get(i + 1).is_some_and(|w| w.0) => {
                    let of = i.checked_sub(1).map_or("", word).to_owned();
                    self.renamed.push((word(i + 1).to_owned(), [of].into()));
                }
                "type" if word(i + 2) == "=" || word(i + 2) == "<" => {
                    let end = head_ends(&word, i, words.len());
                    self.renamed
                        .push((word(i + 1).to_owned(), names(i + 2, end)));
                }
                w if (w == "fn" && words.get(i + 1).is_some_and(|w| w.0 || w.1 == "$"))
                    || w == "assume_specification" =>
                {
                    let end = head_ends(&word, i, words.len());
                    let outer = around
                        .iter()
                        .filter(|(a, b)| (*a..*b).any(|k| ["impl", "trait"].contains(&word(k))));
                    let heads: Vec<(usize, usize)> = outer.copied().chain([(from, end)]).collect();
                    // A spec function without a body is an unknown value, and no claim.
                    if (from..i).any(|k| word(k) == "spec") {
                        continue;
                    }
                    let all: HashSet<String> =
                        heads.iter().flat_map(|(a, b)| names(*a, *b)).collect();
                    if let Some(why) = TRUSTED.iter().find(|t| all.contains(**t)) {
                        self.trusted.push(Trusted {
                            who: format!("`{w} {}` of {at} ({why})", word(i + 1)),
                            of_macro: heads.iter().any(|(a, b)| (*a..*b).any(|k| word(k) == "$")),
                            names: all,
                        });
                    }
                }
                _ => {}
            }
            if matches!(word(i), "{" | "}" | ";") {
                from = i + 1;
            }
        }
    }
}

/// `of` and every other name for one of them in these texts.
pub fn all_names<'a>(
    of: BTreeSet<String>,
    texts: impl Iterator<Item = &'a Text> + Clone,
) -> BTreeSet<String> {
    let mut all = of;
    loop {
        let more: Vec<String> = texts
            .clone()
            .flat_map(|t| &t.renamed)
            .filter(|(n, of)| n != "_" && !all.contains(n) && of.iter().any(|o| all.contains(o)))
            .map(|(n, _)| n.clone())
            .collect();
        if more.is_empty() {
            return all;
        }
        all.extend(more);
    }
}

/// The words of a text without comments and white space, and whether each is a name. A lifetime or a literal is none.
fn words(text: &str) -> Vec<(bool, &str)> {
    let (mut at, mut all) = (0, vec![]);
    for t in rustc_lexer::tokenize(text, FrontmatterAllowed::Yes) {
        let end = at + t.len as usize;
        match t.kind {
            TokenKind::Whitespace
            | TokenKind::LineComment { .. }
            | TokenKind::BlockComment { .. } => {}
            TokenKind::Ident => all.push((true, &text[at..end])),
            TokenKind::RawIdent => all.push((true, &text[at + 2..end])),
            _ => all.push((false, &text[at..end])),
        }
        at = end;
    }
    all
}

/// Where the head that has the word `i` ends: at the first `;` or `{` outside parentheses and brackets.
fn head_ends<'a>(word: &impl Fn(usize) -> &'a str, i: usize, count: usize) -> usize {
    let mut depth = 0usize;
    for k in i..count {
        match word(k) {
            "(" | "[" => depth += 1,
            ")" | "]" if depth == 0 => return k,
            ")" | "]" => depth -= 1,
            ";" | "{" | "}" if depth == 0 => return k,
            _ => {}
        }
    }
    count
}

/// Whether the word `i` admits a proof: a call of `admit` without an argument or of `assume`, or another name for one of them. A method
/// or a function of such a name does not.
fn admits<'a>(word: &impl Fn(usize) -> &'a str, i: usize) -> Option<&'static str> {
    let name = match word(i) {
        "admit" => "admit",
        "assume" | "assume_" => "assume",
        _ => return None,
    };
    let before = i.checked_sub(1).map_or("", word);
    let called = word(i + 1) == "(" && (name == "assume" || word(i + 2) == ")");
    let yes = word(i + 1) == "as" || (called && before != "." && before != "fn");
    yes.then_some(name)
}

#[cfg(test)]
mod tests {
    use super::{Text, all_names};

    fn read(text: &str) -> Text {
        let mut t = Text::default();
        t.add("a.rs", text);
        t
    }

    #[test]
    fn an_admitted_proof_is_found_in_the_text() {
        for text in [
            "proof fn f() { admit(); }",
            "fn f() { proof { vstd::prelude::assume(false) } }",
            "fn f() { assume /* so */ (x == 1); }",
            "use vstd::prelude::admit as later;",
            "use verus_builtin::assume_ as sure;",
        ] {
            assert!(read(text).admits.is_some(), "{text}");
        }
        for text in [
            "// admit()",
            "/* assume(false) /* admit() */ */",
            "const A: &str = \"admit()\"; const B: &str = r#\"assume(\"x\")\"#;",
            "fn admit() {} fn g(d: Desk) { d.admit() }",
            "fn g(r: Request) { admit(r); let assume = 1; }",
            "pub mod admit; use steps::admit::{a, b};",
        ] {
            assert_eq!(read(text).admits, None, "{text}");
        }
    }

    #[test]
    fn a_trusted_head_has_the_names_around_it() {
        for text in [
            "axiom fn a<T: Q>(t: T) ensures m(t);",
            "#[verifier::external_body] proof fn a<T>(t: T) where T: Q ensures ({ m(t) }) { }",
            "#[verifier(external_body)] fn a(t: &dyn Q) {}",
            "impl<T: Q> S<T> { spec fn x(self) -> int { 1 } axiom fn a(self) ensures m(self); }",
            "pub assume_specification<T: Q>[ f::<T> ](t: T) -> u64 returns 1u64;",
            "#[verifier::external_trait_specification] trait ExO<T: Q> { fn f(&self); }",
            "verus! { mod k { broadcast axiom fn a<T: k::Q>(t: T) ensures #[trigger] m(t); } }",
        ] {
            let t = read(text);
            assert!(
                t.trusted
                    .iter()
                    .any(|t| t.names.contains("Q") && !t.of_macro),
                "{text}"
            );
        }
        for text in [
            "proof fn a<T: Q>(t: T) ensures m(t) { }",
            "axiom fn a(); proof fn b<T: Q>(t: T) {}",
            "uninterp spec fn m<T: Q>(t: T) -> int;",
            "#[verifier::external_body] pub closed spec fn m<T: Q>(t: T) -> int { 1 }",
            "struct S { f: fn(u64) } impl<T: Q> S { fn b(self) {} } axiom fn a();",
            "// axiom fn a<T: Q>(t: T);",
        ] {
            let t = read(text);
            assert!(!t.trusted.iter().any(|t| t.names.contains("Q")), "{text}");
        }
        let t = read("macro_rules! m { ($t:ident) => { axiom fn a<T: $t>(t: T); } }");
        assert!(t.trusted[0].of_macro);
    }

    #[test]
    fn a_trait_is_known_by_its_other_names() {
        let t =
            read("use k::{Q as R, S}; type B<X> = Box<dyn R>; type C = S; fn f() { 1 as u64; }");
        let all = all_names(["Q".to_owned()].into(), [&t].into_iter());
        assert_eq!(all.into_iter().collect::<Vec<_>>(), ["B", "Q", "R"]);
    }
}
