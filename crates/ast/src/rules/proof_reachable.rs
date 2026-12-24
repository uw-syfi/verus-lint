//! `proof_reachable`: every proof function in the judged files is reached from a root (the top
//! theorem) through calls, so no lemma is dead weight that a proof effort keeps alive by hand.
//!
//! A lemma nothing reachable calls costs review and solver time and can mislead a reader into
//! thinking a fact is used. This rule finds such lemmas. It shares the call graph of rule
//! `planted_controls_reached` (see the end of that module's text for how a mention resolves here),
//! with these differences:
//!
//! * **Roots** (`roots`, required): globs matching a function's name (`compose_simt`), or a
//!   function of one file, `path.rs::f` or `path.rs::Type::f`. Nothing else is a root: not `main`,
//!   an `extern` function or a trait method a dependency calls. A root that names no function
//!   outside tests is a finding, so renaming the theorem cannot leave the rule judging nothing.
//! * **Edges.** Every shipped function calls, whatever its mode, and ghost code counts: the
//!   clauses (`requires`, `ensures`, `decreases .. via`), `proof { }` blocks, `assert .. by { }`,
//!   `Ghost(..)`, `Tracked(..)`, a function's attributes (`when_used_as_spec`, `via_fn`), and a
//!   `broadcast use` item (inside a function: that function's; outside every function: any
//!   reached function of its file brings it in). A `broadcast group NAME { .. }` or
//!   `macro_rules! NAME { .. }` outside every function is reached when a reached function
//!   mentions `NAME`; its own mentions are then followed. No other code outside every function
//!   (a `const`, a `static`, an attribute) reaches anything.
//! * **Judged**: a `proof fn`, `axiom fn` or `broadcast proof fn` in the instance's files (its
//!   `include`/`exclude`) outside test and planted code that no root reaches. A method of a trait
//!   impl is not judged: it is its trait's obligation, and the trait's own method is judged.
//! * `witnesses`: `[{ root, files }]`, required non-vacuity witnesses (with `witness_config`, the
//!   TOML files or directories holding the `require_witness` rule instances). A proof function in a
//!   witness's own `files` (globs) that the witness `root` reaches builds the witness's toy and is
//!   not a finding. One outside those files that only a witness reaches stays a finding, "reached
//!   only from witness `root`": the witness shows the premises can hold, not that the theorem uses
//!   the lemma. Each witness root must name a function that is the `witness` of a
//!   `require_witness` instance in `witness_config`; otherwise that is a finding.
//! * `premise_intros` (default false; needs `witnesses`): the derived premise-intro category. The
//!   premises are the `premises` of the `require_witness` instances whose `witness` is a witness
//!   root, closed under top-level conjuncts (a premise's body split at top-level `&&&`/`&&`; each
//!   piece that is exactly one call to a spec function with a body is a premise too). A listed
//!   premise that names no spec function with a body is a finding. A proof function introduces
//!   premise `P` when its `ensures` is `P(params)` or `A ==> P(params)` with `P` defined in its own
//!   file, the arguments exactly its parameters (bare, all, in order; a turbofish, when written,
//!   exactly its type parameters) and `A` naming no premise (that would be an elimination). An
//!   intro that no root reaches, that a witness reaches, and whose every caller a witness reaches
//!   is accepted: it is printed at warning level with its premise and is never a finding (an
//!   `allow` entry for it is stale). An intro a root reaches is a finding: the theorem assumes its
//!   premises and never constructs one.
//! * `allow`: `[{ file, item, reason }]`, the per-function baseline, as in
//!   `planted_controls_reached`: an entry that keeps out no finding is itself a finding, so an
//!   entry goes once its lemma is reached or deleted. `sites` is not a parameter here.
//!
//! **Limits.** Resolution is by name and coarse path and errs toward reached, so it misses some
//! dead lemmas: a reached function's `.lemma(..)` reaches every method `lemma`; `T::lemma` for a
//! type parameter `T` reaches every function `lemma`; a module-level `broadcast use` is credited
//! to any reached function of its file; a group's members are reached when any reached function
//! names the group. It can report a used lemma only when the use is in code the parser cannot see
//! (names a macro assembles, `paste!`; a file brought in by `include!`) or Verus calls it unnamed
//! (no such proof function is known); list such a lemma in `allow`.
//!
//! ```toml
//! [ast.rules.proof-reachable]
//! kind = "proof_reachable"
//! include = ["engines/clean/{boot,runner,session,serve}/src/**"]
//! roots = ["engines/clean/serve/src/theorem/compose.rs::compose_simt"]
//! allow = [{ file = "engines/clean/boot/src/x.rs", item = "lemma_old", reason = "baseline" }]
//! ```

use crate::registry::AstRule;
use crate::rules::planted_controls_reached::{Mode, PROOF_ID, build};
use anyhow::Result;

/// Rule id.
pub const ID: &str = PROOF_ID;
/// One-line summary.
pub const SUMMARY: &str = "every proof function in the judged files is reached from a root (the top theorem) through calls";

/// Build the rule.
///
/// # Errors
/// Unknown or malformed parameters, an empty `roots`, `sites` given, a bad `test_callers` glob, or
/// an `allow` entry without a reason.
pub fn factory(t: &toml::Table) -> Result<Box<dyn AstRule>> {
    build(ID, t, Mode::Proof)
}

#[cfg(test)]
mod tests {
    use crate::check_snippet;

    const THM: &str = "serve/src/theorem.rs";
    const LIB: &str = "boot/src/lemmas.rs";
    const CFG: &str = "roots = [\"top_theorem\"]\ninclude = [\"boot/**\", \"serve/**\"]\n";

    fn run(files: &[(&str, &str)], cfg: &str) -> Vec<String> {
        check_snippet("proof_reachable", cfg, files)
            .unwrap()
            .into_iter()
            .map(|d| format!("{}:{}: {}", d.file.unwrap_or_default(), d.line, d.message))
            .collect()
    }

    fn v(body: &str) -> String {
        format!("verus! {{\n{body}\n}}\n")
    }

    /// A file that imports the lemmas file (a bare call resolves through the file's imports).
    fn t(body: &str) -> String {
        format!("use boot::lemmas::*;\n{}", v(body))
    }

    #[test]
    fn an_uncalled_lemma_is_refused_and_a_called_one_passes() {
        let thm = t("pub proof fn top_theorem() { lemma_used(); }");
        let lib = v("pub proof fn lemma_used() {}\npub proof fn lemma_dead() {}");
        let d = run(&[(THM, &thm), (LIB, &lib)], CFG);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].starts_with("boot/src/lemmas.rs:3: ")
                && d[0].contains("::lemma_dead: proof function is reached from no root (`top_theorem`): nothing calls it"),
            "{d:#?}"
        );
    }

    #[test]
    fn ghost_code_of_an_exec_root_and_its_exec_callees_counts() {
        // The root is an exec function: its clauses, proof blocks and callees reach lemmas.
        let thm = t(
            "pub fn top_theorem(x: u64) -> (r: u64)\n    ensures r == x,\n{\n    proof { lemma_a(); }\n    \
                     assert(true) by { lemma_b(); }\n    helper(x)\n}\n\
                     fn helper(x: u64) -> (r: u64) requires lemma_c_spec(x), ensures r == x { proof { lemma_c(); } x }",
        );
        let lib = v(
            "pub proof fn lemma_a() {}\npub proof fn lemma_b() {}\npub proof fn lemma_c() {}\n\
                     pub open spec fn lemma_c_spec(x: u64) -> bool { true }\npub proof fn lemma_d() {}",
        );
        let d = run(&[(THM, &thm), (LIB, &lib)], CFG);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].contains("::lemma_d: "), "{d:#?}");
    }

    #[test]
    fn a_chain_through_an_unreached_function_is_refused() {
        let thm = t("pub proof fn top_theorem() {}");
        let lib = v("pub proof fn lemma_head() { lemma_tail(); }\npub proof fn lemma_tail() {}");
        let d = run(&[(THM, &thm), (LIB, &lib)], CFG);
        assert_eq!(d.len(), 2, "{d:#?}");
        assert!(
            d[1].contains("::lemma_tail: ")
                && d[1].contains("its callers run only from `lemma_head`")
                && d[1].contains("which no root reaches"),
            "{d:#?}"
        );
    }

    #[test]
    fn test_code_and_planted_code_do_not_reach() {
        let thm = t(
            "pub proof fn top_theorem() {}\n#[cfg(test)]\nproof fn t() { lemma_x(); }\n\
                     #[cfg(feature = \"mut-x\")]\nproof fn p() { lemma_y(); }",
        );
        let lib = v("pub proof fn lemma_x() {}\npub proof fn lemma_y() {}");
        let d = run(&[(THM, &thm), (LIB, &lib)], CFG);
        assert_eq!(d.len(), 2, "{d:#?}");
        assert!(
            d[0].contains("::lemma_x: ") && d[0].contains("only test code calls it"),
            "{d:#?}"
        );
        assert!(
            d[1].contains("::lemma_y: ") && d[1].contains("nothing calls it"),
            "{d:#?}"
        );
        // A test file's lemma is not judged, and a planted one is not either.
        let test_lemma = t("pub proof fn top_theorem() {}\n#[cfg(test)]\nproof fn lemma_t() {}");
        assert_eq!(run(&[(THM, &test_lemma)], CFG), Vec::<String>::new());
    }

    #[test]
    fn broadcast_use_groups_and_macros_reach_only_when_used() {
        let thm = t("pub proof fn top_theorem() { broadcast use group_used; uses!(); }");
        let lib = v(
            "pub broadcast proof fn lemma_g1() {}\npub broadcast proof fn lemma_g2() {}\n\
                     pub broadcast group group_used { lemma_g1 }\npub broadcast group group_unused { lemma_g2 }\n\
                     macro_rules! uses { () => { lemma_m() } }\nmacro_rules! unused { () => { lemma_n() } }\n\
                     pub proof fn lemma_m() {}\npub proof fn lemma_n() {}",
        );
        let d = run(&[(THM, &thm), (LIB, &lib)], CFG);
        assert_eq!(d.len(), 2, "{d:#?}");
        assert!(
            d[0].contains("::lemma_g2: ") && d[1].contains("::lemma_n: "),
            "{d:#?}"
        );
        // A module-level `broadcast use` reaches through any reached function of its file.
        let thm = t("broadcast use lemma_g1;\npub proof fn top_theorem() {}");
        let lib = v("pub broadcast proof fn lemma_g1() {}");
        assert_eq!(run(&[(THM, &thm), (LIB, &lib)], CFG), Vec::<String>::new());
        // ... and through nothing when no function of its file is reached.
        let other = t("broadcast use lemma_g1;\npub proof fn unreached() {}");
        let thm = t("pub proof fn top_theorem() {}");
        let d = run(
            &[(THM, &thm), ("boot/src/other.rs", &other), (LIB, &lib)],
            CFG,
        );
        assert!(d.iter().any(|x| x.contains("::lemma_g1: ")), "{d:#?}");
    }

    #[test]
    fn a_const_or_static_outside_functions_reaches_nothing() {
        let thm = t("pub proof fn top_theorem() {}\npub const K: u64 = { let _ = lemma_k; 0 };");
        let lib = v("pub proof fn lemma_k() {}");
        let d = run(&[(THM, &thm), (LIB, &lib)], CFG);
        assert!(d.len() == 1 && d[0].contains("::lemma_k: "), "{d:#?}");
    }

    #[test]
    fn trait_impl_methods_are_the_traits_and_generic_calls_reach_by_name() {
        let thm = t("pub proof fn top_theorem<T: Laws>() { T::lemma_law(); }");
        let lib = v(
            "pub trait Laws {\n    proof fn lemma_law();\n\n    proof fn lemma_unused();\n}\n\n\
                     pub struct S;\n\nimpl Laws for S {\n    proof fn lemma_law() {\n    }\n\n    \
                     proof fn lemma_unused() {\n    }\n}",
        );
        let d = run(&[(THM, &thm), (LIB, &lib)], CFG);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(d[0].contains("::Laws::lemma_unused: "), "{d:#?}");
    }

    #[test]
    fn roots_name_a_function_and_only_included_files_are_judged() {
        let thm = t("pub proof fn top_theorem() {}");
        let lib = v("pub proof fn lemma_dead() {}");
        // A root by file and name.
        let cfg = "roots = [\"serve/src/theorem.rs::top_theorem\"]\ninclude = [\"boot/**\"]\n";
        let d = run(&[(THM, &thm), (LIB, &lib)], cfg);
        assert!(d.len() == 1 && d[0].contains("::lemma_dead: "), "{d:#?}");
        // A file outside `include` is not judged (the theorem's own file here).
        let thm2 = t("pub proof fn top_theorem() {}\npub proof fn lemma_outside() {}");
        let d = run(&[(THM, &thm2)], cfg);
        assert_eq!(d, Vec::<String>::new());
        // A root that names nothing is a finding.
        let cfg = "roots = [\"gone_theorem\"]\ninclude = [\"boot/**\"]\n";
        let d = run(&[(THM, &thm)], cfg);
        assert!(
            d.iter()
                .any(|x| x.contains("root `gone_theorem` names no function outside tests")),
            "{d:#?}"
        );
    }

    #[test]
    fn allow_keeps_one_out_and_a_stale_entry_is_a_finding() {
        let thm = t("pub proof fn top_theorem() { lemma_used(); }");
        let lib = v("pub proof fn lemma_used() {}\npub proof fn lemma_dead() {}");
        let cfg = format!(
            "{CFG}allow = [{{ file = \"{LIB}\", item = \"lemma_dead\", reason = \"baseline\" }}, \
             {{ file = \"{LIB}\", item = \"lemma_used\", reason = \"stale\" }}]\n"
        );
        let d = run(&[(THM, &thm), (LIB, &lib)], &cfg);
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].contains("allow entry `lemma_used` keeps out no finding"),
            "{d:#?}"
        );
    }

    const WCFG: &str = "[ast.rules.w]\nkind = \"require_witness\"\ntheorem = \"top_theorem\"\nwitness = \"toy_witness\"\n";
    const WIT: &str = "serve/src/witness.rs";

    fn wcfg(root: &str) -> String {
        format!(
            "{CFG}witness_config = [\"lint.d\"]\nwitnesses = [{{ root = \"{root}\", files = [\"serve/src/witness.rs\"] }}]\n"
        )
    }

    #[test]
    fn a_witness_reaches_its_own_files_lemmas_but_no_other() {
        let thm = t("pub proof fn top_theorem() {}");
        let wit = t(
            "pub proof fn toy_witness() { lemma_toy(); lemma_used_by_toy(); }\nproof fn lemma_toy() {}",
        );
        let lib = v("pub proof fn lemma_used_by_toy() {}");
        let files = [
            (THM, thm.as_str()),
            (WIT, wit.as_str()),
            (LIB, lib.as_str()),
            ("lint.d/w.toml", WCFG),
        ];
        let d = run(&files, &wcfg("toy_witness"));
        // lemma_toy (the witness's own file) is exempt; lemma_used_by_toy is not.
        assert_eq!(d.len(), 1, "{d:#?}");
        assert!(
            d[0].contains("::lemma_used_by_toy: ")
                && d[0].contains("reached only from witness `toy_witness`"),
            "{d:#?}"
        );
        // Without the key, both are findings.
        let d = run(&files, CFG);
        assert!(d.iter().any(|x| x.contains("::lemma_toy: ")), "{d:#?}");
    }

    #[test]
    fn a_witness_root_must_be_a_required_witness() {
        let thm = t("pub proof fn top_theorem() {}");
        let wit = t("pub proof fn other_toy() { lemma_toy(); }\nproof fn lemma_toy() {}");
        let files = [
            (THM, thm.as_str()),
            (WIT, wit.as_str()),
            ("lint.d/w.toml", WCFG),
        ];
        let d = run(&files, &wcfg("other_toy"));
        assert!(
            d.iter().any(|x| x.contains(
                "witness root `other_toy` is the `witness` of no `require_witness` rule"
            )),
            "{d:#?}"
        );
        let d = run(&files, &wcfg("gone_toy"));
        assert!(
            d.iter()
                .any(|x| x.contains("witness root `gone_toy` names no function")),
            "{d:#?}"
        );
    }

    /// The premise registry's spec functions and their lemmas, one file (an intro sits with its premise).
    const PREMISES: &str = "pub closed spec fn served(a: nat, b: nat) -> bool {\n    &&& part_a(a)\n    &&& gen_part::<nat>(b)\n}\n\
        pub closed spec fn part_a(a: nat) -> bool { a > 0 }\n\
        pub closed spec fn gen_part<T>(b: nat) -> bool { b > 0 }\n\
        pub open spec fn other(a: nat) -> bool { a > 1 }\n\
        pub proof fn lemma_served_intro(a: nat, b: nat)\n    ensures\n        part_a(a) && gen_part::<nat>(b) ==> served(a, b),\n{\n}\n\
        pub proof fn lemma_part_a_intro(a: nat)\n    ensures\n        a > 0 ==> part_a(a),\n{\n}\n\
        pub proof fn lemma_gen_intro<T>(b: nat)\n    ensures\n        b > 0 ==> gen_part::<T>(b),\n{\n}\n\
        pub proof fn lemma_gen_swapped<T, U>(b: nat)\n    ensures\n        b > 0 ==> gen_part::<U>(b),\n{\n}\n\
        pub proof fn lemma_other_intro(a: nat)\n    ensures\n        a > 1 ==> other(a),\n{\n}\n\
        pub proof fn lemma_extra_input(a: nat, b: nat)\n    ensures\n        b > 0 && a > 0 ==> part_a(a),\n{\n}\n\
        pub proof fn lemma_part_a_of_served(a: nat)\n    ensures\n        served(a, a) ==> part_a(a),\n{\n}\n\
        pub proof fn lemma_part_a_at_one()\n    ensures\n        part_a(1),\n{\n}";
    const PWCFG: &str = "[ast.rules.w]\nkind = \"require_witness\"\ntheorem = \"top_theorem\"\nwitness = \"toy_witness\"\n\
        premises = [\"served\"]\n";
    const ALL_CALLS: &str = "lemma_served_intro(1, 2); lemma_part_a_intro(1); lemma_gen_intro::<nat>(2); \
        lemma_gen_swapped::<nat, int>(2); lemma_other_intro(2); lemma_extra_input(1, 2); lemma_part_a_of_served(1); \
        lemma_part_a_at_one();";

    fn pcfg(on: bool) -> String {
        format!("{}premise_intros = {on}\n", wcfg("toy_witness"))
    }

    /// Findings with their level word.
    fn run_levels(files: &[(&str, &str)], cfg: &str) -> Vec<String> {
        check_snippet("proof_reachable", cfg, files)
            .unwrap()
            .into_iter()
            .map(|d| format!("{} {}", d.level.word(), d.message))
            .collect()
    }

    fn premise_files(thm: &str, wit: &str, extra: &str) -> Vec<(String, String)> {
        vec![
            (THM.to_string(), t(thm)),
            (WIT.to_string(), t(wit)),
            (LIB.to_string(), v(&format!("{PREMISES}\n{extra}"))),
            ("lint.d/w.toml".to_string(), PWCFG.to_string()),
        ]
    }

    fn run_premises(files: &[(String, String)], cfg: &str) -> Vec<String> {
        let f: Vec<(&str, &str)> = files
            .iter()
            .map(|(a, b)| (a.as_str(), b.as_str()))
            .collect();
        run_levels(&f, cfg)
    }

    fn one<'d>(d: &'d [String], item: &str) -> &'d str {
        let hits: Vec<&String> = d
            .iter()
            .filter(|x| x.contains(&format!("::{item}: ")))
            .collect();
        assert_eq!(hits.len(), 1, "{item}: {d:#?}");
        hits[0]
    }

    #[test]
    fn premise_intros_only_the_witness_calls_are_accepted_and_printed() {
        let files = premise_files(
            "pub proof fn top_theorem() {}",
            &format!("pub proof fn toy_witness() {{ {ALL_CALLS} }}"),
            "",
        );
        let d = run_premises(&files, &pcfg(true));
        // Accepted, at warning level, with the premise: an intro of the listed premise and of its conjuncts.
        for (item, premise) in [
            ("lemma_served_intro", "served"),
            ("lemma_part_a_intro", "part_a"),
            ("lemma_gen_intro", "gen_part"),
        ] {
            let x = one(&d, item);
            assert!(
                x.starts_with("warning ")
                    && x.contains(&format!(
                        "premise intro of `{premise}`, reached only from witness `toy_witness`"
                    )),
                "{x}"
            );
        }
        // Still findings: a non-premise lemma, an extra input, an elimination, swapped type arguments, a
        // conclusion at a constant.
        for item in [
            "lemma_other_intro",
            "lemma_extra_input",
            "lemma_part_a_of_served",
            "lemma_gen_swapped",
            "lemma_part_a_at_one",
        ] {
            let x = one(&d, item);
            assert!(
                x.starts_with("error ") && x.contains("reached only from witness `toy_witness`"),
                "{x}"
            );
        }
        assert_eq!(d.len(), 8, "{d:#?}");
        // Off by default: every one is a finding.
        let d = run_premises(&files, &pcfg(false));
        assert!(
            d.len() == 8 && d.iter().all(|x| x.starts_with("error ")),
            "{d:#?}"
        );
    }

    #[test]
    fn a_premise_intro_a_root_reaches_is_refused() {
        let files = premise_files(
            "pub proof fn top_theorem() { lemma_part_a_intro(1); }",
            &format!("pub proof fn toy_witness() {{ {ALL_CALLS} }}"),
            "",
        );
        let d = run_premises(&files, &pcfg(true));
        let x = one(&d, "lemma_part_a_intro");
        assert!(
            x.starts_with("error ")
                && x.contains("introduces premise `part_a` but a root reaches it"),
            "{x}"
        );
        // A lemma a root reaches that is no intro passes as before.
        let files = premise_files(
            "pub proof fn top_theorem() { lemma_other_intro(1); }",
            &format!("pub proof fn toy_witness() {{ {ALL_CALLS} }}"),
            "",
        );
        let d = run_premises(&files, &pcfg(true));
        assert!(
            !d.iter().any(|x| x.contains("::lemma_other_intro: ")),
            "{d:#?}"
        );
    }

    #[test]
    fn an_intro_an_orphan_also_calls_is_not_accepted() {
        let files = premise_files(
            "pub proof fn top_theorem() {}",
            &format!("pub proof fn toy_witness() {{ {ALL_CALLS} }}"),
            "pub proof fn lemma_orphan() { lemma_served_intro(3, 4); }",
        );
        let d = run_premises(&files, &pcfg(true));
        let x = one(&d, "lemma_served_intro");
        assert!(
            x.starts_with("error ") && x.contains("reached only from witness"),
            "{x}"
        );
        assert!(
            one(&d, "lemma_orphan").contains("nothing calls it"),
            "{d:#?}"
        );
    }

    #[test]
    fn a_premise_naming_no_spec_function_is_refused() {
        let mut files = premise_files(
            "pub proof fn top_theorem() {}",
            "pub proof fn toy_witness() {}",
            "",
        );
        files[3].1 = PWCFG.replace("[\"served\"]", "[\"served_gone\"]");
        let d = run_premises(&files, &pcfg(true));
        assert!(
            d.iter().any(|x| x.starts_with("error ") && x.contains("premise `served_gone` of a witness's `require_witness` rule names no spec function")),
            "{d:#?}"
        );
    }

    #[test]
    fn bad_configs_are_refused() {
        for (cfg, why) in [
            ("include = [\"boot/**\"]\n", "`roots` must be non-empty"),
            (
                "roots = [\"t\"]\nsites = [\"x\"]\n",
                "`sites` is a parameter",
            ),
            (
                "roots = [\"t\"]\nallow = [{ file = \"a.rs\", item = \"f\", reason = \" \" }]\n",
                "empty `reason`",
            ),
            (
                "roots = [\"t\"]\nwitnesses = [{ root = \"w\", files = [\"a.rs\"] }]\n",
                "needs `witness_config`",
            ),
            (
                "roots = [\"t\"]\nwitness_config = [\"d\"]\nwitnesses = [{ root = \"w\", files = [] }]\n",
                "has no `files`",
            ),
            (
                "roots = [\"t\"]\npremise_intros = true\n",
                "`premise_intros` needs `witnesses`",
            ),
        ] {
            let e = check_snippet("proof_reachable", cfg, &[(THM, "")]).unwrap_err();
            assert!(format!("{e:#}").contains(why), "{cfg}: {e:#}");
        }
    }
}
