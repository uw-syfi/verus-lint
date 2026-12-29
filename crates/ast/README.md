# verus-lint-ast

The source-level pass of [verus-lint](https://github.com/uw-syfi/verus-lint): `verus-lint ast`,
or the standalone `verus-lint-ast` binary (no DuckDB, so it installs in seconds).

One parallel pass parses every `.rs` file of a Cargo workspace with `verus_syn`, `verus! { }`
bodies included, into immutable facts: tokens (comments and doc comments dropped), functions
by mode (`spec`, `proof`, `exec`) with spans and signatures, `use` renames, `type` aliases,
module declarations, attributes, `reveal`/`hide`, `broadcast use`, macro calls and the spans
of `#[cfg(test)]` items. Rules read those facts. No Verus run, no VIR log: a 70,000-line
workspace checks in tens of milliseconds.

```sh
cargo install verus-lint-ast --locked          # or: cargo install verus-lint (then `verus-lint ast`)
verus-lint-ast --config verus-lint.toml         # every rule instance in [ast.rules]
verus-lint-ast --rule no-exec-in-spec           # one instance (or every instance of a rule id)
verus-lint-ast --changed spec/a/src/lib.rs      # only findings these files can affect
verus-lint-ast --within external --not-asked left-out.toml   # only findings in that folder, but for the rules listed with a reason
verus-lint-ast --parse-cache DIR               # reuse parses and file-scope findings across runs
verus-lint-ast --allowed                        # also the findings allow comments keep out, at level allow
verus-lint-ast --list-rules                     # registered rules and configured instances
```

Exit status: 0 clean, 1 findings at level `deny`, 2 config or runtime error. A file
`verus_syn` cannot parse is always an error (`error[parse]`): rules would not see its facts.

## Config

Rule instances live in the `[ast]` section of `verus-lint.toml`. An instance names a rule
(`kind`, default: the instance id) and the runner applies everything a rule does not own:

| Key | Meaning |
| --- | --- |
| `kind` | The rule id |
| `level` | `deny`, `warn`, `note` (printed as a line of a report) or `allow` (does not run); default: the rule's own |
| `include` | Workspace-relative file globs the instance sees (`*` within a directory, `**` across); default: all |
| `exclude` | Globs it never sees: for an "only here" rule, the allowlist |
| `tests` | Also judge test code (files matching `[ast] test_files`, and `#[cfg(test)]` items); default false |
| `overridable` | Honor `// verus-lint: allow(<instance id or rule>): <reason>` on the finding's line or in the comment and attribute lines just above it; a missing reason keeps the finding; default false |
| `report_unused_exclude` | Report each `exclude` entry that keeps out no finding, so an allowlist can only shrink: the instance also runs with `exclude` ignored, and an entry is used when a finding (after allow comments and the test-code policy) lands in a file it matches; a glob is used when it keeps out a finding in at least one file. The finding names the entry's line in the config file and has the instance's level. Skipped on `--changed` runs; default false |
| `report_unused_allow` | Report each allow comment naming the instance (or its rule) that keeps out no finding, so a baseline kept as comments beside the code can only shrink, as `report_unused_exclude` does for an `exclude` list. A comment with no reason counts as used (its finding stays and says so); a `verus-lint:` text outside a `//` comment is not one; test code counts only with `tests`. Needs `overridable`. Skipped on `--changed` runs; default false |
| `counts` | Files whose findings are kept out while they are exactly so many (`counts = { "a/b.rs" = 4 }`, workspace-relative paths, no globs): with more, every finding of the file is reported and says both numbers; with fewer, the entry is a finding until its number is lowered or, at none, its line deleted. A `--changed` run does not report fewer; default none |
| any other key | The rule's own parameter (unknown keys are errors) |

`[ast] test_files` (default `["**/tests/**", "**/tests.rs", "**/test.rs"]`) and `skip_dirs`
set what is test code and which directories are not walked (besides `target` and `.git`;
other dot-directories are walked, since a `#[path]` module may live in one, and ignore files
such as `.gitignore` hide nothing); `root` sets the workspace root relative to the config file.
`[ast] test_features` (default none) lists Cargo features whose gated code is test code too, each
as `<crate>/<feature>` (that crate's feature) or `<feature>` (every crate's): an item under `#[cfg(feature = "x")]`, or under `#[cfg(any(test, feature = "x", ..))]` with every
feature listed, counts as test code, and a module declared that way (`#[cfg(any(test, feature =
"test-support"))] pub mod test_support;`) makes its file a test file. List only features a normal
build never enables (development-only test support, such as a fake runtime other crates' tests
use); their code then stays out of `tcb_boundary`'s non-test count and out of rules that skip
test code.

### Splitting the config across files

Rule instances can live in other files, for example one file per instance, so parallel
changes to different instances never edit the same file. A top-level `include` in the main
config (before any `[table]` header) lists paths relative to the config file's directory.
Each path is a directory, whose `*.toml` files are all read in name order (not recursively;
other files are skipped), or a single file:

```toml
# verus-lint.toml
include = ["verus-lint.d"]

[ast]
test_files = ["**/tests/**"]
```

```toml
# verus-lint.d/no-exec-in-spec.toml
[ast.rules.no-exec-in-spec]
kind = "no_exec_layers"
include = ["spec/**"]
```

- An included file holds only `[ast.rules.<id>]` tables; any other key (including another
  `include`) is an error that names the file.
- An instance id defined in two files, or in the main file and an included file, is an error
  (exit status 2) naming both files:
  ``rule instance `<id>` is defined twice: in <first file> and in <second file>``.
- A missing include path is an error.
- With an `include`, every error about an instance names the file it is defined in, e.g.
  `verus-lint.d/bad.toml: [ast.rules.bad]: unknown rule ...`.
- The merged instances behave exactly as if they were in one file: `--rule` and `--changed`
  work the same. Without `include`, nothing changes.

## Built-in rules

Opinionated defaults, configured per project; none names a project path or identifier.

| Rule | Blast radius | What |
| --- | --- | --- |
| `no_exec_layers` | file | No executable function (`exec fn`, or `fn` with no mode) in the included files (`explicit_only` to count only `exec fn`) |
| `spec_readability` | file | `proof fn` only in `proof_files` (`lemmas.rs`, `proofs.rs`); no `rlimit`, `reveal`/`hide` or `broadcast use` in definition files (`#[trigger]` is fine); `spec fn` at most `max_spec_fn_lines` (50) lines |
| `heavy_open_spec` | file | A `pub open spec fn` (exactly `pub`, inside `verus!`, not `#[verifier::opaque]`) whose body has a `forall`/`exists`, more than `max_lines` (10) code lines, more than `max_conjuncts` (4) top-level `&&&` bullets, or, for an invariant name (`wf`, `inv`, `wf_*`, `inv_*`, `*_wf`, `*_inv`), more than `max_inv_conjuncts` (3) top-level conjuncts; message `<file>::[<Type>::]<fn>: heavy open spec (<criteria>)` |
| `repr_c_mirror` | workspace | Each mirror struct (listed in `structs` as `<file>.rs::<Name>`, or any struct in a `require_all_in` file) is `#[repr(C)]` and has a `const _` size assertion (`assert!(size_of::<Name>() == N)`) in its file; with `offsets = true`, an `offset_of!(Name, field)` assertion for every field; a listed struct that does not exist is a finding |
| `require_witness` | workspace | Theorem `theorem` counts only with witness `witness`: one free `proof fn` (no `axiom`, `external*`, `cfg`, type parameters, parameters, `requires`, `admit(..)` or `assume(..)`) whose `ensures` states, as top-level conjuncts (split at `,`, `&&`, `&&&`, through parentheses and `exists\|..\|`), a call to every conjunct of the theorem's `requires` (each must be a call to a named predicate) and every name in `premises`, plus `x != <distinct_from>()` with x an argument of a premise call; names in `assumed` (default none) may instead be the witness's only `requires` conjuncts, and are not asked of its `ensures`; `x == <distinct_from>()` or `<distinct_from>` inside a premise's arguments is a finding, and so is a missing theorem or witness; `exec = true` also accepts an exec `fn` with the same form whose every loop has `decreases`; `trusted` names, each a row's leading name in `trusted_ledger` (a markdown file or directory and its name columns), may be required like `assumed` ones without counting as holes; a `trusted` name with no ledger row is a finding |
| `tcb_boundary` | file / workspace | `forbid` token patterns (`unsafe`, `external_body`, `assume(`, `admit()`) outside the allowlisted trusted code; `require_tag` a ledger-row tag above each trusted mint; `loc` caps over the included files (`count = "code"` skips comment and blank lines); `ledger` table of crates and line counts kept equal to the source |
| `restricted_constructors` | file / workspace | Capability constructors called only from allowlisted files, from an `allow` list or a markdown ledger column; every spelling of `Type::f`; a rename of the type outside its `home` is refused |
| `quarantined_syntax` | file (workspace with `variants`) | Token `patterns` (`choose|`, `nonlinear_arith`, `n == $NONZERO`: any whole number but 0, `n == $CONST`: any name in capitals; `modes` limits them to functions of the listed modes), `spec_signature_types` (`Seq<u8>`), `unseen_spec_items` (every `spec fn` or `spec const` that is `uninterp` or has `external_body`) and enum `variants` (`{ type, variant }`, in every spelling: `Type::V`, a rename or alias of the type anywhere in the workspace, `Self::V` in its `impl`, a `use` importing it by name or glob) only in allowlisted layers; `allow = [{ file, item }]` keeps a site out inside one function, or one `const` or `static`, of one exact path (an entry that keeps out nothing is a finding) |
| `forbid_path_in_external_body_ensures` | file | The `ensures` of a trusted function (`attributes`, default `verifier::external_body`) names none of the `forbid` identifiers or paths: trusted code states its effect, never a top-level claim |
| `forbid_trusted_producer` | workspace | No unchecked code produces a value of a listed type (`types`): no trusted function (`attributes`) or `assume_specification` returns one, no unchecked constructor (`constructors`, default `Tracked::assume_new`) names one or sits in a function that does, and no generic forger returns `Tracked<X>` or `tracked X` for its own type parameter `X`; renames and aliases count |
| `no_wildcard_struct_pattern` | file | No `match` arm pattern ignores fields with `..` (`Foo { a, .. }`; `tuple_struct` adds `Foo(..)`); `allow_tag_arms` passes an arm that binds no field and returns a literal; `modes` |
| `no_unused_spec_param` | file | Every named parameter of a public `spec fn` is read by its body or clauses (`_name` exempt; `public_only`, `trait_impls`, `modes`) |
| `no_trivial_spec_body` | file | No placeholder definitions: `identity_closures` (`|x| x`), `constant_closures` (`|_, _| true`), and `forbid_exprs` (`Set::empty()`) in method bodies of `impl_types` (self type or trait); `tautological_ensures`: no `ensures` clause that states nothing (`true`, `x == x`, `p ==> x =~= x`, a trivial disjunct) |
| `no_wildcard_match_arm` | file | No catch-all `_ =>` arm (`bindings` adds `other =>`) unless its body fails closed (`fail_closed`: `Err(`, `None`, `panic!`, ...); `functions` regex, `modes` |
| `forbid_item_names` | file | No function (`fns`: a glob, `broadcast`, `modes`, `trait_impls = false` to pass a name that a trait gives), named field (`fields`: globs of the owner, `of`, and of the name) or `broadcast use` (`broadcast_uses`) with a refused name; each entry may have its own `help` |
| `forbid_type_pattern` | file | `patterns` (`ISet<int>`, `Map<int, _>`, `_` one type argument) in no public signature or public struct field (`public_only`, `fields`; `names` judges only parameters and fields so named, or aliases, consts and statics by their own name, `*` a prefix or suffix wildcard; `positions` selects `param`, `return`, `field`, `alias`, `const`, `static`; `nested = false` compares only the whole written type; `repeats = N`: a tuple with at least `N` members that match one pattern) |
| `restrict_reveal` | file / workspace | `symbols`: each name is `reveal`ed only in its allowed globs. `defined_in` (globs): every opaque spec function those files define is opened only there and in `revealed_in`, in every spelling (rename, glob, re-export, another crate), also in a macro; another function of the same name passes |
| `forbid_use_path` | file | `paths` (`std::net`) neither imported nor named inline, also through an import of the file (`use std::net as n;`, `use hyper::body;`) |
| `forbid_member_or_str` | file | `members` (`.name`) and `strings` (`"name"`, not a map key) outside the instance's files; `pending` files pass until they read none |
| `typed_field_reads` | file | Each read of `fields` (per type) whose receiver the file types (parameter, `let`, closure, `self`, an `elements` collection's element); `tagged` splits a tagged function's reads off |
| `asserted_causes` | crate | Each cause a check refuses with (`&'static str` const, function or literal in exec code) is named by a test of the crate, and test code asserts the whole refusal (`refusals`, `fields`): no `.is_err()`, no negated `.is_ok()`; `together = true` judges all crates of the instance as one; set `tests = true` on the instance |
| `unchecked_requires` | workspace | Code Verus does not check (plain Rust, `external_body`, a crate Verus does not compile) calls or names no verified function that has a `requires`; a call that cannot be settled is a finding too, and counted; `classes` (the file of the `crate_classes` instance) gives the numbers by class of the calling crate, and `callers = ["verified", ..]` keeps the calls of other classes at `note`; `pending = ["<crate dir>"]` keeps those of a crate there until it has none (an entry that keeps nothing back is a finding) |
| `wall_clock_asserts` | file | An `assert!` that bounds an elapsed time from above (`t.elapsed() < d`); set `tests = true` on the instance |
| `comment_text` | workspace | Comments of every file that `files` names (Rust, C, C++ and kernel sources, Python with docstrings, TOML, shell, YAML; in a crate or not, less `skip` and what a manifest named `vendored` lists as other people's) hold no match of a `forbid` entry's `pattern`, but for one inside a match of its `allow`; `help` says what to write instead |
| `allow_reason_items` | workspace | An allow comment for one of `rules` whose reason names an identifier matching `names` (`hole_*`) that no function defines |
| `rule_names` | workspace | Every name another instance uses (a type, function, field, feature, instance id, the identifiers of a token pattern, the code its `help` and `reason` name) resolves in the workspace, read as its rule reads it; a key with no live name guards nothing. An instance's `absent` lists the names no item may define |
| `exec_proof_readability` | file | In an exec fn's body inside `verus!` (default level `warn`): a `proof { }` block over `max_proof_lines` (10) code lines, an `assert .. by` with a braced body, more than `max_reveals` (2) `reveal`/`reveal_with_fuel` calls; `allow = [{ file, item, count }]` per-function baseline that only shrinks (an entry above its function's count, or naming a file not judged, is a finding) |
| `plain_beside_trusted` | workspace | In a crate with an `external_body` function, every file with plain code (outside `verus!`, or `verifier::external`) is counted (`counted` globs, less `uncounted`) |
| `plain_exec_fns` | workspace | Each executable function with a body outside `verus!` (or `verifier::external`) in a verified crate, unless its file is counted (`counted` globs, less `uncounted`); message `<file>::[<Type>::]<fn>: ..`. Also one `note` line per verified crate (plain functions, how many in counted files) that says what the number leaves out: `macro_rules!` that write a `fn`, derives, the build script |
| `crate_classes` | workspace | Every crate is in exactly one class: verified (its manifest's `verify = true`), `proposer`, `trusted` or `shell` (globs of crate directories); `trusted_verified` names the trusted crates with verified files. A crate in none or two, and an entry that decides nothing, is a finding; `include`/`exclude` do not narrow it. A `tiers` table (`ground`, `data`, `assembly`, `outside`, `exceptions`) also judges each normal and build dependency: a verified crate uses only verified, ground and data crates and holds no `external_body` or `unsafe`, a trusted or assembly crate also those and its listed outside packages, none a proposer or a shell; an exception for an `external_body` function says in `lines` how many code lines are trusted there, those of the plain functions it reaches in its crate counted, and both more and fewer are findings |
| `data_only_crates` | workspace | A crate whose directory matches `crates` (globs) holds data only: traits by derive alone (`derives`), fields of built-in types, `types` and data crates' own types, `#![forbid(unsafe_code)]`, no dependency but another data crate (every kind), no build script, no macro that writes an item, no re-export from the standard library. What it cannot settle is a finding; code under `#[cfg(test)]` is exempt but for `unsafe` |
| `require_main_call` | file | The entry point (`function`, default `main`) calls one of `calls` (`run_server`) |
| `no_module_broadcast_use` | file | No `broadcast use` item at module scope (directly in a `verus!` block or a `mod` body): it puts the lemmas in every query of the module; inside a function body, `proof { }` or `assert .. by { }` it passes. No parameters; files kept on purpose go in `exclude` |
| `no_cfg_on_ghost_stmt` | file | No `cfg`/`cfg_attr` attribute on a `proof { }` block, `let ghost` or `let tracked` (Verus ignores it; attributes on items and exec `let` are allowed) |
| `no_feature_cfg_in_verus` | workspace | No `#[cfg(..)]`, `#[cfg_attr(..)]` (inner or outer) or `cfg!(..)` inside a `verus!` body (any path spelling) names a cargo feature (`feature = "f"`, inside `not`/`any`/`all` too) outside `allow_features` (globs, such as planted controls' `mut-*`). Around verified code the same sites are judged against `outer_allow_features` (default `allow_features`: the features the shipped build is refused): every one outside the bodies in a file holding verified code, and, in the rest of a compilation unit holding verified code, those on modules holding it (nested modules, `#[path]`, `cfg_attr(.., path)` and `include!` followed), a module file's own `#![cfg]`, `use`, `type`, `extern crate` and macro invocation items (not `compile_error!`), and inside `macro_rules!` bodies. A crate default feature is refused under `not(..)` anywhere and inside a `verus!` body at all. With `allow_cfgs`, every cfg name with no feature must match it. One Verus run checks one feature set, so feature-selected verified code can ship unverified |
| `no_duplicate_pub_type_name` | workspace | A `pub struct`/`enum`/`type` name is defined in one crate only (`allow` for names that may repeat; `reserved` name globs no public type, trait or union may take; test code not counted) |
| `one_impl_per_body` | workspace | No two impls of the trait `trait_name` give its function `function` the same body: comments, layout and a last comma do not count, a parameter counts by its place, a path is the same as its tail (`dense::f(w)` and `f(w)`), `ignore` lists bodies that may repeat (`None`). It compares text, so another wording passes. Fewer than two judged impls with a body are a finding |
| `shown_names` | workspace | What the public items of the one crate in `include` show of the crates in `crates` is the list `shown`: each line `"<where> <item> <name>" = "<reason>"`, with where one of `signature` (also public fields), `contract`, `body` (of an `open` spec function, an enum or a trait), `impl` (the head of an impl), `associated` (a type of a trait impl) and `reexport`. A name that is not listed, a line that shows nothing any more, and a glob import from one of `crates` are findings. Names are followed through the crate's imports, renames and private aliases; what a macro writes is not seen |
| `single_home_newtype` | file | A `pub` struct with one scalar field (`u8`..`u128`, `usize`, `NonZero*`, `int`, `nat`, `real`, `[u8; N]`; `extra_types`) only outside `exclude`, the vocabulary modules |
| `require_item_docs` | file | Every item of the `items` kinds (`const`, `static`, `fn`, `struct`, `enum`, `type`, `trait`, `mod`; any visibility unless `public_only`) has a doc comment that is not empty, not only its name (letters and digits compared case-blind) and matches none of the `placeholders` regexes |
| `no_magic_literal` | file | No integer or float literal (Rust and Verus suffixes: `0int`, `1nat`, `1.5real`) with absolute value at least `min` (16) outside a `const` or `static` item, an attribute, a shift amount or a tuple index (`x.16`); `methods` (`rotate_right`) exempt their arguments and `exempt_macros` their bodies, also inside other macro bodies; literals inside other macro bodies and `verus!` are judged, and so is a `const` written inside a `macro_rules!` body (a macro body is tokens, not items) |
| `ghost_trait_impl` | workspace | An impl of a trait whose ghost items (`spec fn`/`proof fn` without a default, items under `cfg(verus_keep_ghost)`) Verus compiles, in a crate that depends on the trait's verified crate, is in a crate with `[package.metadata.verus] verify = true` and defines them: otherwise plain cargo passes and Verus fails with E0046 (missing trait items); `contracts = true` also refuses an impl that defines an exec method the trait gives a `requires`, `ensures`, `returns` or `no_unwind` clause (a required method or an override of a default) in an unverified crate or outside `verus!`: verified callers assume the contract and nothing checks it; `allow = [{ file, impl }]` (`impl` = `Trait for Type`) is a per-impl baseline, an unused entry is a finding |
| `ghost_cfg_allowlist` | file | `verus_keep_ghost` (`flags`) only on a ghost-only `use`, in `cfg_attr(.., allow(..))`, or on a `::core::compile_error!` planted-control guard over `guard_features` (each alone or as `all(feature = "f", name = "..")`, a control named by a compiler cfg); never in a macro body or `cfg!`; `compile_error` never shadowed (`unshadowable`) |
| `paired_cfg` | file | The compiler cfg `key`, which selects planted code by its value, is written only as `all(<with>, <key> = "<value>")` (an optional trailing comma) in a predicate of `cfg`, `cfg_attr` or `cfg!`, with a plain string that matches the regex `values` in full: so no predicate depends on it in a build without `with` (`feature = "mutant"`). Any other identifier token `key` or `r#key` is a finding, in macro bodies and, with `tests = true`, in test code; comments and strings are not read |
| `capability_hygiene` | workspace | A struct with a type invariant (`type_invariant_attrs`), with a `Tracked<P>` field (`tracked_types`) or named in `tracked_types` has no `pub` field and is not `Copy`, `Clone` or `Default` (`forbid_traits`), derived or implemented; a plain value (scalar and `Ghost<_>` fields only, `ghost_wrappers`) may be `Copy`/`Clone`, an owned value (plus `Vec`s of them) `Clone`; `exempt` shared-read tokens; `open_carriers` allows `pub` fields on a struct that only carries a listed type; in `ghost_state_listed` files a `pub` struct with hidden ghost state is on one of the lists |
| `unread_mod` | workspace | Every `mod x;` names a file the lint has read, in every crate, and no file is left out. Follows `mod` from each crate's root files as rustc does; refuses one whose file is in a directory the walk skips (`target`, `skip_dirs`), behind a symlink, in a crate that is no member, outside the crates, not `.rs`, missing or unparsable, one a macro declares, a crate root that was not read, and `include!` (an entry of `includes`, a file, lets one in that file pass). Refuses a file of a member crate that no crate root leads to, by `mod` or `include!` (a lost `mod` line: neither rustc nor Verus reads it or says so), and names the file that should declare it. Set `tests = true` |
| `closed_construction` | workspace | A value of a listed type (`types`, plain data of any crate) is built and changed only outside the judged files: no literal, variant, associated function, `Default` or turbofish that makes one, no write into its fields (`fields`), no macro the rule cannot read that names it; naming, taking, returning and reading one is free; `also` lists more types for some of the files |
| `closed_surface` | file | A facade crate shows only functions and closed types: a `pub` item and any `type` alias are written from the crate's own types, those of `reexport`, numbers and `types` (so no `dyn`, `impl Trait`, function pointer or foreign type); no `pub trait`, `pub enum`, `union`, generic parameter or `async`; a `pub struct` has private fields alone, and one at least; no impl or derive outside `traits`, no re-export outside `reexport`, no `cfg` outside `cfg`, no macro outside `macros` |
| `public_surface` | file | A crate root (`src/lib.rs`) exports only `pub` items matching `allow` (`use spec::*Spec`), none matching `forbid` (`mod *`, `use **::RawHandle`), and no glob re-export (`forbid_glob`) |
| `attributes` | file / crate | `require_root`: inner attributes every crate root carries (`forbid(unsafe_code)`); `forbid`: attributes no file carries, `cfg_attr` contents included (`verifier::external`, `allow(dead_code)`) |
| `declared_premises` | workspace | Each included file (a claim) declares `pub const PREMISES: &[&str]` (`name`), non-empty; each entry is a ledger row (`ledger` files or directories, `row_patterns` regexes); each `require` premise is declared when its crate's source has a token pattern, its manifest a dependency, or a ledger section or line names its directory |
| `declared_reads` | workspace | Every literal path a crate reads outside its directory is covered by an entry of its manifest's `reads` list (`table`, default `package.metadata.coral`; `key`, default `reads`; entries relative to the crate directory, a directory or a parent of it): a path built from `CARGO_MANIFEST_DIR` (`env!`, `option_env!`, `std::env::var`) with the path literals of the same statement (`.join("..")`, `concat!`, `format!("{}/..")`), and the literal of `include_str!`, `include_bytes!` and `include!`, resolved from the source file. No entry is needed for a read into a crate the reader depends on by path (any dependency table, `workspace = true` resolved), or under a `workspace_inputs` path (`Cargo.toml`: its change already selects every crate) that no crate holds. Cargo records no edge for such a read, so dependency-graph crate selection misses it. Blind to a path assembled across statements or held in a variable; set `tests = true` to judge tests |
| `doc_link_targets` | workspace | An intra-doc link (`[`path`]`, `[text](path)`, `[label]: path` in `///`/`//!`, outside code and test code) names no Verus ghost item plain `cargo doc` erases (a name whose only definitions are `spec fn`/`proof fn`, or `Owner::name` where `Owner`'s functions `name` are all ghost) and, for a local path (`crate::`, `self::`, `super::`, a workspace crate), a name the workspace's code still mentions. It also refuses a link to an item defined only under features plain `cargo doc --workspace` leaves off, and a bare name nothing in the workspace, the prelude or the dependencies has (unless the file has an external glob import other than `closed_globs`, default `vstd::prelude`); docs of public fields, impls, variants of public enums and public `broadcast group`s (erasure keeps a stub of a group) are judged too. A public item's doc links no item that is not `pub` (rustdoc's `private_intra_doc_links`; `name`, `self::`/`crate::` paths and members of a type defined once). Any other link passes (std, external); `external_roots` (default `std`, `core`, `alloc`, `vstd`) are never judged |
| `pinned_uninterp_keys` | workspace | Each uninterpreted function of the included files keyed by an integer (`int_types`) that a trusted declaration's `ensures` calls (`attributes`, default `verifier::external_body`; an `axiom fn`; a bodiless trait method) has one key note in `ledger` (``Key `f(p..)`: p minted by `Item` \| content \| index \| caller-chosen (open: ..)``); a missing, duplicate, mismatched or stale note, an unknown origin, a bare caller-chosen key and a minted-by naming no function are findings |
| `forbid_binder_type` | file | A `forall`/`exists`/`choose` binder whose written type names one of `types`, or is a type parameter in scope bounded by one of `bounded_by` (inline or `where`), or (`untyped = true`) has no written type, is a finding; `guards` allow a type's binder under an implication whose `&&` antecedent calls every name of one `any_of` set on the binder (`booted_at(m, k) && mesh_wf(m) ==> ..`); per-item `allow = [{ file, item }]` baseline, an unused entry is a finding; `roots` limits it to the quantifiers a theorem's `requires` reaches (directly or through spec fn bodies); `premise_fns` (`name`, `module::name`, a trailing `*` a prefix) adds spec functions that are premises no `requires` names, and an entry matching none is a finding |
| `scoped_calls` | file | Each call of a name in `calls` (or of a `carriers` function) sits inside a closure that a `within` wrapper runs: a direct argument of a wrapper call, or a `let`-bound closure every other mention of which is a direct wrapper argument (a `None => call()` arm is a finding naming its line); `carriers` may call anywhere in their body; per-item `allow` baseline, an unused entry is a finding |
| `planted_controls_reached` | workspace | An exec function a planted negative control guards (a `cfg`/`cfg_attr`/`cfg!` naming a control feature, `features` globs, default `mut-*`, or giving the compiler cfg `cfg_key` a value, which names the control, on it, on an item holding it or in its body; or, with `sites`, an expected refusal site in verus-mutants `[planted_features.expect]` files: `f`, `Type::f`, `Trait::f`, arrays; `by = "compiler"` sites aside; a site naming no function is a finding) runs from an entry point (`main`, `roots` globs, `extern`, `no_mangle`/`export_name`, `proc_macro*`, a method of an impl of a trait the workspace does not define) through shipped exec code: `f` reaches the file's own free functions and its `use` imports (any free `f` under a glob or in a macro body), `.f` methods, `Q::f` the functions whose type, trait, module or crate is `Q` (every `f` when `Q` re-exports `f` by a `pub use` or is unknown); any identifier outside every function counts (not a `use` item); spec and proof functions and ghost code in `verus!` call nothing; a function nested in another's body is free; a parameter or `let` binding of the name (from the end of the `let`), not called, is not the function; a `cfg` applies to the item, statement or arm Rust's grammar delimits (a brace pattern in an `if let`/`while let`/`for` head included); a `cfg_attr` applying only lint levels names no control; `dev_features` (development-only features) gate like test features; `pub use .. as` renames count everywhere; test code (`test_files`, `#[cfg(test)]`, `test_features`, `#[test]` functions, `test_callers` globs) and planted code call nothing; per-file `use .. as` renames. The finding names the unrun functions its callers' chains stop at; per-function `allow = [{ file, item, reason }]` (`Type::f` for a method), an entry that keeps out no finding is a finding |
| `proof_reachable` | workspace | Every proof function (`proof fn`, `axiom fn`, `broadcast proof fn`) in the instance's files outside test and planted code is reached from a root (`roots`, required: name globs, or `path.rs::f` / `path.rs::Type::f`; a root naming no function is a finding) through calls. Shares `planted_controls_reached`'s call graph and name resolution, but every shipped function of any mode calls and ghost code counts (clauses, `proof { }`, `assert .. by`, `Ghost`/`Tracked`, function attributes, `broadcast use`); a `broadcast group NAME { .. }` or `macro_rules! NAME` outside functions is followed when a reached function mentions `NAME`; a module-level `broadcast use` is credited to any reached function of its file; nothing else outside functions reaches anything. A trait impl's method is not judged (its trait's method is). `witnesses = [{ root, files }]` with `witness_config` (the `require_witness` rule files): a lemma in a witness's own `files` that it reaches is exempt; one outside them that only a witness reaches is a finding ("reached only from witness"); a witness root that is no `require_witness` rule's `witness` is a finding. Per-function `allow = [{ file, item, reason }]`, an entry that keeps out no finding is a finding |
| `named_items` | workspace | Every `uninterp spec fn` and every `spec fn` matching `names` (globs) in the included verified crates is named by exactly one `registry` entry (`toml`: a `names` array per file; `md`: backticked spans in the first of `columns` a directory ledger's table has); a stale entry name, a function named twice, and a stale `baseline` name are findings |
| `premise_hygiene` | workspace | In each spec fn matching `names`, a parameter (not of a `record_types` type) read in the conclusion after the first top-level `==>` but not in the antecedent is a finding; `bundle` refuses a `forbid`-glob call in the named function's body unless allowed; `baseline` per item |
| `type_invariant_construction` | workspace | A type with a type invariant (found by its own `type_invariant_attrs` function, anywhere in the workspace) is built and changed only inside `verus!` code Verus checks: outside `verus!` or in (or nested in) a function with one of `unchecked_fn_attrs` (also under `cfg_attr`), in the type's crate, a construction (struct expression, tuple- or unit-struct path, enum variant; through `Self`, crate-wide renames and aliases, imported variants and macro arguments too), a field write in the type's module or below (assignment, `&mut` borrow, a non-read-only method call, a `ref mut` binding, a destructuring from a mutable place), a macro whose arguments do not parse and that names the type, `Self` or one of its fields, a `forbid_derives` derive (also under `cfg_attr`), a field visible outside its module, or a glob import of its variants is a finding; `allow = [{ file, item, count }]` is a downward-only ratchet |
| `crate_hygiene` | file / crate | `max_crate_lines`, `max_crate_non_test_lines`, `max_file_lines`; `forbid_macros` (`println`, `dbg`); `forbid_identifiers` (regex over identifiers and string contents, not comments); `forbid_crate_names`; `const_true_predicates` (`fn wf() -> bool { true }`); `test_modules_gated`; `forbid_verus`; `verified_needs_verus` (a crate with `[package.metadata.verus] verify = true` holds a `verus!` block or a `cfg(verus_keep_ghost)` item) |

Each rule's module documentation in `src/rules/` has a config example. Token patterns are
spelled as the tokens they match: `assume(` is the identifier followed by a parenthesis,
`admit()` an empty call, `Tracked::assume_new` a path, `println!` a macro, `choose|` the
quantifier; a match right after `fn` is a definition and is skipped. A path pattern matches
whatever the generic arguments (`Tracked::<u8>::assume_new`, `<Tracked<u8>>::assume_new`),
through renamed imports and type aliases (`use ..::Tracked as T;` or `type T = Tracked<u8>;`,
then `T::assume_new`; the file's own plus every exported one in the workspace, chains
resolved), and with a macro metavariable for any segment but the last (`$t::assume_new`).

## Project rules

A project rule implements the same `AstRule` trait (`id`, `default_level`, `scope`,
`check_file`, `check_workspace`) and registers in the same `RuleRegistry`; a binary of a few
lines runs it with the built-ins:

```rust,ignore
fn main() -> std::process::ExitCode {
    let mut r = verus_lint_ast::RuleRegistry::with_builtins();
    // `&[]`: none of its parameters holds a name for `rule_names` to resolve.
    r.register_with_names("kernel_certs", "every kernel certificate is sealed", my_rules::kernel_certs, &[]);
    verus_lint_ast::cli::main_with(&r)
}
```

`check_snippet(rule, instance_toml, files)` runs one rule over in-memory files, for unit tests
and negative controls (`check_snippet_with_registry` for project rules).
