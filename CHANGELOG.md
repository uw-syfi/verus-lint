# Changelog

## 0.8.119

- A crate goes by the name of its library (`[lib] name`), not of its package, wherever a rule follows a path into another crate: `restrict_reveal`,
  `unchecked_requires`, `closed_surface`, `crate_hygiene`, `doc_link_targets`, `planted_controls_reached`, `data_only_crates`. A dependency that is renamed
  (`x = { package = ".." }`) goes by its key, as before. `restrict_reveal` refused `reveal(face::f)` of a package `face-sdk` whose library is `face`; and a
  path that starts with the package's name, which the compiler refuses, no longer counts as one into that crate.

## 0.8.118

- `public_fns_promise`: a public executable function that is a method of one of `types`, or takes or gives one, has an `ensures`, stands inside `verus!`,
  and names in its `ensures` whatever listed value it is given as `&mut`. Verus passes a function without an `ensures` and tells its caller nothing, so a
  value built by such calls carries no promise and no proof fails.

## 0.8.117

- `doc_link_targets`: a doc in a module that is not public is judged for links to private items when a `pub use` of one of the crate's public modules names
  its item, or the type whose method it is on. Rustdoc renders those docs with the item and refuses such a link; the rule passed them all.

## 0.8.116

- `tcb_boundary` `require_tag`: with `unique_in = "File"`, a row lists only items of the files it names. Refused now as well: a tag that cites a row which
  lists the item and does not name its file; and another row that lists the item, names files of the instance, and none of them has an item of that name.
  A ledger that is split so that each row names fewer files keeps its check that one row alone lists an item.

## 0.8.115

- `tcb_boundary`: `loc.test_cfgs`, the compiler cfgs that no shipped build sets (say the one of a fake driver). A line that compiles only under them is
  counted as test code, so it stays in the total. What `not(x)`, a cfg that is not listed or an `any` with another alternative gates still counts as
  trusted code, and so does a file that a build without them also declares. No other rule reads the list.

## 0.8.114

- `crate_hygiene`: `max_file_lines_verus`, the cap of a file that holds a `verus!` block, in place of `max_file_lines`. verusfmt lays the text of such a
  block out in about a quarter more lines than it is written in, so one number for all files is two limits. A file counts by its block, not by its path.

## 0.8.113

- `names_in_text`, `package_names_in_text`: a text of the workspace is judged by the workspace's own code alone, a text beside it by the code of both. So a
  copy of the workspace without its neighbours gets the same answer.

## 0.8.112

- `names_in_text`, `package_names_in_text`: an entry of `known` that keeps out no finding is reported only where every directory of `beside` is there. A
  copy of the workspace alone lacks the texts that the entry may be for.

## 0.8.111

- New rule `names_in_text`: a name that a comment or a Markdown page writes is a name that the code has. A rename leaves the old name in texts, and the
  compiler does not read those. The rule takes the forms of names that it judges (`names`) and asks the code, in every language that `comment_text`
  reads, so it needs no list of old names. `beside` reads directories beside the workspace, such as `../ci`.
- New rule `package_names_in_text`: a package that a script, a page, a comment or a string names, by `<prefix>_x::Item`, by `-p <prefix>-x` or in
  backticks, is a package of the workspace, and the item is one that it has.

## 0.8.110

- New rule `same_field_values`: a field of a struct of `types` that all of its literals write alike, but `others` of them, is no choice of the one who
  fills the table, and the shared code can hold the value once. A field that a literal leaves to its base is not counted. A value with a name that only
  its file explains, such as a function or a constant, equals no other.

## 0.8.109

- Token patterns take two placeholders: `$NONZERO`, one whole-number literal other than 0 (`4`, `4usize`, `0x10`), and `$CONST`, one name in capitals
  with the path before it (`SUMS_OF`, `limits::SUMS_OF`). So `gpus == $NONZERO` finds a choice by one number and passes `gpus == 0`. Another word in
  capitals behind a `$` is an error of the config; `$x` stays what it was.

## 0.8.108

- `forbid_item_names`: `fields` refuses a field name in the types that `of` names (`{ of = "Run", name = "steps" }`), so a word that is
  wrong in one type stays free in the others. An entry of `fns` takes `modes` and `trait_impls = false` (the trait gives the name); an entry
  of both takes its own `help`.
- `forbid_type_pattern`: `repeats = N` finds a tuple with at least `N` members that match one pattern, at any depth.

## 0.8.107

- New rule `comment_text`: comments hold no text of the forms in `forbid`, each a regex with what it lets pass (`allow`) and what to write
  instead (`help`). It reads every file of the workspace directory that `files` names, in a crate or not, by the comment syntax of its
  language: Rust, C, C++ and kernel sources, Python with docstrings, TOML, shell and YAML. A form broken over two lines is found. Files that a
  manifest named `vendored` lists are other people's and are not read.

## 0.8.106

- New rule `shown_names`: what the public items of one crate show of the crates in `crates` is the list `shown`, each line
  `"<where> <item> <name>" = "<reason>"`: in a signature, a contract, an open body, a public field or variant, the head or a type of an impl, or a
  `pub use`. A name that is shown and not listed is a finding, and so is a line that shows nothing any more. A name is followed through
  imports, renames and private aliases of the crate; a glob import from one of `crates` is a finding.

## 0.8.105

- `--within FOLDER`: the whole workspace is judged, and only findings in files below that folder are reported and count for the exit status, for
  crates of another author that stand beside the ones the rules were written for. A folder without a file of the workspace is an error, and
  findings that name no file are about the workspace and are not reported.
- `--not-asked FILE`, with it: rule instances left out there, each line `<instance id> = "<reason>"`. An id the config lacks and a blank reason are
  errors.

## 0.8.104

- New rule `one_impl_per_body`: no two impls of `trait_name` give `function` the same body. Comments, layout and a last comma do not count, a
  parameter counts by its place, and a path is the same as its tail; `ignore` lists bodies that may repeat (`None`). It compares text and
  follows no call: another wording passes. When fewer than two judged impls give the function a body, that is a finding.

## 0.8.103

- `crate_classes`: an entry of `tiers.exceptions` for an `external_body` function says `lines = N`, the code lines that are trusted there: the
  function, and each function of its crate outside `verus!` that it reaches through such functions, comments and tests left out. More is a
  finding, and so is fewer, until the number is lowered, or no number. The finding names each function with its lines. An entry of another
  kind with `lines` is a config error. The walk is `planted_controls_reached`'s: a method is found by its name, and a constant, a macro's body
  and code that runs unnamed are not counted.

## 0.8.102

- A specification that is only a name is seen in two more spellings, by the same three rules: `external_body` as an inner attribute at the start of
  the body, `{ #![verifier::external_body] .. }`, and the mode as an attribute, `#[verifier::spec] #[verifier::external_body] fn`, which stands
  outside `verus!` too.

## 0.8.101

- A `spec fn` with `external_body` is only a name, as an `uninterp` one is, and three rules saw the word alone. `named_items` and
  `pinned_uninterp_keys` ask for both forms now, and `quarantined_syntax` has `unseen_spec_items = true` for both, where the pattern
  `uninterp spec fn` saw one. The attribute counts in each spelling, among others, in a `cfg_attr`, in an `impl`, a trait or a macro's body, and on a
  `spec const` too. An exec or proof function with `external_body` is not meant.

## 0.8.100

- `closed_surface`: `use std::str;` or `use core::u64;` takes nothing from the plain type of that name, `str` written alone; in a path the name is
  the module, as before. Since 0.8.99 the import made `&str` a refusal in every interface of the crate, and before in its own file.

## 0.8.99

- `closed_surface`: a path that starts in the crate is the crate's own only if each of its words is a type, a module or an import of the crate,
  and none is a name that a file of the crate imports, directly or through another import, from a crate outside `reexport`. So for a type that is
  written by one word. Before, `use engine as e; pub use self::e::Door;` passed, and so did `super::Own` where the crate has a type `Own`
  and imports a foreign one by that name. An own type or module that shares its name with such an import is refused when a path names it:
  rename one of them. A raw name, `r#e`, is the same name as `e`.
- `closed_surface`: a module may not have the name of a crate in the manifest's dependencies, nor `std`, `core` or `alloc`.
- `closed_surface`: a `pub use` is judged in an inline `mod` too, and in a file that several crates compile with the names of each of them.
- `UsePath::public`: the parser says of each imported path whether its `use` is `pub`.

## 0.8.98

- `closed_surface`: a text that several facade crates compile by `#[path]` may stand once. A `#[path]` to a file that the same instance judges, in
  another crate too, makes it a module of the crate that names it: its types are the crate's own there, and its interfaces are judged once more with
  that crate's names, a finding standing at the `mod`. Refused as before: a file the instance does not judge, test code, a `mod` under
  `cfg(test)` or a `cfg_attr` path, and a file with a `mod x;` of its own.

## 0.8.97

- A token's text is kept inline (`compact_str`) and not on the heap, a string for each token: over a workspace of 2,660 files, reading the parsed
  files from the cache takes 3.6 CPU seconds and not 5.0, and a run of all its rules 15.9 and not 20.0. `Tok::text` is a `CompactString` now; it
  compares with `str` and derefs to it as before. No finding changes.

## 0.8.96

- `closed_construction`: a parameter or a local of another type is free only for a field that type has itself, so a wrapper with `DerefMut`
  to a listed type is not; what is reached from one written as `&T` is only read; and a method call it does not know "may" change the value.
  A closure's parameter hides an outer name, in a macro's arguments too.

## 0.8.95

- `report_unused_allow` reads each file once. It asked for every line by its number, and each request read the file from its start: over a
  workspace of 2,630 files that was 6 of the 9 CPU seconds of `planted_controls_reached`. No finding changes.

## 0.8.94

- New rule `closed_construction` (workspace): a value of a listed type is built and changed only outside the files the instance judges. For
  plain data with `pub` fields that a generator writes: a file may name such a type, take a value, return it and read it, but a literal, a
  variant, `T::default()`, `from_str::<T>`, a write into one of its fields, a pattern that binds into it, or a macro the rule cannot read
  that names it is a finding. Renames and aliases are followed through the whole workspace.
  A field counts by its name alone, but not in code that is not compiled (`spec`, `proof`, clauses), and not in a crate that reaches no
  crate of the listed types through its manifest. The parser records both: `ghost` of field uses, constructions and paths, `UnparsedMacroInfo::fields`; and `locals`, `turbofish_methods`.
  `also` lists more types for some of the judged files.
- A destructuring assignment, `(x.a, y.b) = ..`, assigns to each of its fields (`FieldUse::Assign`; `type_invariant_construction` reads it too).
- Every instance: `counts` holds a file at exactly so many findings. More are reported, and fewer too until the number is lowered.

## 0.8.93

- `ghost_trait_impl` judges an impl that a macro writes by the text Verus sees, not by the place of the call. `verus!` hands a macro call
  inside it on unexpanded, so Verus skips an impl whose innermost macro is not `verus!`: one that breaks its trait's `ensures` verified with 0
  errors, and so did checked code that relied on it through a type parameter. Before, a call inside `verus!` was enough. Refused now: such an
  impl in a `macro_rules!` body whose name is mentioned anywhere outside test code (a call, a name handed on, an import under another name), and
  such an impl in the argument of a macro call.
- A macro that writes its impls directly inside a `verus!` of its own may be called anywhere in a verified crate; Verus checks them. A call in a
  crate that is not verified, also through another macro, stays refused. A call in test code does not count, as an impl by hand there does not.

## 0.8.92

- `crate_classes`: a `tiers` table says which crate may use which, by its normal and build dependencies (renamed,
  `workspace = true`, `[target.*]` and optional ones too) and by files of theirs it compiles as its own (`#[path]`, a
  target's `path`, the build script). A verified crate uses verified, `ground` and `data` crates and holds no
  `external_body` and no `unsafe`; a trusted crate, or an `assembly` crate (a verified one that picks a trusted one),
  also uses those and the packages `outside` lists for it; none of them uses a proposer or a shell. A ground crate has
  no executable function. `exceptions` names each breach of today, an edge or an item, with the task that removes it.
  An entry that decides nothing, or a glob, is a finding. Without the table the rule is as before.

## 0.8.91

- `planted_controls_reached` reads the `edit` tables of an expected refusal site (cargo-verus-mutants 0.10.0: a planted control kept outside
  the source). The function an edit changes is guarded by the control, as if it carried its `cfg`, also when another function or the compiler
  refuses it. A site that the planted text itself declares is not looked for in the clean file.

## 0.8.90

- `forbid_use_path` sees a path behind a leading `::` after any keyword (`use ::std::net`, `return ::std::net::X`). Before,
  the word in front counted as a module that holds the path, so both passed.
- `forbid_use_path` sees `self::`, `super::` and `crate::std::net`, unless the crate declares a `mod std`.
- `forbid_use_path` follows a file's own imports: after `use hyper::body;`, `use body::*;` and `body::Frame` are
  `hyper::body::*` and `hyper::body::Frame`. A name that a refused import brings in has one finding, at the import. A name that
  another file re-exports is still not followed, unless it is renamed there.

## 0.8.89

- `planted_controls_reached` reads a `macro_rules!` body where the macro is used. Its words count once code that runs names
  the macro, and a function written in the body runs once code that runs also mentions its name (at once in an impl of a
  trait the workspace does not define, with a name the macro is given, or as an entry point). Before, every word of a macro
  body counted as running, used or not: a server that had lost its one call of a check through such a macro passed. The
  message names the macro that would have called the check.

## 0.8.88

- `unread_mod` also refuses a source file of a member crate that no crate root leads to, by `mod` or by an `include!` with
  its path written out. Such a file is not compiled: a merge that loses a `mod` line leaves one, its tests do not run, its
  proofs are not checked, and neither rustc nor Verus says so. The finding names the file that should declare it. A `mod`
  under any `cfg` counts, so does `#[path]`. There is no list of exceptions.
- `unread_mod` finds a crate's targets by the manifest's `autolib`, `autobins`, `autotests`, `autoexamples`, `autobenches`
  and `build` too.

## 0.8.87

- `restrict_reveal`: `defined_in` and `revealed_in` (globs of files). Every opaque spec function that a `defined_in` file
  defines is opened only in those files and the `revealed_in` ones, with no list of names. Names are resolved, so a rename,
  a glob or a re-export is the same function and another function of the same name is not; a path that nothing the lint
  knows answers to is refused. `symbols` is unchanged and may now be left out.

## 0.8.86

- New rule `paired_cfg`: a compiler cfg that selects planted code by its value (`coral_mut = "mut-x"`) is written only as
  `all(feature = "mutant", coral_mut = "mut-x")`, in a predicate of `cfg`, `cfg_attr` or `cfg!`. Cargo does not see a cfg
  set with `--cfg`, so alone it must select nothing.
- `planted_controls_reached`: `cfg_key = "<cfg>"` reads `<cfg> = ".."` as a planted control named by its value, off in
  shipped and in test builds. `features` may then be empty. Without `cfg_key` nothing changes.
- `ghost_cfg_allowlist`: `all(feature = "<f>", <name> = "..")` counts as the guard feature `<f>`.
- Parser: only `#[doc = ".."]` is a comment. The tokens of `#[doc(..)]` and of any other `#[doc ..]` are code, since a macro
  can use them; every token rule reads them now.

## 0.8.85

- New rule `unread_mod`: every `mod x;`, in every crate, names a file the lint has read. The compiler follows `mod`, the
  lint walks directories, so a module in a directory called `target`, behind a symlink, in a crate that is no member or
  named by `#[path]` was built and verified with no rule looking at it. Also refused: a module with no file, one that does
  not parse, one a macro declares, a crate root that was not read, and `include!` (`includes` lists the files that keep one).
- `closed_surface` and `data_only_crates` no longer say this for their own crates: enable `unread_mod` beside them.
- A source file that cannot be read (not UTF-8) is a `parse` error; before, it counted as empty.
- Parser: `ModDecl::inline`, `cfg_paths` and `path_unclear`; module `modules` resolves a `mod` to its files.

## 0.8.84

- New rule `closed_surface`: a facade crate shows only functions and closed types. A public item, and every `type` alias, is
  written from the crate's own types, those of the `reexport` crates, numbers and the `types` list; `dyn`, `impl Trait`,
  function and raw pointers, projections and every other type of another crate are refused with that. Also refused: a
  `pub trait`, `pub enum` or `union`, a generic parameter, a `pub struct` with a `pub` field or without a private one, an impl or
  derive of a trait outside `traits`, a re-export outside `reexport`, a `cfg` outside `cfg`, a macro outside `macros`, `async`, `#[path]`.

## 0.8.83

- New rule `data_only_crates`: the crates under the `crates` globs hold data and derives, nothing else, so that verified code
  can take their values without running code nobody checked: no trait impl by hand, no field that is not data, no unsafe
  code, no dependency but another such crate, no macro that writes an item.

## 0.8.81

- `unchecked_requires`: `pending = ["<crate dir>"]` turns the rule on crate by crate. Calls from a crate it names stay at
  level `note`; an entry that keeps no call back is a finding, so a crate leaves the list with its last call.

## 0.8.80

- `unchecked_requires`: `classes = "<file>"` names the config file with the `crate_classes` instance, and the rule prints
  how many of these calls each class makes. `callers` is now a list of classes (it was `"all"` or `"verified"`): calls from
  crates of the other classes stay at level `note`. A crate with no single class is judged.

## 0.8.79

- New rule `rule_names`: every name another enabled instance uses resolves in the workspace, read the way that
  instance's rule reads it (a type of `tracked_types`, a constructor's `function`, the identifiers of a token pattern,
  a feature glob, an instance id, the code its `help` and `reason` name). A dead name is a finding at its line of the
  config, with the number of live names of its key; when none is live, the message says that the rule guards nothing.
- Every instance may set `absent`: names it uses that no item may define. `rule_names` refuses an entry once something
  defines it, or when the instance does not use it.
- Each built-in rule says which of its parameters hold names (`pub const NAMES`). A project rule says so with
  `RuleRegistry::register_with_names`; `rule_names` refuses an instance of a rule that never did.
- `capability_hygiene`: a type in `tracked_types` is itself a capability (a struct or an enum: no `pub` field, no
  `Copy`, `Clone` or `Default`); before, only a struct that holds one was. A field declared `tracked p: P` counts as
  `Tracked<P>` does (parser: `StructField::tracked`). `open_carriers = true` (default false) allows `pub` fields on a
  struct that only carries a listed type and has no type invariant. `ghost_state_listed` globs files in which each
  `pub` struct with ghost state that is not `pub` is named in `tracked_types` or `exempt`.
- `forbid_path_in_external_body_ensures`: also judges `axiom fn` and `assume_specification`. Parser:
  `AssumeSpecInfo::ensures`.

## 0.8.78

- New rule `unchecked_requires`: a call of a verified function with a `requires` from code Verus does not check (plain
  Rust, an `external_body` or `external` function, `cfg(not(verus_keep_ghost))` code, a crate Verus does not compile) is
  a finding with the callee and its clause; so is such a function named as a value. Paths are followed through imports,
  renames, globs, re-exports and crates, receivers by the types that are written. A call that cannot be settled is a
  finding that lists the functions it may be, and a last finding counts them. `requires true` and a type's own type
  invariant count for nothing. `callers = "verified"` judges only the crates Verus compiles.

## 0.8.77

- `crate_classes`: a fourth class, `shell` (globs of crate directories): plain Rust that runs outside what is claimed, so
  `trusted` means only code taken on trust.

## 0.8.76

- New rule `plain_exec_fns`: the executable functions of verified crates (`verify = true`) that Verus does not check (a
  body outside `verus!`, or `verifier::external`), one finding each unless the file is counted (`counted` globs, less
  `uncounted`), and one `note` line per crate: how many it holds, how many are in counted files, and what the number
  leaves out (`macro_rules!` that write a `fn`, derives, the build script).
- New rule `crate_classes`: every crate is in exactly one class, verified (its manifest), `proposer` or `trusted`; a
  crate in none or two, and an entry that decides nothing, is a finding.
- New level `note`: findings are printed as lines of a report (`note[<id>]: ..`) and never fail the run.

## 0.8.75

- `type_invariant_construction`: a judged type's name (a type with a type invariant, or a struct `guarded_fields`
  judges) that its crate declares more than once outside test code is a finding at each declaration, and no `allow`
  entry covers it. Before, `guarded_fields` silently judged no struct of such a name. The name stays judged meanwhile,
  and a declaration in test code no longer hides the one outside it.

## 0.8.74

- `type_invariant_construction`: `guarded_fields = true` also judges, for constructions only, every struct declared
  inside `verus!` with a ghost field (`ghost`/`tracked`, or `Ghost<..>`/`Tracked<..>`) or a field that is not `pub`,
  and no type invariant: a struct expression, `Self { .. }` or tuple-struct call outside `verus!` or in an unchecked
  function is a finding. A name its crate declares twice is not guarded. Parser: `TypeDef::in_verus`,
  `StructField::ghost`.
- `tcb_boundary` `require_tag`: `unique_in = "File"` (beside `items`) refuses an item that a row other than the cited
  one also lists, when that row's `File` cell names the same file: each trusted item rests on exactly one row. A type
  specification (`#[verifier::external_type_specification] struct ExT(T);`) is also listed by `T`.

## 0.8.73

- New rule `exec_proof_readability` (default level `warn`): in an exec function's body inside `verus!`, a `proof { }`
  block over `max_proof_lines` (10) code lines, an `assert .. by` with a braced proof body, and more than
  `max_reveals` (2) `reveal`/`reveal_with_fuel` calls are findings. `allow = [{ file, item, count }]` is a
  downward-only per-function baseline.

## 0.8.72

- New rule `plain_beside_trusted`: in a crate where some function is `external_body` (any spelling, `cfg_attr`
  included), each judged file that holds plain code (a function with a body outside `verus!`, or one marked
  `verifier::external` inside it) must be counted: match `counted` and not be in `uncounted`. Test code is not judged.

## 0.8.71

- `asserted_causes`: `together = true` judges all crates of the instance as one, for a library cut into crates whose tests
  go through the top one: a test of any of them names a cause, and a variant's fields come from the crate that declares it.

## 0.8.70

- `planted_controls_reached`: a method call `.f` no longer reaches an inherent method `f` (`impl Type { fn f }`)
  of a crate the caller's crate does not depend on (directly or through other crates); a trait's method `f` is still
  reached from any crate. A `.admit()` in one crate no longer marks another crate's unrelated `Emit::admit` as run.

## 0.8.69

- `ghost_trait_impl` with `verus_traits`: a renaming import written in a `macro_rules!` body (`use $p as X;`) is
  refused in a crate that reaches a trait declared inside `verus!` (the rename is invisible until expansion, so an impl
  could name the trait through it). `use T as _;` binds no name and is no longer refused.

## 0.8.69

- `asserted_causes`: a pattern owes only those of `fields` its variant declares, and a pattern inside `!matches!(..)` (what
  did not happen) may read less.

## 0.8.68

- `ghost_trait_impl` with `verus_traits`: the forms that would let an impl name a trait declared inside `verus!` by
  another name are refused instead of resolved: a renaming import of such a trait, or of anything to its name (`use`
  or `pub use`, any module, any crate; a `core::`/`std::`/`alloc::` original is not such a trait), and a second trait anywhere in the workspace
  with its name (every declaration of that name is reported).

## 0.8.68

- New rule kind `asserted_causes`: a check that returns a refusal has each of its causes (a `&'static str` const, a
  function returning one, a string literal in exec code) named by a test of its crate, and test code asserts the whole
  refusal: no `.is_err()`, no negated `.is_ok()` (direct or through a `bool` helper), no pattern of the refusal type that
  leaves out one of `fields`.

## 0.8.67

- `ghost_trait_impl`: an impl of a judged trait written in a `macro_rules!` body is refused when any use of the macro
  is outside `verus!` or in a crate without `verify = true` (Verus checks the expansion only inside `verus!` in a
  verified crate). A trait written as a macro variable counts as judged.

## 0.8.66

- `ghost_trait_impl` gains `verus_traits = true`: every trait a verified crate declares inside `verus!` is indexed,
  whatever it holds, so an impl of one must be inside `verus!` in a verified crate (verified code may rely on the
  trait's promises, and an impl Verus does not compile is not checked against them). An impl whose trait came through
  a renaming import (`use t::Port as P; impl P for X`) is now judged as an impl of the original; a rename of a
  `core::`, `std::` or `alloc::` path names no workspace trait.

## 0.8.65

- `forbid_type_pattern` gains `trait_signatures = true`: a type a trait method's declaration writes is part of the
  trait's contract, so a matching parameter or return type is accepted in that declaration and in an impl of the same
  method whose declaration (any file of the workspace) writes a matching type in the same position kind. A free
  function, an inherent method, an impl of a method whose declaration lacks the type, and fields, aliases, consts and
  statics stay judged. `TypeSite` records the trait a method declares or implements (`of_trait`, `in_trait_decl`).
- `forbid_type_pattern` gains `accept`: exact types that match a pattern but are accepted wherever they are written (an
  interface's own type, `Seq<Seq<Tensor>>`); a refused shape around one (`Seq<Seq<Seq<Tensor>>>`) is still found.

## 0.8.64

- `tcb_boundary` gains `unsafe_traits = true` (beside `forbid = ["unsafe"]`): an `unsafe trait` declaration whose body
  holds no other `unsafe` is accepted anywhere (the keyword only says who may implement it), and an `unsafe impl` of a
  trait the workspace declares that way is accepted only in a crate Verus verifies. Every other `unsafe impl`
  (`Send`, `Sync`, a trait declared elsewhere) and every unsafe block and fn stay refused. Without `forbid =
  ["unsafe"]` the option is a config error.

## 0.8.63

- `quarantined_syntax`: `modes` limits `patterns` to functions of the listed modes, so `choose` can be refused in
  spec and exec functions and allowed in proof functions. Code outside every function is always judged. The
  default is unchanged.

## 0.8.62

- `attributes` gains `public_only = true`: `forbid` then judges only the attributes on a `pub` item (a `pub` field
  or method included; `pub(crate)` and private items are left alone) and on an `impl` block. With
  `forbid = ["doc(hidden)", "cfg(feature)"]` it refuses a hidden or feature-gated public item.

## 0.8.61

- `crate_hygiene` gains `forbid_item_names = { pattern, help }`: the names a file gives things (its own file stem, its
  `mod` declarations, its `struct`, `enum`, `type` and `trait` definitions) may not match `pattern`. Function names,
  fields, locals and uses are not judged, so `fn new` stays free. For names that carry an era or a role the code no
  longer has (`legacy_store`, `NewEngine`, `plan_bridge.rs`).

## 0.8.60

- New rule kind `wall_clock_asserts`: an `assert!` may not bound a time read from the wall clock (`t.elapsed() < d`, or a
  name bound to one). Such a test fails on a busy host with the code unchanged. Lower bounds and poll loops pass.

## 0.8.59

- New rule kind `allow_reason_items`: the reason of an allow comment for one of `rules` may not name an identifier
  matching `names` (`hole_*`) that no function of the workspace defines. A baseline entry kept "until hole_x is
  discharged" is found when `hole_x` is deleted or renamed, instead of outliving it.

## 0.8.58

- New rule kind `typed_field_reads`: one finding per read of a chosen field of a chosen type (`fields = { RuleLaunch
  = ["uses"] }`), for a ratchet over the count. The receiver's type must be stated in the file (a parameter, `let` or
  closure type, `self` in the type's impl, or an element of a listed collection field, `elements = { launches =
  "RuleLaunch" }`; a view `x@` is its receiver); a read the file does not type is not counted, so the count is a floor
  and never a false alarm on a same-named field of another type. `tagged = "TRACK1-DELETE"` splits the reads of a
  function carrying that comment tag (`tagged_only = true` counts only those), so bridges get their own budget.

## 0.8.57

- `crate_hygiene` `forbid_identifiers.alias_sources = [globs]`: a predicate (a spec or exec function returning
  `bool`) defined in a file the globs match (judged or not) whose body tests a forbidden name (`x is Foo`, or a path `::Foo` in a match arm, `matches!` or a
  constructor; the name starts with a capital letter, so a module path `crate::foo` does not count) is an alias of
  that test, and so is a predicate there whose body calls an alias (three rounds); a per-kind table of another type
  is not. Each call of an alias in a judged file that can reach it (same crate, or imported from the alias's crate),
  outside the alias's own file, is a finding: a test the identifier check refuses cannot return under a neutral
  name (`spec fn latent_kind(k) { k is Mla }` called from family-free modules). Proof functions are not aliases. The
  instance's scope becomes the workspace (findings depend on other files), so it is not cached per file.

## 0.8.56

- `--allowed`: also print each finding an allow comment keeps out, at level `allow` (it never fails a run), its
  message ending `(kept out by the allow comment on line N: <reason>)`. A gate can then compare an `overridable`
  instance's baseline (its allow comments) across two revisions from the tool's own output, without reading the
  source itself.

## 0.8.55

- `report_unused_allow = true` (any instance; needs `overridable`): an allow comment naming the instance or its
  rule that keeps out no finding is itself a finding, so a baseline kept as `// verus-lint: allow(<id>): <reason>`
  comments beside the code only shrinks, as `report_unused_exclude` does for an `exclude` list. Skipped on
  `--changed` runs.

## 0.8.54

- `proof_reachable`: `premise_intros = true` (needs `witnesses`) derives the premise-intro category instead of
  hand-listed `allow` entries. A lemma whose only job is to build one of the theorem's open premises for the
  non-vacuity witness is accepted when its `ensures` is `P(params)` or `A ==> P(params)`, `P` is a premise (a
  witness root's `require_witness` `premises`, closed under top-level conjuncts) defined in the lemma's own file, the
  arguments are exactly the lemma's parameters, `A` names no premise, no root reaches it and every caller is
  witness-reached. Accepted intros print at warning level with their premise. An intro a root reaches is a finding
  (the theorem assumes premises, never constructs them), and so is a listed premise that names no spec function.
- The runner caps a finding's level at its instance's level instead of overwriting it, so a rule can print a
  warning-level line from a deny instance.

## 0.8.53

- `doc_link_targets` judges two more docs rustdoc renders: the doc of a public `broadcast group` (Verus's erasure
  keeps a stub of the group, so its doc renders, unlike its member lemmas' docs) and the doc of a variant of a public
  enum. A link there to a `spec fn` or `proof fn` broke `cargo doc` with nothing caught before it ran: a group's doc
  linking the closed spec fn it describes, and a variant's doc linking the spec fn its refusal checks. A `pub(crate)`
  or `cfg(verus_keep_ghost)` group, a private enum's variants and a variant's fields are still not judged.
- `doc_link_targets`'s ghost verdict no longer gives way to a plain function of the same name that the link cannot
  reach: a function not declared `pub` counts only in its own crate. A private `fn args_of` in two other crates hid
  a broken link to the spec fn `args_of`. A `pub` function anywhere, and every other plain definition, still count.

## 0.8.52

- Patterns (`tcb_boundary`'s `forbid` and tagged patterns, `quarantined_syntax`, `forbid_use_path`,
  `declared_premises`, `no_trivial_spec_body`, `forbid_path_in_external_body_ensures`) resolve renamed imports and
  type aliases. `use vstd::prelude::Tracked as T;` or `type T<A> = Tracked<A>;` and then `T::assume_new()` hid the
  call from a `Tracked::assume_new` forbid; now the name matches what it stands for. A rule sees the judged file's
  own renames and aliases plus every exported one (`pub`, `pub(crate)`, ..) of the workspace, so a re-export in one
  file and a use in another still match; chains resolve (`use Tracked as T; type U = T<u8>;`). A type alias stands
  for the head of a plain path target only (`type G = Vec<Ghost<u8>>` is a `Vec`). A renamed module covers the
  pattern's leading segments (`use a::b as X;` then `X::c` matches `a::b::c`). Resolution goes by name, not scope.
  The file-scope findings cache key includes the workspace's exported aliases.
- In a macro body a metavariable stands for any path segment of a pattern but the last: `$t::assume_new` and
  `<$t>::assume_new` match `Tracked::assume_new`, so a macro that builds a forbidden call from its argument is itself
  a finding. `$crate` is not a metavariable.
- `forbid_binder_type`: `premise_fns` (needs `roots`). Spec functions that are a theorem's premises without any root's
  `requires` naming them (a claim's antecedent `P ==> Q`, or the open premises a lemma proves it from) are judged and
  followed like a spec function a `requires` calls. An entry is `name` or `a::b::name`, the qualifier's segments in
  order among the defining file's path components (directories and file stem); a trailing `*` in the name is a
  prefix. An entry matching no spec function with a body is a finding.

## 0.8.51

- `proof_reachable`: `witnesses = [{ root, files }]` with `witness_config`. A required non-vacuity witness may reach
  the lemmas of its own `files` (they build its toy): those are not findings. A lemma outside them that only a
  witness reaches stays a finding, "reached only from witness `root`". Each witness root must be the `witness` of a
  `require_witness` instance in the `witness_config` TOML files, or that is a finding.

## 0.8.50

- New rule `proof_reachable` (workspace): every proof function in the instance's files is reached from a root (the top
  theorem) through calls, so a dead lemma is a finding. It shares `planted_controls_reached`'s call graph and name
  resolution, with every shipped function of any mode as a caller and ghost code counted (clauses, `proof { }`,
  `assert .. by`, `Ghost`/`Tracked`, function attributes, `broadcast use` items). A `broadcast group` or `macro_rules!`
  body outside functions is followed when a reached function names it; a module-level `broadcast use` is credited to
  any reached function of its file; no other code outside functions reaches anything. Roots (`roots`, required) are
  name globs or `path.rs::f` / `path.rs::Type::f`; a root naming no function is a finding. A trait impl's method is not
  judged (its trait's method is). Per-function `allow` baseline; an entry that keeps out no finding is a finding.

## 0.8.49

- Patterns (`tcb_boundary`'s `forbid` and tagged patterns, `quarantined_syntax`, `forbid_use_path`,
  `declared_premises`, `no_trivial_spec_body`, `forbid_path_in_external_body_ensures`) match a path whatever its
  generic arguments. A pattern was a run of consecutive tokens, so `Tracked::assume_new` did not match
  `Tracked::<u8>::assume_new()` and a forbid was bypassed by adding a turbofish. Now, at each `::` between two
  identifiers of a pattern, the source may give the earlier segment balanced generic arguments with or without a
  turbofish (`A::<T>::b`, `A::<T, Vec<U>>::b`, `A<T>::b` in a type); the pattern's first segment may be the self type
  of a qualified path (`<A<T>>::b`, `<x::A>::b`, but not `<A as Tr>::b`); and a call's turbofish before its
  parenthesis is skipped (`f::<T>(` matches `f(`). A pattern that writes generic arguments itself (`Seq<u8>`) still
  matches them as written. Imports and aliases are not resolved (`use x::Tracked as T;` then `T::assume_new()`).

## 0.8.48

- New rule `no_module_broadcast_use` (file): a `broadcast use` item at module scope (directly in a `verus!` block or a
  `mod` body) is a finding. It puts the named lemmas' `ensures` into every query of every function of the module,
  read or not; inside a function body, a `proof { }` block or an `assert .. by { }` it reaches only that proof and
  passes. No parameters; files that keep a module-level use on purpose go in the instance's `exclude`.

## 0.8.47

- New rule `planted_controls_reached` (workspace): an exec function that a planted negative control guards must run from
  an entry point through code outside tests. A planted control (a cargo feature such as `mut-x`, run by verus-mutants)
  shows a check refuses its defect, not that the program ever runs the check: a verified check whose control passes can
  have no caller but its tests.
  - Judged: an exec function outside test code with a `cfg`, `cfg_attr` or `cfg!` naming a control feature (`features`,
    globs, default `mut-*`) on it, on an enclosing item or in its signature or body (a nested function carries its
    own; a `cfg_attr` applying only lint levels or docs does not count), or, with `sites` (verus-mutants files or directories), named by an `[planted_features.expect]` entry
    (`"path.rs::f"`, `"path.rs::Type::f"`, `"path.rs::Trait::f"` for the trait's method and its impls' methods in that
    file, `{ site = .. }`, or an array of these; a `by = "compiler"` site does not count). A site that names no function
    of its file is a finding.
  - A `cfg` is read with controls, `test`, `[ast] test_features` and `dev_features` (globs of features only
    development builds turn on) off: code it removes is test code when the test and development options keep it,
    planted code otherwise; planted code is neither judged nor a caller. It applies to what Rust's grammar delimits:
    a `let` to its `;`, a brace item to its body's `}` and another item to its `;`, a block-like expression to its
    last `}` (`if` through `else`; a brace pattern in an `if let`, `while let` or `for` head is read to its `=` or
    `in` first), a match arm to its block body's `}` or to the `,` ending its body (commas in
    closure parameters and generic arguments are inside), an element to its `,`; a `cfg` on an out-of-line
    `mod name;` applies to the files it compiles.
  - Run: entry points (`main`, `roots` globs, `extern`, `no_mangle`/`export_name`, `proc_macro*`, methods of impls of
    traits the workspace does not define), then every function a mention in run code resolves to: `f` alone reaches
    the file's own free functions `f` and what its `use` items import as `f` (with neither, every free `f` under a glob
    import or in a `macro_rules!` body, else nothing), `.f` methods, `Q::f` the functions whose impl type, trait,
    module, `#[path]` name or crate is `Q` (or a `type` alias target of `Q`), and every function `f` when none answers to
    `Q` or a module or crate `Q` re-exports `f` or a glob by a `pub`/`pub(..)` `use`. Run code is a running function's body, signature and own outer attributes, and code outside every function
    (any identifier; not a `use` item or a `mod` name; of attribute strings, only serde's function keys). Spec and proof
    functions and ghost code inside `verus!` (clauses, `proof { }`, `assert`/`assume`, `let ghost`/`let tracked` with
    any pattern, `Ghost(..)`/`Tracked(..)`) call nothing. A function nested in another's body is free, never a method.
    `use .. as` renames count in their own file, outside test and planted code; `pub use .. as` renames count in every
    file. A bare name a parameter or `let` pattern binds (not a struct pattern's field name), from the end of the `let`
    to the end of its block (an `if let`/`while let`: its body), names the binding when it is not called.
  - Test code never calls: `[ast] test_files`, `test_callers` globs, `#[cfg(test)]` items and statements,
    `test_features` code, `#[test]`-attributed functions.
  - The finding says whether nothing or only tests call the function, or names the unrun functions its callers' chains
    stop at. `allow = [{ file, item, reason }]` (reason required; `Type::f` or `Trait::f` for a method) is a per-function
    baseline; an entry that keeps out no finding is itself a finding. The limits of name and path resolution are in the
    module docs.
- `Workspace::gated_module_files(gated)`: the files an out-of-line `mod name;` compiles when `gated` holds for the
  declaration (with the declaring file); `cfg_test_module_files` is built on it.
- `match_delim`, `match_open`, `split_commas`, `verus_bodies` (of `no_feature_cfg_in_verus`) and `workspace::listed` are
  shared inside the crate.

## 0.8.46

- `ghost_trait_impl` takes `contracts = true` (default false): a verified crate's trait also counts when it declares an
  exec method (`exec fn` or no mode) with a `requires`, `ensures`, `returns` or `no_unwind` clause, with or without a
  default body. An impl that defines such a method (a required one, or an override of a default) is refused when its
  crate is not verified or when it is written outside `verus!`: it is plain Rust and nothing checks it against the
  contract. The finding names the trait, its file and line and the first such method;
  the fix is the impl inside `verus!` in a verified crate (an `external_body` method where the contract is trusted).
  An impl that keeps a verified default passes; an impl missing ghost items keeps the E0046 finding. Test code follows
  the runner's `tests` key as before.
- `ghost_trait_impl` takes `allow = [{ file, impl }]`, a per-impl baseline: `impl` is `<Trait> for <Type>` (last
  identifiers; `..` for a self type with none, such as a tuple). It keeps out only the contract finding, never the
  E0046 one; an entry of a judged file that keeps out no finding, or more than one impl, is itself a finding, so the
  list only shrinks and names one impl per entry. Known limits (documented): impls generated by `macro_rules!` bodies
  and traits imported under another name are not judged.
- New parse fact: `TraitInfo::contract_fns`. The parse cache format is now 3.
- `ghost_trait_impl` refuses an unknown parameter with serde's message (``unknown field `x` ``).

## 0.8.45

- `quarantined_syntax` takes `variants = [{ type, variant }]`: an enum variant named only where allowed, in every
  spelling that reaches it: `Type::V` (path-qualified too), `N::V` for a name `N` standing for the type anywhere in the
  workspace (a `use .. as N` rename or a `type N = ..` alias naming it, transitively), `Self::V` in a function of an
  `impl` of one of those names, and a `use` importing the variant by name (`use ..::Type::V`, `use ..::Type::{V}`, with
  or without `as`) or by glob (`use ..::Type::*`). The instance's scope is then the workspace.
- `quarantined_syntax` `allow` entries also name a `const` or `static` item holding the site, outside any function.

## 0.8.44

- `no_feature_cfg_in_verus` closes the second review (the forks the outer check missed):
  - a crate's default features (`[features] default`, with the features they turn on) are on in the checked run and
    off in a build without default features: one named under `not(..)` is refused at every site even when allowed,
    and one named inside a `verus!` body at all;
  - in a file holding verified code, every `cfg`, `cfg_attr` and `cfg!` outside the `verus!` bodies is judged against
    `outer_allow_features`; in the rest of a compilation unit holding verified code (a crate root's module tree; an
    integration test or a binary is its own unit), so are those on `use`, `type`, `extern crate` and macro
    invocation items (not `compile_error!`) and every one inside a `macro_rules!` body: a `use` swapped under a
    feature makes a verified caller call another function;
  - holding verified code is followed through nested modules, a module file's own `#![cfg]`, `#[path]`,
    `cfg_attr(.., path = ..)` (every candidate file), `include!`, and a path-spelled `::vstd::prelude::verus!`;
  - `allow_cfgs` (optional): every cfg name with no feature a judged predicate reads (`test`, a build script's custom
    cfg) must match it;
  - a `cfg_attr`'s predicate and the `cfg`s it applies are judged; its other attributes are not (`allow(..)` names no
    feature).

## 0.8.43

- `require_witness`: a `trusted` name matches only a ledger row's leading name (the first backticked span of its
  cell), so a name mentioned later in a cell (`` `exp_facts()` (read by `hole_x`) ``) is not a row.
- `type_invariant_construction`: an unreadable macro body in the type's module that reaches a field a macro argument
  names (`$s.$f`) or a positional field (`$s.0`) fails closed (a range `0..$n` is not a field access); a `&'a mut self`
  receiver counts as `&mut self` for destructuring.

## 0.8.42

- `require_witness` takes `trusted` with `trusted_ledger = { path, columns }`: premises the witness may require like
  `assumed` ones that are permanent trusted facts, not open holes (a fact about the real exponential no verifier can
  define). Each must be a row of the trust ledger (a backticked span, `()` dropped, in one of `columns` of a table in
  the markdown file or directory `path`); a name the ledger does not hold, or also in `assumed`, is a finding.
  `assumed` keeps its meaning, so a project can count only `assumed` names as open holes.

## 0.8.41

- `type_invariant_construction` closes the second review's bypasses:
  - field writes through patterns: a `ref mut` binding of a place through a field of the type, and a struct,
    tuple-struct or variant pattern naming the type (or `Self`) that binds a field, matched against `self` in a
    `&mut self` method, a `&mut` borrow or a `&mut` parameter, or binding by `ref mut`; enum variant fields too;
  - a positional field write counts on a parameter whose type names the type, not only on `self`;
  - an unreadable macro body that uses `Self` or a field name after a `.` in the type's module fails closed, and a
    `macro_rules!` definition is judged even inside `verus!`;
  - `cfg_attr` is expanded: a derive or an `external_body` it applies counts;
  - a field visible outside the type's module (`pub`, `pub(crate)`, ..) is a finding;
  - `into_iter` is no longer a built-in read-only method (on a `&mut` field it hands out `&mut` items).
- New parse facts: `ParsedFile::pattern_binds` (`PatternBindInfo`, `Scrutinee`), `FnInfo::cfg_attrs`,
  `TypeDef::cfg_derives`, `StructField::restricted`, `FieldUseInfo::base`, `UnparsedMacroInfo::dotted`. No existing
  rule reads them.

## 0.8.40

- `no_feature_cfg_in_verus` also judges cfg around verified code: a `#[cfg(..)]` or `#[cfg_attr(..)]` on a `verus!`
  invocation, on an inline `mod` whose body holds a `verus!` invocation, or on an out-of-line `mod name;` whose file
  (`name.rs`, `name/mod.rs` or its `#[path]`) holds one, and a module file's own inner `#![cfg(..)]` when the file
  holds one. Each feature such a site names must match the new `outer_allow_features` (default: `allow_features`):
  gating a whole block or module is how optional verified items stay out of a build, so the list names the features
  the shipped build is refused. Before, a `#[cfg(feature = "release")] verus! { .. }` beside its `not(..)` twin passed.

## 0.8.39

- `type_invariant_construction` closes bypasses found in review:
  - macro arguments separated by `;` (`vec![T { .. }; n]`) and a pattern-taking macro's scrutinee and guard are read;
    every path in macro arguments counts, whatever its case; a macro whose arguments do not parse (a `macro_rules!`
    body, a macro with its own syntax) and that names a type with a type invariant is a finding (fail closed);
  - names for a type are resolved over its whole crate (`use .. as` renames and `type` aliases in any file,
    transitively, lowercase ones included), and a variant imported by `use E::V` resolves to `E`; a glob import of an
    invariant enum's variants is a finding;
  - field writes are findings: in the type's module or below, outside checked `verus!` code, an assignment (plain or
    compound) through one of its fields, a `&mut` borrow of one, or a method call on one other than a read-only one
    (built-in list plus `read_methods`); a positional field counts only on `self`;
  - a function nested in an unchecked one is unchecked;
  - a derive of one of `forbid_derives` (default `Default`, `Deserialize`) on the type is a finding.
- New parse facts: `ParsedFile::field_uses` (`FieldUseInfo`) and `ParsedFile::unparsed_macros`
  (`UnparsedMacroInfo`); `ExprPathInfo::in_verus`.

## 0.8.38

- New rule `no_feature_cfg_in_verus` (file): a `#[cfg(..)]` or `#[cfg_attr(..)]` (inner or outer) or a `cfg!(..)` inside
  a `verus!` body whose predicate names a cargo feature (`feature = "f"`, inside `not`, `any` and `all` too; for
  `cfg_attr`, anywhere in its arguments) outside `allow_features` (globs: `*` at either end) is a finding. Verus checks
  one feature set per run, so a feature-selected item or branch inside verified code gives a build with the feature
  a body no run without it checked. A `cfg` outside every `verus!` body, or on the `verus!` invocation itself, and a
  predicate with no feature (`test`, `verus_keep_ghost`) are not judged.

## 0.8.37

- New rule `type_invariant_construction` (workspace): Verus checks a `#[verifier::type_invariant]` only at constructions
  inside `verus!` code it verifies, so a plain-Rust construction in the same module skips it. The rule finds every type
  with a type invariant by its own declaration (an inherent impl function with one of `type_invariant_attrs`, anywhere in
  the workspace) and refuses each unchecked construction of it in its crate: a struct expression, a tuple- or
  unit-struct path or an enum variant (also through `Self`, a `use .. as` rename or a `type` alias), outside `verus!`
  or in a function with one of `unchecked_fn_attrs` (default `verifier::external_body`, `verifier::external`).
  `allow = [{ file, item, count }]` is a downward-only ratchet per function.
- New parse fact `ParsedFile::constructions` (`ConstructionInfo`): struct expressions and capitalized paths used as
  values or callees, with whether they sit inside `verus!`; the comma-separated expression arguments of a macro call
  count, a pattern-taking macro's (`matches!`) do not.

## 0.8.36

- `doc_link_targets` judges which features plain `cargo doc --workspace` turns on by resolving them as cargo does:
  every member's `default`, closed under `[features]` lists (`f`, `dep:d`, `d/f`; `d?/f` judged on) and the
  `[dependencies]`/`[build-dependencies]` edges between members (top level and per target, `workspace = true` read
  from `[workspace.dependencies]`, an optional one only once a turned-on feature enables it). It no longer counts a
  feature on because another manifest names it: a member's non-default feature forwarding to it (`f = ["a/f"]`),
  a `required-features` list or a dev-dependency turns nothing on.

## 0.8.35

- `doc_link_targets` refuses what rustdoc's `private_intra_doc_links` refuses: a link in the doc of an exported item
  (a top-level `pub` item of a public module file, a `pub` method of a public type, a public field, an impl of a
  public type, or the module's inner doc) whose target resolves to an item that is not `pub` (private, `pub(crate)`,
  `pub(super)`, `pub(in ..)`). It resolves `name`, `self::name` and `crate::m::name` among the module's top-level
  items (a named import of the name, a macro, test-only, ghost or feature-off definitions pass), and `Owner::member`
  for a type the workspace defines once at the top level of the linking file (non-`pub` inherent exec methods and
  fields; a trait method or variant of that name passes). Links inside inline modules are not judged.
- A module a `macro_rules!` of its parent declares `pub` (a macro body emitting `pub mod $x`, no non-`pub` or
  ghost-only or test form, invoked with the name) counts as public, so its files' docs are judged.

## 0.8.34

- `doc_link_targets` finds three more shapes rustdoc refuses: a link to an item defined only under
  `#[cfg(feature = "f")]` (or in a module so gated) for features `cargo doc --workspace` leaves off (not reached from
  the crate's `default`, named by no other workspace manifest outside dev-dependencies); a bare single-segment name
  that no item, import or identifier token of the workspace has and that is no primitive, standard-prelude item,
  standard macro or dependency crate (skipped in a file with a glob import from outside the workspace, except the
  new `closed_globs`, default `vstd::prelude`); and links in docs of public fields of public structs and of impls
  of public types or traits, which it now judges. Docs of items compiled out by an off feature are not judged.

## 0.8.33

- New rule `doc_link_targets` (workspace): an intra-doc link (`[`path`]`, `[text](path)`, `[label]: path` in a `///` or
  `//!` comment, outside code and test code) is a finding when it names a Verus ghost item rustdoc never sees (the
  name's only definitions are `spec fn`/`proof fn`; or `Owner::name` where every function `name` of `Owner` is
  ghost), or when a local path (`crate::`, `self::`, `super::`, a workspace crate) names something the workspace's code
  no longer mentions at all. Conservative: any other link passes. `external_roots` (default `std`, `core`, `alloc`,
  `vstd`) are never judged.

## 0.8.32

- New rule `premise_hygiene` (workspace): in each spec fn matching `names` (`premise_*_at`), a parameter that is not
  of a `record_types` type and appears in the conclusion (after the body's first top-level `==>`) but not in the
  antecedent is a finding (the premise would claim its conclusion for every value of it). `bundle = { fn, forbid,
  allow }` refuses a call matching `forbid` (`*_facts`) in the body of the named function unless `allow` lists it.
  `baseline = [{ file, item }]` keeps out functions; an unused entry is a finding.

## 0.8.31

- `forbid_binder_type` takes `roots` (theorem names): only the quantifiers a root's `requires` reaches are judged, written in
  the `requires` or in a spec function it calls (transitively, by name).

## 0.8.30

- `named_items`' md registry takes `columns` (the first a table has names the functions, as trust rows write `Items` or
  `Function`), replacing `column`.

## 0.8.29

- New rule `named_items` (workspace): every `uninterp spec fn` (`uninterp = true`, default) and every `spec fn` whose
  name matches `names` (globs, such as `premise_*`), in the instance's files outside test code (with `verified_only`,
  default true, only crates with `[package.metadata.verus] verify = true`), is named by exactly one entry of
  `registry`. `kind = "toml"`: each `.toml` file under `dir` lists names in `names = [..]`; a name matching no function
  is a finding. `kind = "md"` with `column`: each `.md` row file names the functions backticked in that column.
  `baseline = [{ name, owner }]` keeps out unnamed functions; a baseline name that is named or matches nothing is a
  finding.
- `Workspace::list(dir, ext)`: the files under a directory with an extension, in-memory files first.

## 0.8.28

- `require_witness` takes `refuse_empty_seq = true` (default off): a premise call in the witness's `ensures` with an
  empty sequence literal argument (`seq![]`, `Seq::empty()`, `Seq::<T>::empty()`) is a finding, since a premise over a
  sequence holds of the empty one for no reason. `empty_seq_ok` lists premises for which the empty sequence is the real
  value.

## 0.8.27

- New rule `scoped_calls`: each call of a name in `calls` (a turbofish call counts; a definition does not) sits inside
  a closure that a `within` wrapper runs. The closure is either a direct argument of a wrapper call, or bound by
  `let name = |..| ..` with every other mention a direct wrapper argument; otherwise the call is a finding, which names
  the escaping line (`None => call()`). `carriers = [{ file, item }]` may make the calls anywhere in their body, and a
  call of a carrier is judged in turn. `allow = [{ file, item }]` is a per-item baseline; an unused entry is a finding.
- `ClosureInfo` gains `end`, `arg_of` (the call a closure is a direct argument of) and `bound_to` (the local a `let`
  binds it to).

## 0.8.26

- `pinned_uninterp_keys` counts a turbofish call (`named::<T>(comm, rank)`) in a trusted declaration's `ensures` as
  a call, so a generic uninterpreted function pinned that way is keyed. Before, only `name(` was a call, and such a
  pin was skipped. A trusted declaration of any mode (an `external_body` proof fn included) pins, as before; a test
  now covers it.

## 0.8.25

- New rule `forbid_binder_type`: a quantifier binder (`forall|x: T|`, `exists`, `choose`) whose written type names
  one of `types` (anywhere, `LoggedStore<PagedKv>` names both), or is a type parameter in scope (function, `impl`,
  `trait`) bounded by a trait whose last segment is in `bounded_by` (inline or in a `where` clause), or, with
  `untyped = true`, has no written type, is a finding. `guards = [{ type, any_of = [[names..]..] }]` allow a binder
  of `type` when the body is `A ==> B` and the `&&`/`&&&` conjuncts of `A` call every name of one set with the binder
  among the arguments. `allow = [{ file, item }]` is a per-item baseline; an entry that keeps out no finding is a
  finding. Each message starts with `<file>::<item>: binder `..``.
- `require_witness` takes `exec = true`: the witness may also be an exec `fn` inside `verus!` under the same form
  rules (free, a body, no type parameters, parameters, `requires` beyond `assumed`, `external*`/`cfg` attributes or
  `admit`/`assume`), each `while`, `loop` and `for` with `decreases` in its header. Default off.
- `ParsedFile` gains `quantifiers` (`QuantInfo`: binders with written type, its identifiers and, for a type
  parameter in scope, its trait bounds; the guard's calls; the enclosing function).

## 0.8.24

- New rule `pinned_uninterp_keys` (workspace): an `uninterp spec fn` of the instance's files with a parameter whose
  type is in `int_types` (default the primitive integers, `nat` and `int`) that a trusted declaration's `ensures`
  calls (a function with one of `attributes`, default `verifier::external_body`; an `axiom fn`; a trait method with
  no body), outside test code, needs exactly one key note in `ledger`: a line ``Key `f(p1, ..)`: p1 minted by
  `Item`; p2 index.`` naming its parameters in order and, for each integer one, its origin (`minted by `Item``,
  whose last segment names a function of the workspace; `content`; `index`; `caller-chosen (open: ..)`). A missing,
  duplicate, mismatched or stale note, an integer parameter with no or an unknown origin, `caller-chosen` without
  `(open: ..)` and `minted by` naming no function are findings.

## 0.8.23

- `quarantined_syntax` takes `allow = [{ file, item }]`: a `patterns` finding inside the function `item`
  (the innermost function whose lines hold the site; a method is `Type::name` or its bare name) of the
  exact workspace path `file` is kept out. An entry that keeps out no finding of its file is a finding
  (`allow entry `<item>` keeps out no finding`), so a per-symbol allowlist only shrinks. `exclude` stays
  the per-path allowlist.

## 0.8.22

- `no_duplicate_pub_type_name` takes `traits` (default `false`): when set, a `pub trait` counts like a `pub
  struct`/`enum`/`type`, so a trait cannot share a name with a type or trait of another crate (Verus `ghost`
  structs were already counted as structs). Off by default, so existing configs report nothing new.

## 0.8.21

- New rule `forbid_item_names`: functions whose name matches a glob (`fns = [{ name = "lemma_*_def",
  broadcast = true }]`, optionally only `broadcast` ones) and `broadcast use` items whose path's last
  segment matches a glob (`broadcast_uses = [{ path = "group_*_defs", module_scope = true }]`,
  optionally only outside a function body). Each message starts with a stable per-item key
  (`<file>::<fn>`, `<file>::broadcast use <path>`), so a diff-scoped run matches findings per item.
- `heavy_open_spec` gains `open_crate = true`: also judge `pub open(crate) spec fn` (its body
  unfolds in every proof of its crate). Default off.
- `FnInfo` gains `open_crate` and `broadcast`; `ParsedFile` gains `broadcast_use_items`
  (`BroadcastUseInfo`: line, column, paths, whether inside a function body).

## 0.8.20

- `crate_hygiene` gains `verified_needs_verus`: a crate whose manifest sets
  `[package.metadata.verus] verify = true` must hold, outside test code, a `verus!` block or an
  item compiled only for Verus (`#[cfg(verus_keep_ghost)]`, a facade's ghost re-exports). A crate
  with neither counts as verified while `cargo verus` checks nothing in it; the finding names the
  crate and its manifest. The planted-control guard `cfg(all(feature = "mutant",
  not(verus_keep_ghost)))` names the flag only negatively and does not count.
- `CrateInfo` gains `verified` (the manifest's `[package.metadata.verus] verify = true`).

## 0.8.19

- `require_witness` gains `assumed` (default none): premises the witness may require instead of
  stating, for named facts no proof can discharge but the release discloses (a mathematical fact
  the verifier cannot define, such as the exponential's). Each `requires` conjunct of the witness
  must be a call to a listed name; any other conjunct, or a clause with a top-level `==>` or `||`,
  is still a finding. An assumed name is not asked of the witness's `ensures`.

## 0.8.18

- `[ast] test_features` (default none): Cargo features whose gated code is test code. An entry is
  `<crate>/<feature>` (that crate's feature only) or `<feature>` (the feature of every crate). An
  item under `#[cfg(feature = "x")]`, or under `#[cfg(any(test, feature = "x", ..))]` with every
  feature listed for its crate, joins its file's test spans; a `mod` declared that way makes its
  file, and every file under its directory, a test file, like `#[cfg(test)] mod`. Any other cfg
  (an `all(..)`, a non-feature alternative, an unlisted feature) is unchanged. List only features
  no normal build enables (development-only test support).
- The parser records feature-gated spans (`ParsedFile::feature_spans`) and module features
  (`ModDecl::cfg_features`); `Workspace::apply_test_features` applies the list after loading, so
  one parse cache serves every config. The parse-cache format is bumped, and the findings-cache
  key includes the list.

## 0.8.17

- New rule kind `require_witness`: a theorem counts only with a checked witness that its premises
  can hold of one concrete value outside a degenerate family. `theorem` and `witness` name the two
  functions (each defined once in the included files); the witness is a free `proof fn` with a
  body and no `axiom`, `external*`, `cfg`/`cfg_attr`, type parameters, parameters, `requires`,
  `admit(..)`, `assume(..)` or `assume_specification`. Its `ensures` states each conjunct of the
  theorem's `requires` (each must be a call to a named predicate) and each name in `premises` as
  a top-level conjunct call, and `x != <distinct_from>()` with `x` an argument of one of those
  calls. Conjuncts split at `,`, `&&` and `&&&`, through parentheses and into an `exists|..|`
  body; a clause with a top-level `==>`, `<==`, `<==>`, `||` or `|||` states none.
- `FnInfo` gains `requires` (the `requires` clause's tokens) and `axiom` (declared `axiom fn`).

## 0.8.16

- New rule kind `repr_c_mirror`: a host struct that mirrors a device table or an FFI struct pins
  its layout. Mirrors are listed in `structs` (`"<workspace-relative file>.rs::<Name>"`; an entry
  naming no struct is a finding, so the list stays exact) or are every struct in a file matching
  a `require_all_in` glob. Each needs `#[repr(C)]` (`repr(C, align(N))` counts) and a size
  assertion in a `const _` item of its file (`const _: () = assert!(core::mem::size_of::<Name>()
  == N);`, any path to `size_of`; a `const _: () = { .. };` block may hold several asserts); with
  `offsets = true`, an `offset_of!(Name, field)` inside such an `assert!` for every field (tuple
  fields `0`, `1`, ...).
- `TypeDef` gains `repr`: the identifiers inside the item's `#[repr(..)]` attributes.

## 0.8.15

- New rule kind `heavy_open_spec`: a `pub open spec fn` (visibility exactly `pub`, inside
  `verus!`; `pub(crate)`, `open(crate)`, `closed`, trait and trait impl methods pass) that is not
  `#[verifier::opaque]` is a finding when its body has a `forall` or `exists`, more than
  `max_lines` (default 10) lines carrying code (blank and comment-only lines do not count), more
  than `max_conjuncts` (default 4) `&&&` bullets at the top level, or, when its name is a struct
  invariant (`wf`, `inv`, `wf_*`, `inv_*`, `*_wf`, `*_inv`), more than `max_inv_conjuncts`
  (default 3) top-level conjuncts (`&&&` bullets, or `&&` operands in a body without bullets).
  The message is `<file>::<fn>: heavy open spec (<criteria>)`, `<file>::<Type>::<fn>` inside an
  `impl`, so diff-scoped runs can key findings per function. With `overridable = true`, an allow
  comment with a reason keeps a function out.
- `FnInfo` gains `declared_pub` (visibility written exactly `pub`) and `open` (`open spec fn`).

## 0.8.14

- New rule kind `forbid_member_or_str`: configured names may not be read as a field or method
  (`members`: `.rms_norm_eps`, `.rms_norm_eps()`; `..name` is a struct update or range, not a
  read) nor spelled as a string literal (`strings`: `"rope_theta"`; a string a single `:` follows
  is a map key and passes). `pending` lists workspace-relative files that still read a name:
  their findings are not reported, and a pending file that reads none is a finding (drop it), so
  the list only shrinks. The instance's `include`/`exclude` choose where the names may be read.

## 0.8.13

- `tcb_boundary`: `require_tag` takes `items`, a list of column names (`items = ["Items",
  "Function"]`). With it, the item a tagged match belongs to must be listed in the cited row, not
  only the row exist: a backticked span in one of those columns of the row's tables (a directory
  ledger's row file; in a file ledger, the rows whose first cell names the row) must name it. The
  item is the innermost function holding the match, or, for an attribute, the function or item it
  sits on. A method is listed by `Type::name` or `Trait::name` (or a path ending in either), or by
  a bare `name` in a cell that also names its type or trait (the `Type` (`a`, `b`) form); a free
  function by `name` or a path ending in `::name`. So a `Trust row` comment alone no longer trusts
  a new function: the row's reviewed text must name it. A row with none of the columns is a
  finding too. Each finding names the item, the row and the row's file. `FnInfo::line` is
  documented as the `fn` keyword's line (it never included attributes).

## 0.8.12

- `capability_hygiene`: an array `[T; N]` is a plain item exactly when its element `T` is one
  (a scalar, the struct's type parameter, a `ghost_wrappers` type, a plain value, or such an
  array, recursively). A struct holding a `[u64; 64]` table may be `Copy`: copying it copies
  scalars and grants nothing. An array of a capability (`[Tracked<HostPerm>; 4]`, nested
  `[[Tracked<HostPerm>; 2]; 2]`) or of a non-plain type (`[DevAddr; 2]`, `[&'static u64; 2]`)
  still makes neither.

## 0.8.11

- Markdown ledgers: a table row may span several lines. A line right after a row line (or one
  of its continuation lines) that is not blank and is indented deeper than the row's first line
  continues the row, joined with one space. So a long prose cell can hold one sentence per line,
  and two changes to different sentences of one row touch different lines instead of
  conflicting. `tables` and every rule that reads a ledger (`tcb_boundary`'s ledger and tags,
  `restricted_constructors`, `declared_premises`' `row_patterns` and `named_in.line`) see the
  joined row; its line number is its first line's. Library: `ledger::logical_lines`.

## 0.8.10

- `--parse-cache DIR`: a content-addressed cache of parsed files and of file-scope rule
  findings, for callers that lint many near-identical trees (a suite of negative controls that
  each plant one change into a copy of a workspace). An entry's name is the SHA-256 of all the
  inputs of its result: for a parse, the file's path, test-file flag and bytes; for findings,
  that plus the file's crate (name and directory), the final test-file flag, the `test_files`
  globs and every enabled instance's config. Both also hash the running executable, so a
  rebuilt binary never reads an entry another build wrote. There is no expiry and nothing to
  invalidate; an unreadable entry is a miss. Findings are the same with or without the cache.
  The summary line reports hits and misses. Library: `ParseCache`, `Workspace::load_with`,
  `RunOptions::cache`; the parsed facts and `Diagnostic` implement `Serialize`/`Deserialize`.
- `capability_hygiene`: a field of a `ghost_wrappers` type (default `Ghost`) counts as plain,
  so a value struct with scalar and `Ghost<_>` fields may be `Copy`/`Clone`. Ghost data is
  spec-only and erased, so the copy grants no authority. `Tracked<_>` fields still make a
  struct non-plain, and a tracked permission inside a ghost wrapper still makes a capability.

## 0.8.9

- `no_cfg_on_proof_block` is now `no_cfg_on_ghost_stmt` and also covers `let ghost` and
  `let tracked`: Verus ignores a `cfg`/`cfg_attr` on any ghost statement, so two cfg'd
  `let ghost` twins both stay in the normal build and the second shadows the first. Exec `let`
  stays allowed. The parsed fact `ParsedFile::cfg_proof_blocks` is now
  `ParsedFile::cfg_ghost_stmts` (`CfgGhostStmt`, with the statement kind in `stmt`).

## 0.8.8

- New rule `no_cfg_on_proof_block`: refuses a `#[cfg(..)]` or `#[cfg_attr(..)]` attribute on a
  `proof { }` block expression or statement. Verus ignores it there, so the block is verified in
  every configuration, and a planted control guarded that way passes for the wrong reason.
  Attributes on items and on `let` statements stay allowed. No parameters.
- Parsed fact: `ParsedFile::cfg_proof_blocks`.

## 0.8.7

- `no_duplicate_pub_type_name` takes `reserved`, a list of name globs (`Planted*`): a `pub struct`,
  `enum`, `type`, `trait` or top-level `union` whose name matches one is refused even when it is
  defined once, and the message names the pattern. Keeps names free for code a lint's negative
  controls plant into a copy of the workspace, so a real type never collides with a planted one.

## 0.8.6

- New rule `forbid_trusted_producer`: no unchecked code produces a value of a listed type
  (`types`, identifiers), so a proof token whose only producer is a verified function cannot be
  forged. Refused: (a) a trusted function (`attributes`, default `verifier::external_body` and
  `verifier::external_fn_specification`) whose return type mentions a listed type at any depth
  (`Tracked<T>`, `Ghost<T>`, tuples, references, `Self` in an `impl` of the type); (b) an
  `assume_specification` whose return type mentions one; (c) an unchecked constructor
  (`constructors`, default `Tracked::assume_new` and `Tracked::assume_new_fallback`) whose generic
  arguments name a listed type, or that is used in a function whose signature or any `let` type
  annotation names one; (d) a generic forger: a trusted function, `assume_specification` or
  function using an unchecked constructor that returns `Tracked<X>` (`wrappers`) or `tracked X`
  for its own type parameter `X`. Renames and `type` aliases of a listed type anywhere in the
  workspace count as the type.
- Parsed facts: `FnInfo::type_params`, `FnInfo::output_tree`, `FnInfo::output_tracked`, and
  `ParsedFile::assume_specs`, `ParsedFile::expr_paths`, `ParsedFile::let_types`.

## 0.8.5

- `declared_reads`: two kinds of out-of-crate read need no `reads` entry, because a crate-selection
  tool already sees them. A read into a crate the reader depends on: the target's owning crate (the
  deepest workspace crate directory holding it) is a path dependency of the reader (normal, dev,
  build or target-specific; `path = ..`, or `workspace = true` resolved through the root
  manifest's `[workspace.dependencies]`). A read of a `workspace_inputs` path (new parameter:
  workspace-relative files or directories, such as `Cargo.toml`, whose change already selects every
  crate) that no crate directory holds. A finding inside another crate names that crate as the
  alternative to an entry.

## 0.8.4

- New rule `declared_reads` (workspace scope): a crate declares every file outside its directory
  that it reads by a literal path, in its manifest's `reads` list (`table`, default
  `package.metadata.coral`; `key`, default `reads`; entries relative to the crate directory, each
  covering a directory and everything under it). It sees a path built from `CARGO_MANIFEST_DIR`
  (`env!`, `option_env!`, `std::env::var`/`var_os`) joined with the path-like string literals of
  the same statement, and the literal argument of `include_str!`, `include_bytes!` and `include!`,
  resolved relative to the source file. Cargo records no dependency edge for such a read, so a
  tool that selects crates from the dependency graph would otherwise miss the reader. The finding
  names the directory to add. A path assembled across statements or held in a variable is not
  seen.

## 0.8.3

- The workspace walk enters dot-directories (only `target`, `.git` and `skip_dirs` are skipped).
  A file there is compiled when a `#[path]` module points at it, so every rule now judges it;
  before, such a file was never read. Ignore files (`.gitignore`, `.ignore`) still hide nothing.

## 0.8.2

- CI builds with the toolchain `rust-toolchain.toml` pins (1.100.1, with rustfmt and clippy), so a new
  stable clippy can no longer turn main red without a change here.
- Code fixes for clippy 1.100: `cli::main_with` and `cli::run_args` drop a bare `#[must_use]`
  (`ExitCode` is already must-use; `double_must_use`), and tests that asserted emptiness now print
  the value on failure (`assert_is_empty`).

## 0.8.1

- New rule `declared_premises` (workspace scope): each included file (a crate's claim module)
  declares `pub const PREMISES: &[&str] = &[..]` (`name`) with at least one entry; every entry is
  a row of the ledger (`ledger`: files or directories of `.md` files; `row_patterns`: regexes
  whose group 1 is a row name); and every `require` premise is declared when any of its
  conditions holds for the file's crate: a token pattern in the crate's `src/` (`source`), a
  dependency in its manifest (`dependency`), or its directory named in a ledger file, optionally
  within the `## ` sections containing a marker and on lines matching a regex (`named_in`).
- `LedgerFile::text`: a ledger file's text.

## 0.8.0

Rules that let a project state its source checks in TOML instead of scripts:

- New rule `ghost_cfg_allowlist`: `verus_keep_ghost` (and `verus_keep_ghost_body`) may appear
  only on a ghost-only `use` (`#[cfg(verus_keep_ghost)]`, or `cfg(all(verus_keep_ghost, <guard>))`
  / `cfg(any(verus_keep_ghost, <feature>))`), in a lint relaxation
  (`cfg_attr([not(]verus_keep_ghost[)], allow(..))`), or on a planted-control guard
  `#[cfg(all(<feature>, not(verus_keep_ghost)))] ::core::compile_error!(..)`, with `<feature>`
  one of `guard_features`. Anything else (a gated item or statement, `cfg!`, a flag inside a
  macro body, a code-selecting `cfg_attr`) lets Verus and plain cargo compile different code and
  is refused, and so is shadowing `compile_error`.
- New rule `capability_hygiene` (workspace scope): a struct with a type invariant, or with a
  field holding one of `tracked_types` inside `Tracked<..>`, has no `pub` field and neither
  derives nor implements `Copy`, `Clone` or `Default`. A plain value (every field a scalar, its
  own type parameter or a plain value; decided over every included file) may be `Copy` and
  `Clone`; an owned value (also `Vec`s of such items) may be `Clone`.
- New rule `public_surface`: the `pub` items of a crate root match `allow` patterns
  (`use spec::*Spec`), match no `forbid` pattern (`mod *`, `use **::RawHandle`), and include no
  glob re-export (`forbid_glob`).
- New rule `attributes`: `require_root` inner attributes on every included crate root
  (`forbid(unsafe_code)`), and `forbid` attributes in every included file, the attributes a
  `cfg_attr` applies included (`verifier::external`).
- `no_trivial_spec_body` `tautological_ensures = true`: no `ensures` clause that states nothing
  (`true`, `x == x`, `x ==> x`, `x <==> x`, `s =~= s`, and these as an implication's conclusion,
  under a quantifier, as a conjunct or as a disjunct), in functions, loops and closures.
- `forbid_type_pattern` `positions` (`param`, `return`, `field`, `alias`, `const`, `static`)
  selects the judged positions, and `nested = false` compares only the whole written type, so
  `pub type SlotId = u32;` can be refused while `Vec<u32>` passes. `names` now also matches a
  `type` alias, `const` or `static` by its own name (it had no parameter name to match, so
  such sites were never judged when `names` was set).
- Parsed facts: `TypeDef` gains `fields` (`StructField`: every named or positional field with
  its own visibility and a `TypeTree`), `derives`, `type_params` and an alias `target`;
  `ParsedFile::surface` lists top-level items (`SurfaceItem`); `AttrInfo::cfg_attr` lists the
  attributes a `cfg_attr` applies; `parse::type_tree` gives a written type as a tree;
  `Tok::str_value` reads a string literal.

## 0.7.1

- `forbid_type_pattern` matches a type behind `&mut`, `dyn` and `impl`, and
  judges every interface position. The rule compared patterns against the
  signature text with spaces removed, so `&mut Vec<Vec<u64>>` read as
  `&mutVec<Vec<u64>>` and the word-boundary test hid the `Vec` (`&` and
  by-value parameters were found). It now walks each written type
  (`parse::type_nodes`) through references, slices, arrays, raw pointers,
  tuples, generic arguments and associated-type bindings, `impl`/`dyn`
  bounds and function pointers, and compares each nested type whole; a path
  type also matches by its suffix (`std::vec::Vec<u8>` matches `Vec<u8>`).
  A type that holds the pattern twice (`Vec<Vec<Vec<u8>>>` against
  `Vec<Vec<_>>`) is reported once. A pattern is a whole type: a fragment
  such as `Map<int` no longer matches.
- `forbid_type_pattern` also judges positional struct fields, enum variant
  fields (both under `fields`), `type` alias targets, and `const`/`static`
  types (associated consts included). Trait method declarations, with or
  without a default body, were already judged, but their `&mut` parameters
  were missed as above.
- `ParsedFile::type_sites` lists every interface type position
  (`TypeSite`, `SiteKind`).
## 0.7.0

- `tcb_boundary` `loc.exact = true`: a cap above the measured count is refused
  too ("the trusted code has 2780 non-test lines but the cap is 2795: lower the
  cap to 2780"), so a change that shrinks the trusted code must lower the caps
  in the same change and leaves no headroom a later change could spend unseen.
  Off by default; the over-cap message is unchanged.

## 0.6.0

- Directory ledgers. A ledger path (`tcb_boundary`'s `ledger.file` and
  `require_tag.ledger`, `restricted_constructors`' `ledger.file`) may name a
  directory: each `.md` file under it, at any depth, holds one row, named by
  its path relative to the directory without `.md` (`TRUSTED.d/core/tcb.md`
  holds row `core/tcb`). A `require_tag` row exists when its file does. The
  `tcb_boundary` `ledger` check reports a body row filed under another row's
  name and a file that holds no row of its own, so two changes to different
  rows never edit the same file. Rows come from every table with the named
  columns, in every file (a single-file ledger included, where before only
  the first such table was read).
- `tcb_boundary` `ledger.counts = false`: the ledger lists every included
  crate without line counts (`totals` then is refused); the `loc` caps still
  apply, and a cap finding's help prints the per-crate counts.
- `Workspace::ledger` / `WorkspaceCtx::ledger` read a file or directory
  ledger once per run (`ledger::Ledger`).

## 0.5.3

- A file compiled only because a parent declares it with `#[cfg(test)] mod name;` (and every
  file under that module's directory) is now test code as a whole for every rule, exactly like a
  `test_files` glob match: rules with `tests = false` skip it and its lines are not counted as
  non-test lines. Before, only inline `#[cfg(test)]` items and `test_files` paths were test code,
  so an out-of-line test module such as `src/live_tests.rs` was judged as production code by
  `forbid_type_pattern` and the other rules. The `ghost_trait_impl` rule already skipped these
  files; it now gets the same answer from the shared flag.

## 0.5.2

- New built-in rule `ghost_trait_impl` (workspace scope): an impl of a trait
  with ghost items is in a verified crate and supplies them. `cargo verus`
  compiles a crate with Verus only when its manifest sets
  `[package.metadata.verus] verify = true`; every other crate is plain
  `rustc`. A trait in a verified crate keeps its ghost items (`spec fn` and
  `proof fn` declarations without a default, and items under
  `cfg(verus_keep_ghost)`) in that build, so an impl in a crate that is not
  verified, or an impl outside `verus!` that does not define them, compiles
  under plain cargo and fails under Verus with E0046 (missing trait items).
  The rule matches an impl to a trait by the trait's last path identifier,
  only when the impl's crate is the trait's crate or reaches it through
  `[dependencies]` or `[target.*.dependencies]` (renames and
  `workspace = true` resolved); a bare or `crate::` impl path names the
  crate's own trait when it declares one of that name. Files declared by a parent's
  `#[cfg(test)] mod name;` are skipped.
- Parsed facts gain trait definitions with their ghost items
  (`ParsedFile::traits`, `TraitInfo`) and trait impls with the items they
  define (`ParsedFile::trait_impls`, `TraitImplInfo`).
- `Workspace::cfg_test_module_files`: files compiled only for tests through a
  parent's `#[cfg(test)] mod name;`, and every file under that module.
- `Workspace::from_memory` keeps each `Cargo.toml` readable as a virtual file.

## 0.5.1

- New per-instance key `report_unused_exclude = true`: report each `exclude`
  entry that keeps out no finding, so an allowlist can only shrink. The
  instance also runs with `exclude` ignored; an entry is used when a finding
  (after allow comments and the test-code policy) lands in a file it matches,
  and a glob is used when it keeps out a finding in at least one file. Each
  unused entry is one finding at the entry's line in the config file (the
  included file when the config is split), at the instance's level. Skipped
  on `--changed` runs, which see only some files.
- `AstConfig::path`: the main config file, set by `AstConfig::load`.

## 0.5.0

- Two new built-in rules:
  - `require_item_docs`: every item of the configured kinds (`items`, from
    `const`, `static`, `fn`, `struct`, `enum`, `type`, `trait`, `mod`; any
    visibility unless `public_only`) has a doc comment that is not empty (a
    doc with no letter or digit, such as `/// ---`, is empty), does not only
    repeat the item's name (letters and digits of any script compared
    case-blind, so `/// Max pages.` on `MAX_PAGES` fails and `/// Max pages
    per sequence.` passes) and matches none of the `placeholders` regexes.
  - `no_magic_literal`: no integer or float literal (Rust and Verus suffixes,
    `0int`, `1nat`, `1.5real`) with absolute value at least `min` (default
    16) outside a `const` or `static` item (type and initializer), an
    attribute, the right operand of `<<`, `>>`, `<<=`, `>>=`, or a tuple index
    (`x.16`). `methods` exempts the arguments of the named methods
    (`rotate_right`) and `exempt_macros` the bodies of the named macros, also
    inside other macro bodies. The rule reads the token stream, so literals
    inside other macro bodies (`seq![..]`) and `verus!` are judged, including
    a `const` written inside a `macro_rules!` body; a leading `-` does not
    change the absolute value. One sorted sweep per file. Works with
    `overridable = true`.
- Parsed facts gain documentable items with their doc text
  (`ParsedFile::items`; trait items are as visible as their trait) and the
  spans where numeric literals are exempt, each with its reason
  (`ParsedFile::literal_exempt`).
- `#[cfg(test)]` now marks `struct`, `enum`, `type` and `trait` items, trait
  items and item macros (`#[cfg(test)] verus! { .. }`) as test code, like
  functions, impls, modules and `use` items before.

## 0.4.3

- `verus-lint ast` config can be split across files: a top-level
  `include = ["verus-lint.d"]` (paths relative to the config file; a directory
  means every `*.toml` in it, in name order) adds the `[ast.rules.<id>]` tables
  of those files. An included file may hold nothing else. An instance id
  defined in two files is refused (exit 2) naming both files, and with an
  `include` every error about an instance names its file. Configs without
  `include` behave exactly as before.
- `tcb_boundary` gains `loc = { count = "code", ... }`: a line counts toward
  the caps (and the ledger's counts) only if it holds something besides
  whitespace and comments (`//`, `///`, `//!`, `/* */`), so documenting
  trusted code costs no budget. The default, `count = "all"`, counts every
  line as before.

## 0.4.2

- `forbid_type_pattern` gains `names`: judge only parameters and fields with
  these names (a leading or trailing `*` matches any prefix or suffix). Use it
  for a raw type that is wrong only in some roles, such as an integer that
  names an id (`slot: usize`, `*_id: u64`) while an integer length stays fine.
  With `names` set, return types are not judged.

## 0.4.1

- Two new built-in rules:
  - `no_duplicate_pub_type_name` (workspace-wide): a `pub struct`, `pub enum`
    or `pub type` name is defined in one crate only (`allow` lists names that
    may repeat; test code is not counted).
  - `single_home_newtype`: a `pub` struct with one scalar field (`u8`..`u128`,
    `i8`..`i128`, `usize`, `isize`, `NonZero*`, `int`, `nat`, `real`,
    `[u8; N]`) is defined only outside the instance's `exclude` (the
    vocabulary modules).
- Parsed facts gain item-level type definitions (`ParsedFile::types`).

## 0.4.0

- Nine new built-in rules for specification soundness and architecture, all
  configured per project:
  - `forbid_path_in_external_body_ensures`: a trusted (`external_body`)
    function's `ensures` names none of the configured claim predicates.
  - `no_wildcard_struct_pattern`: no `Foo { .. }` field-ignoring match arms
    (a variant tag that binds nothing and returns a literal may be allowed).
  - `no_unused_spec_param`: public spec functions read every parameter.
  - `no_trivial_spec_body`: no identity or constant closures, and no
    configured stub expressions in the methods of configured types or traits.
  - `no_wildcard_match_arm`: catch-all arms fail closed.
  - `forbid_type_pattern`: configured raw types stay out of public signatures
    and fields (`_` matches one type argument).
  - `restrict_reveal`: each configured symbol is revealed only in its files.
  - `forbid_use_path`: configured module paths are neither imported nor named.
  - `require_main_call`: the entry point calls one of the configured functions.
- Instances may set `overridable = true` to honor
  `// verus-lint: allow(<id>): <reason>`; an allow without a reason keeps the
  finding.
- Parsed facts gain function visibility, enclosing impl and trait, normalized
  attributes, parameters, `ensures` tokens and body spans, plus `match` arms,
  closures, `reveal` targets, expanded `use` paths and struct fields.
- Token patterns match literals (`|_| 0`).

## 0.3.0

- New: `verus-lint ast`, a source-level pass that needs no Verus run. One
  parallel `verus_syn` parse of every `.rs` file (`verus!` bodies included)
  yields immutable facts per file (tokens, functions by mode, `use` renames,
  `type` aliases, module declarations, attributes, `reveal`/`broadcast use`,
  macro calls, `#[cfg(test)]` spans, line counts); rules read those facts. A
  428-file, 70,000-line workspace checks in about 150 ms on 8 cores.
- Rules are configured instances in the `[ast]` section of `verus-lint.toml`
  (`[ast.rules.<id>]`, with `kind`, `level`, `include`, `exclude`, `tests` and
  the rule's own parameters). The runner applies levels, scoping, the test-code
  policy, `--rule` and `--changed`; rules never filter paths.
- Built-in, configurable rules: `no_exec_layers`, `spec_readability`,
  `tcb_boundary` (forbidden trust markers, ledger tags, LoC caps, a markdown
  ledger kept in sync), `restricted_constructors` (capability mints, every
  type-path spelling, renames refused, callers from a ledger column),
  `quarantined_syntax`, `crate_hygiene` and `lint_policy`. None names a project
  path or identifier.
- API: the pass is the crate `verus-lint-ast` (re-exported as
  `verus_lint::ast`): the `AstRule` trait and `RuleRegistry` that built-in and
  project rules share, `ParsedFile`, `WorkspaceCtx`, `run`, and `check_snippet`
  for in-memory unit tests and negative controls. Its binary `verus-lint-ast`
  installs without DuckDB.

## 0.2.0

- Support Verus 0.2026.08.30.b432e82 beside 0.2026.07.18.3a4d30b. The release
  is detected from `verus --version --output-json` (and from each report's
  `verus` section) and mapped to a log-format adapter; both releases share the
  `v2026_07` adapter. Unknown releases still exit with status 3, naming the
  detected release and the supported list. See `docs/verus-versions.md`.
- Internal: the normalized fact model (`src/facts.rs`) is separate from the
  parsers; parsers live in `src/adapters/<generation>/`, reached only through
  `adapters`. `strata.toml` enforces that layering with cargo-strata 0.4.0, and
  CI runs `cargo strata check`.
- API: `extract::load_crate_logs` takes the adapter (`adapters::newest()` or
  an entry of `adapters::SUPPORTED`); `verify::ingest` and
  `verify::select_crate_report` take normalized reports (`verify::normalize`).
  `version::SUPPORTED`, `version::check` and `version::Unsupported` moved to
  `adapters` (`SUPPORTED`, `select`, `Unsupported`).
- Fix: consts, methods of derived trait impls and the accessor of a field
  shared by enum variants were reported as `external_fn` trusted items. Verus
  lists them in `(external_fn ..)`, but they are verified or compiler-generated.
- Fix: integer rule parameters are substituted as `BIGINT`, so
  `examples/rules/rlimit-headroom.sql` no longer fails with an INT32 overflow
  (`80 * 30000000`) once a function passes `warn_pct`.
- Fixtures: per-release VIR logs under `tests/fixtures/fx/<version>/`, a real
  0.2026.08.30 report under `tests/fixtures/report/`, and
  `tests/fixtures/regen.sh VERSION IMAGE VSTD` to regenerate them.
- Docs: supported-release table, Docker wrapper with a persistent cargo
  registry, and how to add a Verus release.

## 0.1.1

- Docs (getting started, schema, SQL rules, API, config), schema drift test,
  agent skill.

## 0.1.0

- First release.
