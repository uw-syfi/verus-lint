# Changelog of verus-lint-impls

## 0.1.5

- An impl that Verus skipped is no more let by when something believed speaks of every type with a trait that an impl gives to a type because of
  the skipped one: `impl<T: Q> R for T`, with an axiom over every `T: R`.
- None is let by when a loaded crate that Verus compiled has no `.vir` file. Before, a type with an invariant from such a crate was taken for one
  that Verus does not know.

## 0.1.4

- An impl that Verus skipped is let by when its trait promises nothing: no contract on a method of it or of a trait it stands on, no ghost item,
  no type in a signature that is a promise by itself, and no axiom or other trusted item over every type with the trait. Each one is printed as
  `let by: ..` and counted at the end of its crate's line. Anything that cannot be read is refused as before, and the line now ends with what the
  trait says.

## 0.1.3

- Reads the files of Verus 0.2026.12.27.fb52791 and is built with Rust 1.100.1. No longer reads those of 0.2026.07.18.3a4d30b.
- "`verus!` wrote it" now asks for the word `verus_macro`: this release's `#[verus_verify]` leaves a `verus::internal` attribute too, and an impl
  with it and no `verus!` stays refused.
- An impl that Verus marks as external and did not take over is one whose contract is only assumed. A trait with several switches promises when any
  of them is implemented. `core`, `alloc` and `vstd` are known by what they define, not by name, as Verus knows them.

## 0.1.2

- Each source that the `.vir` file names is held against the file on disk. An incremental build hands out the `.rmeta` of the build before when an edit
  changes nothing in it, such as a comment at the end of a file; an old `.vir` beside it passed as of one run. For a build that was copied from
  another checkout, the files of this one count. A source of the crate that Verus names no file for is "not checked" too.

## 0.1.1

- A package with programs and no library, none of them compiled by Verus, is named as not looked at and is no error. A sweep that builds plain
  crates beside the verified ones ended with "not checked" on the first of them. It stays an error when Verus compiled one of the programs, and
  when cargo built nothing of the package but a build script.

## 0.1.0

- New: every trait impl that rustc sees in a verified crate, held against the list of impls Verus judged. It reads the
  `.rmeta` and `.vir` files that a `cargo verus` run leaves and refuses, by crate, trait, type and place, an impl whose contract is believed and
  not proved. No rule over the text can hold this: the impl may come from any macro or proc macro. It pins one Verus release and needs rustc's
  `rustc-dev` component to build.
