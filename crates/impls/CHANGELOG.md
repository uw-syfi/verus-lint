# Changelog of verus-lint-impls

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
