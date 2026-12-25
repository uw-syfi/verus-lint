# Changelog of verus-lint-impls

## 0.1.0

- New: every trait impl that rustc sees in a verified crate, held against the list of impls Verus judged. It reads the
  `.rmeta` and `.vir` files that a `cargo verus` run leaves and refuses, by crate, trait, type and place, an impl whose contract is believed and
  not proved. No rule over the text can hold this: the impl may come from any macro or proc macro. It pins one Verus release and needs rustc's
  `rustc-dev` component to build.
