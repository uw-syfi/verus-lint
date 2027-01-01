# verus-lint-impls

Verus checks an impl of a trait only when it stands inside `verus!` (or under `#[verifier::verify]`). Any other impl it skips without
a message, and checked code that reaches it through a type parameter still relies on the trait's `ensures`:

```rust
verus! { pub trait Plug { fn get(&self) -> (r: u64) ensures r == 1; }
         pub struct A;
         pub fn use_it<P: Plug>(p: &P) -> (r: u64) ensures r == 1 { p.get() } }
macro_rules! plug { ($t:ty) => { impl Plug for $t { fn get(&self) -> u64 { 2 } } } }
verus! { plug!(A); fn f() { let x = use_it(&A); assert(x == 1); } }   // "0 errors"
```

No rule over the source text can hold this: the impl can come from a macro, a macro in a macro, or a proc macro. This program
asks the compiler instead. `cargo verus` leaves two files for each verified crate, and it reads both:

- `.rmeta`, rustc's: every trait impl of the crate, whoever wrote it, with its trait, type, file and line;
- `.vir`, Verus': the impls Verus knows, each marked as checked or taken over from rustc unchecked.

It refuses, by crate, trait, type and place, an impl of a trait that checked code declares unless Verus lists it as checked, or the trait
promises nothing (below).
Nothing is built or proved again.

| line | meaning |
|---|---|
| `refused: ..` | an impl whose contract is believed and not proved. Exit 1 |
| `let by: ..` | an impl that Verus skipped, of a trait that promises nothing. Not refused |
| `external_body: ..` | a method of a checked impl whose body Verus does not read; its contract is trusted. Not refused here |
| `not judged, of traits specified from outside` | impls of traits such as `PartialEq`, whose specification is itself trusted (`external_trait_specification`) and promises nothing for this type. One that it promises something for is refused: its switch (vstd's `PartialEqSpecImpl` for `PartialEq`) is implemented for the type, or the specification has no switch and is not vstd's, or is vstd's and has an `ensures` or `returns` |
| `of traits unknown to Verus` | checked code cannot name such a trait |

## A trait that promises nothing

Checked code often calls plain code through a trait without a contract: a clock, a text for a log. An impl that Verus skipped is let by, and
printed by name and counted, when this program has read all of this:

- no method of the trait or of a trait it stands on has a `requires`, `ensures`, `returns`, `default_ensures`, `decreases`, `no_unwind` or
  `opens_invariants`, or takes or gives a ghost value, and none of these traits has a spec or proof function or a constant, is unsafe, or has
  its specification from outside. The same holds for the traits that bound their associated types and type parameters;
- no type of the impl's signatures, or of its associated types, holds a `Ghost`, a `Tracked` or a type with a `type_invariant`, looked through
  to its fields. A trait object is what its trait says. Types of Rust's own libraries are looked at by their type arguments. A type parameter,
  a closure and an opaque type cannot be looked through;
- nothing believed without a proof speaks of every type with the trait: no axiom, `external_body` function, `assume_specification` or
  `external_trait_specification` that is bound by it, by a trait it stands on, or by one that an impl gives to a type because of these
  (`impl<T: Q> R for T`), and no crate that names the trait has `admit()` or
  `assume(..)`. Private ghost functions are in neither file, so the sources are read for these, by the names in a function's head. A
  trusted function in the text of a macro with parameters there counts as one of every trait.

What it cannot read counts as a promise. A loaded crate that Verus compiled and whose `.vir` file is gone is such a thing too, for every impl. So the impl of a private trait is refused: the `.vir` file leaves out the methods of one. Write `pub`.
Nothing of this is kept from run to run: the day the trait gets an `ensures`, its plain impls are refused. An impl marked
`verifier::external`, or whose contract comes from `assume_specification`, is refused whatever its trait says.

"Judged" means that Verus took the impl for checking. That it passed is the exit code of the run: a crate built with `--no-verify`
lists its impls as judged too. So name only crates that this run verified.

The two files must be of one run, and of the sources on the disk; else it is "not checked". One good pair is refused as well: when an edit changes
nothing that rustc records, an incremental build hands out the `.rmeta` of the build before, and the new `.vir` does not match it. Build with
`CARGO_INCREMENTAL=0`, or clean the crate first.

A build may come from another checkout, by a copy of the target directory: the sources are then looked for in this one, at the same place under it.
A source outside the checkout, such as one that a build script wrote, is looked for where it was.

It does not see:

- an impl in a crate that Verus does not compile and no checked crate uses (`--program` names those), or in a program's own `main.rs`:
  it reads libraries;
- an impl that a `cfg` leaves out of the Verus build;
- an edit in one of two source files of a crate that had the same text: a `.vir` file names one of the two. This matters only for an edit that
  leaves the `.rmeta` file as it was, and no edit of an impl or of its attributes did in any trial;
- an axiom over every type with a trait, in a crate that this run does not load: name all the checked crates of the program in one run;
- a proof admitted, or a private axiom written, by a macro of a crate that Verus does not check or by a proc macro;
- a false `PartialEq` by hand beside an `unsafe impl Structural` by hand, which makes `==` on the type a proved equality. Verus refuses
  `#[derive(Structural)]` there; forbid `unsafe` in checked crates.

It refuses an impl that Verus checks under `#[verifier::verify]` or `#[verus_verify]` and no `verus!`: write `verus!`.

## Use

```sh
cargo verus focus -p my-crate --message-format=json > built.jsonl
verus-lint-impls --out DIR --artifacts built.jsonl my-crate
```

Exit 0: nothing refused. 1: an impl refused. 2: not checked: a file is missing, is not of the pinned release, or the two files of a
crate are not of one run (crate id, source hashes, times).
At run time it needs the `lib` directory of the toolchain on `LD_LIBRARY_PATH`.

## Build

It links rustc's own libraries, so it needs the toolchain Verus 0.2026.12.27.fb52791 was built with (1.100.1) and that
toolchain's `rustc-dev` component: `RUSTC_BOOTSTRAP=1 cargo +1.100.1 build --release`. Without the component, unpack the
`rustc-dev` archive of static.rust-lang.org and give its `lib/rustlib/<host>/lib` in `RUSTFLAGS=-L ..`.
