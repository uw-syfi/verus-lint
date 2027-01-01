//! Every trait impl that rustc sees in a verified crate, held against the list of impls that Verus judged. See README.md.
#![feature(rustc_private)]

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_lexer;
extern crate rustc_metadata;
extern crate rustc_middle;
extern crate rustc_span;
extern crate rustc_type_ir;

mod artifacts;
mod program;
mod promise;
mod source;
mod verus;

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;

use artifacts::{Built, Library};
use promise::Promises;
use rustc_hir::definitions::DefPathData;
use rustc_middle::ty::print::PrintTraitRefExt;
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_span::def_id::{CrateNum, DefId};
use rustc_span::{SourceFileHash, Symbol};
use verus::{Judged, Listed, Name, Trait};
use vir::ast::{CrateId, Segment};

/// The Verus release whose `.vir` files this program reads.
pub const VERUS: &str = "0.2026.12.27.fb52791";

const USAGE: &str = "usage: verus-lint-impls --out DIR --artifacts FILE.. [--program NAME --metadata FILE] [--list] PACKAGE..
  PACKAGE           a package whose library is to be checked; one that Verus did not compile has no .vir file and no judged impl
  --artifacts FILE  the messages of its `cargo verus` run (--message-format=json): they name the .rmeta file; the .vir file is
                    beside it. Of a package named twice, the last message counts
  --out DIR         an existing directory for the one-line source file that loads the crates
  --program NAME    name the crates of this program that Verus does not compile and this run did not see, by the output of
  --metadata FILE   `cargo metadata --format-version 1`
  --list            print every impl of a trait that Verus knows, with what became of it
exit: 0 nothing refused, 1 an impl refused, 2 not checked";

struct Args {
    out: PathBuf,
    list: bool,
    /// The program's crates that Verus does not compile, by rustc's names, and the program's name.
    program: Option<(String, BTreeSet<String>)>,
    crates: Vec<Library>,
}

fn args() -> Result<Args, String> {
    let (mut out, mut list, mut files, mut packages) = (None, false, vec![], vec![]);
    let (mut program, mut metadata) = (None, None);
    let mut it = std::env::args().skip(1);
    while let Some(w) = it.next() {
        match w.as_str() {
            "--out" => out = it.next().map(PathBuf::from),
            "--artifacts" => files.push(it.next().ok_or(USAGE)?),
            "--program" => program = Some(it.next().ok_or(USAGE)?),
            "--metadata" => metadata = Some(it.next().ok_or(USAGE)?),
            "--list" => list = true,
            w if w.starts_with('-') => return Err(USAGE.to_owned()),
            _ => packages.push(w),
        }
    }
    let out = out.filter(|o| o.is_dir()).ok_or(USAGE)?;
    if packages.is_empty() || files.is_empty() {
        return Err(USAGE.to_owned());
    }
    let program = match (program, metadata) {
        (None, None) => None,
        (Some(p), Some(file)) => Some((p.clone(), program::not_verified(&file, &p)?)),
        _ => return Err(USAGE.to_owned()),
    };
    let built = artifacts::packages(&files)?;
    let mut crates = vec![];
    for p in packages {
        match built.get(&p) {
            Some(Built::Library(library)) => crates.push(library.clone()),
            Some(Built::Programs) => println!(
                "impls of {p}: not looked at: it has programs and no library, and Verus compiled none of them"
            ),
            Some(Built::CheckedPrograms) => {
                return Err(format!(
                    "{p}: Verus compiled a program of it, and this reads libraries only"
                ));
            }
            None => {
                return Err(format!(
                    "{p}: cargo built no library or program of it by {}",
                    files.join(", ")
                ));
            }
        }
    }
    Ok(Args {
        out,
        list,
        program,
        crates,
    })
}

/// The name Verus gives `id` (`def_path_to_vir_path` of rust_verify). A segment Verus has no name for keeps rustc's, so it matches
/// nothing of Verus.
fn name(tcx: TyCtxt<'_>, id: DefId) -> Name {
    let path = tcx.def_path(id);
    let segment = |data: &DefPathData, n: u32| {
        Ok(match data {
            DefPathData::ValueNs(s) => Segment::V(Arc::new(s.to_string()), n),
            DefPathData::TypeNs(s) => Segment::T(Arc::new(s.to_string()), n),
            DefPathData::Ctor => Segment::Ctor(n),
            DefPathData::Impl => Segment::Impl(n),
            DefPathData::ForeignMod => Segment::ForeignMod(n),
            DefPathData::OpaqueTy => Segment::OpaqueTy(n),
            DefPathData::Closure => Segment::Closure(n),
            DefPathData::AnonConst => Segment::AnonConst(n),
            other => return Err(format!("{other:?}#{n}")),
        })
    };
    Name {
        krate: krate(tcx, path.krate),
        path: path
            .data
            .iter()
            .map(|s| segment(&s.data, s.disambiguator))
            .collect(),
    }
}

/// Which crate `c` is to Verus (`mk_crate_id` of rust_verify): `core`, `alloc` and `vstd` are known by an item only they define, so
/// that another crate of the same name is not taken for one of them.
fn crate_id(tcx: TyCtxt<'_>, c: CrateNum) -> CrateId {
    let name = tcx.crate_name(c);
    let defines = |d: Option<DefId>| d.is_some_and(|d| d.krate == c);
    let vstd = Symbol::intern("verus::vstd::invariant::open_invariant_end");
    match name.as_str() {
        "core" if defines(tcx.lang_items().sized_trait()) => CrateId::Core,
        "alloc" if defines(tcx.lang_items().owned_box()) => CrateId::Alloc,
        "vstd" if defines(tcx.get_diagnostic_item(vstd)) => CrateId::Vstd,
        n => CrateId::Id(Arc::new(n.to_owned()), tcx.stable_crate_id(c).as_u64()),
    }
}

fn krate(tcx: TyCtxt<'_>, c: CrateNum) -> String {
    verus::crate_text(&crate_id(tcx, c))
}

/// `file:line:column` of an impl and, for one that a macro wrote, of the outermost macro's call.
fn place(tcx: TyCtxt<'_>, id: DefId) -> String {
    let map = tcx.sess.source_map();
    let at = |s: rustc_span::Span| {
        let l = map.lookup_char_pos(s.lo());
        format!(
            "{}:{}:{}",
            l.file.name.prefer_local_unconditionally(),
            l.line,
            l.col.0 + 1
        )
    };
    let span = tcx.def_span(id);
    if span.from_expansion() {
        format!(
            "{} (written by a macro at {})",
            at(span.source_callsite()),
            at(span)
        )
    } else {
        at(span)
    }
}

#[derive(Default)]
struct Counts {
    judged: usize,
    refused: usize,
    unread: Vec<String>,
    /// Not judged, of a checked trait that says nothing.
    let_by: usize,
    outside: BTreeMap<String, usize>,
    unknown: usize,
}

struct Check {
    args: Args,
    /// Refusals, or why nothing could be checked.
    result: Result<usize, String>,
}

impl Check {
    fn run(&self, tcx: TyCtxt<'_>) -> Result<usize, String> {
        // Every loaded crate that Verus compiled has its .vir beside its .rmeta: that is how Verus itself finds them.
        let mut judged: HashMap<CrateNum, Judged> = HashMap::new();
        for &c in tcx.crates(()) {
            let source = tcx.used_crate_source(c);
            let Some(vir) = source
                .paths()
                .map(|p| p.with_extension("vir"))
                .find(|p| p.exists())
            else {
                continue;
            };
            let vstd = matches!(crate_id(tcx, c), CrateId::Vstd);
            judged.insert(c, verus::read(&vir, vstd)?);
        }
        // A trait is checked code's when its own crate declares it to Verus.
        let mut traits: HashMap<&Name, Trait> = HashMap::new();
        for j in judged.values() {
            for (n, t) in &j.traits {
                let all = traits.entry(n).or_default();
                all.own |= t.own;
                all.promises |= t.promises;
                all.switches.extend(t.switches.iter().cloned());
                all.says.extend(t.says.iter().map(|(n, s)| (n.clone(), *s)));
            }
        }
        let mut ids: HashMap<Name, DefId> = HashMap::new();
        for c in judged.keys() {
            ids.extend(tcx.traits(*c).iter().map(|t| (name(tcx, *t), *t)));
        }
        let mut promises = Promises::new(tcx, &traits, &judged);
        let mut refused = 0;
        let mut seen: BTreeSet<String> = BTreeSet::new();
        let mut asked: Vec<(&str, CrateNum)> = vec![];
        for library in &self.args.crates {
            let (n, file) = (&library.name, &library.rmeta);
            let c = *tcx
                .crates(())
                .iter()
                .find(|c| loaded_from(tcx, **c, file))
                .ok_or_else(|| format!("{n}: rustc did not load {}", file.display()))?;
            if let Some(j) = judged.get(&c) {
                let moved = one_run(tcx, c, library, j).map_err(|e| format!("{n}: {e}"))?;
                promises.moved.push(moved);
            }
            asked.push((n, c));
        }
        for (n, c) in asked {
            refused += self.one(n, c, &promises, &ids)?;
            seen.insert(tcx.crate_name(c).to_string());
        }
        if let Some((program, plain)) = &self.args.program {
            // rustc has loaded the plain crates that a checked one uses: those are looked at too.
            for &c in tcx.crates(()) {
                let n = tcx.crate_name(c).to_string();
                if plain.contains(&n) && !judged.contains_key(&c) && seen.insert(n.clone()) {
                    refused += self.one(&n, c, &promises, &ids)?;
                }
            }
            let left: Vec<&str> = plain
                .iter()
                .filter(|n| !seen.contains(*n))
                .map(String::as_str)
                .collect();
            println!(
                "not looked at: {} of the {} crates of {program} that Verus does not compile{}{}",
                left.len(),
                plain.len(),
                if left.is_empty() { "" } else { ": " },
                left.join(", ")
            );
        }
        Ok(refused)
    }

    fn one(
        &self,
        crate_name: &str,
        c: CrateNum,
        promises: &Promises<'_, '_>,
        ids: &HashMap<Name, DefId>,
    ) -> Result<usize, String> {
        let (tcx, traits) = (promises.tcx, promises.traits);
        let j = promises.judged.get(&c);
        let impls: Vec<(DefId, Name)> = tcx
            .trait_impls_in_crate(c)
            .iter()
            .map(|d| (*d, name(tcx, *d)))
            .collect();
        let mut same: HashMap<&Name, usize> = HashMap::new();
        for (_, n) in &impls {
            *same.entry(n).or_default() += 1;
        }
        // Both lists are of one crate, so what Verus lists of it rustc has too.
        let home = krate(tcx, c);
        if let Some(n) = j
            .iter()
            .flat_map(|j| j.impls.keys())
            .find(|n| n.krate == home && !same.contains_key(n))
        {
            return Err(format!(
                "{crate_name}: Verus lists an impl {:?} that rustc does not have",
                n.path
            ));
        }
        let mut k = Counts::default();
        for (id, n) in &impls {
            let head = tcx.impl_trait_ref(*id).skip_binder();
            let of = name(tcx, head.def_id);
            let who = format!(
                "impl {} for {} at {}",
                head.print_only_trait_path(),
                head.self_ty(),
                place(tcx, *id)
            );
            let l = j.and_then(|j| j.impls.get(n));
            // The switch of an outside trait: only `spec` items, listed by Verus under the outside trait's name. A skipped one switches
            // nothing on.
            if traits.values().any(|t| t.switches.contains(&of)) {
                if l.is_some_and(|l| l.judged > 0) {
                    k.judged += 1
                } else {
                    *k.outside.entry(tcx.def_path_str(head.def_id)).or_default() += 1
                }
                continue;
            }
            let Some(t) = traits.get(&of) else {
                // Written in `verus!`, and in no .vir file read here: then its crate's file is missing, and nothing can be said.
                if marks(tcx, head.def_id).0 {
                    return Err(format!(
                        "{crate_name}: {who}: no .vir file lists this trait, though `verus!` wrote it"
                    ));
                }
                k.unknown += 1;
                continue;
            };
            let why = why(tcx, *id, &of, j.is_some(), l, same[n]);
            let verdict = match why {
                None => {
                    k.judged += 1;
                    let unread =
                        |m: &&ty::AssocItem| has(tcx, m.def_id, "verifier", "external_body");
                    let methods = tcx
                        .associated_items(*id)
                        .in_definition_order()
                        .filter(unread);
                    k.unread
                        .extend(methods.map(|m| format!("{} of {who}", m.name())));
                    "judged"
                }
                Some(why) if t.own || promised(tcx, t, head.self_ty(), ids) => {
                    // Only what Verus left out by itself: an impl that says `external`, or whose contract is assumed, is asked for.
                    let says = if [SKIPPED, UNLISTED].contains(&why) {
                        promises.nothing(*id)
                    } else {
                        Err(String::new())
                    };
                    if let Err(says) = says {
                        k.refused += 1;
                        let says = if says.is_empty() {
                            says
                        } else {
                            format!("; it is not let by: {says}")
                        };
                        println!(
                            "refused: crate {crate_name}: {who}: {why}, so the trait's contract is believed of it, not proved{says}"
                        );
                        "refused"
                    } else {
                        k.let_by += 1;
                        println!(
                            "let by: crate {crate_name}: {who}: {why}, and its trait promises nothing"
                        );
                        "let by"
                    }
                }
                Some(_) => {
                    *k.outside.entry(tcx.def_path_str(head.def_id)).or_default() += 1;
                    "outside"
                }
            };
            if self.args.list {
                println!(
                    "{verdict}: crate {crate_name}: {who}{}",
                    why.map(|w| format!(": {w}")).unwrap_or_default()
                );
            }
        }
        for u in &k.unread {
            println!("external_body: crate {crate_name}: {u}");
        }
        let outside: Vec<String> = k.outside.iter().map(|(t, n)| format!("{t} {n}")).collect();
        println!(
            "impls of {crate_name}{}: {} compared, {} judged, {} refused, {} methods with external_body; not judged, of traits specified from outside: {}; of traits unknown to Verus: {}; let by, of traits that promise nothing: {}",
            if j.is_none() {
                " (no .vir file: not compiled by Verus)"
            } else {
                ""
            },
            impls.len(),
            k.judged,
            k.refused,
            k.unread.len(),
            if outside.is_empty() {
                "none".to_owned()
            } else {
                outside.join(", ")
            },
            k.unknown,
            k.let_by
        );
        Ok(k.refused)
    }
}

/// The reasons that are Verus' own doing, and no mark of whoever wrote the impl.
const SKIPPED: &str = "Verus skipped it";
const UNLISTED: &str = "Verus does not list it";

/// Why an impl of the trait `of` does not count as judged; None when it does. `same`: how many impls of the crate have its name.
fn why(
    tcx: TyCtxt<'_>,
    id: DefId,
    of: &Name,
    compiled: bool,
    l: Option<&Listed>,
    same: usize,
) -> Option<&'static str> {
    let Some(l) = l else {
        return Some(if compiled {
            UNLISTED
        } else {
            "Verus did not compile this crate"
        });
    };
    let (marked, external) = marks(tcx, id);
    if external {
        Some("it is marked `verifier::external`")
    } else if l.assumed {
        Some("its contract is only assumed (assume_specification)")
    } else if l.judged == 0 {
        Some(SKIPPED)
    } else if l.skipped > 0 || l.judged != same {
        Some("Verus judged only some of the impls that have its name")
    } else if !l.traits.contains(of) {
        Some("Verus lists its name for an impl of another trait")
    } else if !marked {
        // A specification from outside for a private method puts such an impl on Verus' list, and the file does not hold the method.
        Some("no `verus!` wrote it")
    } else {
        None
    }
}

/// Whether `verus!` wrote the item (it leaves `verus::internal(verus_macro)`; `#[verus_verify]` leaves another word of
/// `verus::internal`, which does not count; a derive's impl has its type's), and whether the item or a module
/// around it is marked `verifier::external`.
fn marks(tcx: TyCtxt<'_>, id: DefId) -> (bool, bool) {
    let mut around = std::iter::successors(Some(id), |d| tcx.opt_parent(*d));
    let external = around.any(|d| has(tcx, d, "verifier", "external"));
    let written = tcx.is_automatically_derived(id) || has(tcx, id, "verus", "verus_macro");
    (written, external)
}

/// Whether the item has the attribute `tool::word` or `tool(word)`.
#[allow(deprecated)] // the attributes are Verus' own, which rustc does not parse
fn has(tcx: TyCtxt<'_>, id: DefId, tool: &str, word: &str) -> bool {
    tcx.get_all_attrs(id).iter().any(|a| {
        let path: Vec<String> = a.path().iter().map(ToString::to_string).collect();
        let listed = || {
            a.meta_item_list().is_some_and(|l| {
                l.iter()
                    .any(|w| w.name().is_some_and(|w| w.as_str() == word))
            })
        };
        path.first().is_some_and(|t| t == tool)
            && (path.get(1).is_some_and(|w| w == word) || listed())
    })
}

/// Where the checkout stood that Verus built the crate in, and where it stands now, whose root file is `root`. A build may come from another
/// checkout, by a copy of the target directory: cargo takes its crates as fresh, and `.vir` names the sources where they were. The longest
/// ending that `root` shares with one of `sources` is the same file in both.
fn moved<'a>(sources: impl Iterator<Item = &'a Path>, root: &Path) -> Option<(PathBuf, PathBuf)> {
    let shared = |p: &Path| {
        let words = p.components().rev().zip(root.components().rev());
        words.take_while(|(a, b)| a == b).count()
    };
    let (n, there) = sources.map(|p| (shared(p), p)).max_by_key(|(n, _)| *n)?;
    let before = |p: &Path| p.ancestors().nth(n).unwrap_or(Path::new("")).to_owned();
    (n > 0).then(|| (before(there), before(root)))
}

/// An error unless the crate's `.rmeta` and `.vir` file are of one run: one crate id, every source file rustc names with the hash that
/// Verus read, and the `.vir` file not the older one. Cargo sets an `.rmeta` file's time to the start of the run that wrote it, so an older `.vir`
/// is of an earlier run, though every source file of the crate itself is as it was (a macro of a crate below may not be). And the sources
/// stand in this checkout as Verus read them. Gives where Verus saw the checkout, and where it stands.
fn one_run(
    tcx: TyCtxt<'_>,
    c: CrateNum,
    library: &Library,
    j: &Judged,
) -> Result<(PathBuf, PathBuf), String> {
    if j.crate_id != tcx.stable_crate_id(c).as_u64() {
        return Err("its .vir file is of another crate".to_owned());
    }
    tcx.import_source_files(c);
    let mut kind = None;
    for f in tcx.sess.source_map().files().iter().filter(|f| f.cnum == c) {
        kind = Some(f.src_hash.kind);
        let file = f.name.prefer_local_unconditionally();
        match j.sources.get(f.src_hash.hash_bytes()) {
            None => {
                return Err(format!(
                    "its .vir file is of another run: Verus read another {file}"
                ));
            }
            // Text that a macro made is no file.
            Some(None) if f.name.is_real() => {
                return Err(format!("its .vir file does not say where {file} is"));
            }
            Some(_) => {}
        }
    }
    let kind = kind.ok_or("rustc names no source file of it")?;
    let written = |p: &Path| {
        std::fs::metadata(p)
            .and_then(|m| m.modified())
            .map_err(|e| format!("{}: {e}", p.display()))
    };
    let vir = library.rmeta.with_extension("vir");
    if written(&vir)? < written(&library.rmeta)? {
        return Err("its .vir file is older than its .rmeta file: of an earlier run".to_owned());
    }
    // Against the disk, too: an incremental build hands out the `.rmeta` of the build before, unchanged, when an edit changes nothing in it.
    // Then an earlier `.vir` has the hashes that rustc names, and only the sources tell that both files are old.
    let (there, here) = moved(
        j.sources.values().flatten().map(PathBuf::as_path),
        &library.root,
    )
    .ok_or_else(|| format!("its .vir file does not name {}", library.root.display()))?;
    // The sources without a file are not the crate's own: those were asked for above.
    for (hash, file) in j.sources.iter().filter_map(|(h, f)| Some((h, f.as_ref()?))) {
        let file = file
            .strip_prefix(&there)
            .map_or(file.clone(), |f| here.join(f));
        let text = std::fs::read(&file)
            .map_err(|e| format!("a source that Verus read, {}: {e}", file.display()))?;
        if SourceFileHash::new_in_memory(kind, text).hash_bytes() != hash.as_slice() {
            return Err(format!(
                "{} is not as Verus read it for its .vir file",
                file.display()
            ));
        }
    }
    Ok((there, here))
}

/// Whether checked code gets an `ensures` of this trait, which stands outside checked code, for the type `of`: always when the trait's
/// specification has no switch, else when the type has an impl of one of its switches.
fn promised<'tcx>(tcx: TyCtxt<'tcx>, t: &Trait, of: Ty<'tcx>, ids: &HashMap<Name, DefId>) -> bool {
    if t.switches.is_empty() {
        return t.promises;
    }
    // One type constructor, whatever its arguments: rather one refusal too many.
    let same = |a: Ty<'tcx>| match (a.peel_refs().ty_adt_def(), of.peel_refs().ty_adt_def()) {
        (Some(a), Some(b)) => a.did() == b.did(),
        _ => a.to_string() == of.to_string(),
    };
    // A switch no loaded crate has cannot be read: then the promise counts as on.
    t.promises
        && t.switches.iter().any(|switch| {
            ids.get(switch).is_none_or(|switch| {
                tcx.all_impls(*switch)
                    .any(|i| same(tcx.impl_trait_ref(i).skip_binder().self_ty()))
            })
        })
}

fn loaded_from(tcx: TyCtxt<'_>, c: CrateNum, file: &Path) -> bool {
    let Ok(want) = std::fs::canonicalize(file) else {
        return false;
    };
    tcx.used_crate_source(c)
        .paths()
        .any(|p| std::fs::canonicalize(p).is_ok_and(|p| p == want))
}

impl rustc_driver::Callbacks for Check {
    fn after_analysis<'tcx>(
        &mut self,
        _: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'tcx>,
    ) -> rustc_driver::Compilation {
        // A type by its own crate's path, whatever re-exports it.
        self.result = rustc_middle::ty::print::with_no_visible_paths!(self.run(tcx));
        rustc_driver::Compilation::Stop
    }
}

fn main() -> ExitCode {
    let args = match args() {
        Ok(args) => args,
        Err(e) => {
            eprintln!("verus-lint-impls: not checked: {e}");
            return ExitCode::from(2);
        }
    };
    // One crate that names each crate to check: rustc loads those, and what they depend on, from their .rmeta files.
    let stub = args.out.join("verus-lint-impls.rs");
    let text: String = args
        .crates
        .iter()
        .map(|l| format!("extern crate {};\n", l.name))
        .collect();
    if let Err(e) = std::fs::write(&stub, text) {
        eprintln!("verus-lint-impls: {}: {e}", stub.display());
        return ExitCode::from(2);
    }
    let mut rustc = vec!["rustc".to_owned(), stub.display().to_string()];
    rustc.extend(
        [
            "--crate-type=lib",
            "--edition=2024",
            "--emit=metadata",
            "--cap-lints=allow",
        ]
        .map(str::to_owned),
    );
    rustc.push(format!("--out-dir={}", args.out.display()));
    for l in &args.crates {
        rustc.push(format!("--extern={}={}", l.name, l.rmeta.display()));
        // Cargo writes a crate and all it depends on into one directory.
        if let Some(d) = l.rmeta.parent() {
            rustc.push(format!("-Ldependency={}", d.display()));
        }
    }
    let mut check = Check {
        args,
        result: Err("rustc ended before the check".to_owned()),
    };
    let ended =
        rustc_driver::catch_with_exit_code(|| rustc_driver::run_compiler(&rustc, &mut check));
    match check.result {
        Err(e) => {
            eprintln!("verus-lint-impls: not checked: {e} (rustc: {ended:?})");
            ExitCode::from(2)
        }
        Ok(0) => ExitCode::SUCCESS,
        Ok(n) => {
            eprintln!(
                "verus-lint-impls: {n} impl(s) refused. Write each inside `verus!`; in a macro, inside a `verus!` of the macro's own body."
            );
            ExitCode::from(1)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::moved;
    use std::path::Path;

    #[test]
    fn a_checkout_is_found_by_the_root_file() {
        let pair = |a: &str, b: &str| Some((a.into(), b.into()));
        let of = |files: &[&str], root: &str| moved(files.iter().map(Path::new), Path::new(root));
        let files = [
            "/old/ws/x/src/deep/lib.rs",
            "/old/ws/x/src/lib.rs",
            "/old/ws/shared.rs",
        ];
        assert_eq!(of(&files, "/new/x/src/lib.rs"), pair("/old/ws", "/new"));
        assert_eq!(of(&files, "/old/ws/x/src/lib.rs"), pair("", ""));
        assert_eq!(of(&files, "/new/x/src/other.rs"), None);
        assert_eq!(of(&[], "/new/x/src/lib.rs"), None);
    }
}
