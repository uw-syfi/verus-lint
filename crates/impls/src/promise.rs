//! Whether an impl that Verus did not check can mislead checked code at all. Of a trait without a contract, whose signatures name no
//! type that is a contract by itself, checked code learns nothing: then no impl of it has to be judged. Everything here answers
//! `Err(what it says)` unless it has read that there is nothing. What it cannot read counts as said.

use std::cell::OnceCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::PathBuf;

use rustc_hir::attrs::lang_items::LangItem;
use rustc_hir::def::DefKind;
use rustc_middle::ty::{
    self, AssocKind, Clause, ClauseKind, ExistentialPredicate, GenericArgs, GenericArgsRef, Ty,
    TyCtxt, TypingEnv, Unnormalized,
};
use rustc_span::def_id::{CrateNum, DefId, DefIndex};
use rustc_span::{SourceFileHash, sym};
use rustc_type_ir::elaborate::supertrait_def_ids;
use vir::ast::CrateId;

use crate::source::{Text, all_names};
use crate::verus::{Judged, Name, Trait};
use crate::{crate_id, has, name};

/// A function of a checked crate that speaks of every type with some trait.
struct Speaker {
    krate: CrateNum,
    who: String,
    /// Why what it says is believed and not proved; None when Verus proved it, unless its crate admits proofs.
    trusted: Option<&'static str>,
}

pub struct Promises<'a, 'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub traits: &'a HashMap<&'a Name, Trait>,
    pub judged: &'a HashMap<CrateNum, Judged>,
    /// Where Verus saw this checkout, and where it stands.
    pub moved: Vec<(PathBuf, PathBuf)>,
    speakers: HashMap<DefId, Vec<Speaker>>,
    /// The impls with a type parameter: the trait that each gives, and the traits that its types are bound by.
    given: Vec<(DefId, HashSet<DefId>)>,
    texts: OnceCell<Result<HashMap<CrateNum, Text>, String>>,
    unread: OnceCell<Option<String>>,
}

type Said = Result<(), String>;

/// What one question has already met: a trait or type that names itself ends there.
#[derive(Default)]
struct Met<'tcx> {
    traits: HashSet<DefId>,
    types: HashSet<Ty<'tcx>>,
}

/// More types than this in one signature are of a type that grows as it is looked through.
const MOST_TYPES: usize = 20_000;

impl<'a, 'tcx> Promises<'a, 'tcx> {
    pub fn new(
        tcx: TyCtxt<'tcx>,
        traits: &'a HashMap<&'a Name, Trait>,
        judged: &'a HashMap<CrateNum, Judged>,
    ) -> Self {
        let mut speakers: HashMap<DefId, Vec<Speaker>> = HashMap::new();
        for &c in judged.keys() {
            if matches!(crate_id(tcx, c), CrateId::Vstd) {
                continue; // below every crate whose traits are asked about
            }
            for (t, s) in speakers_of(tcx, c, &judged[&c]) {
                speakers.entry(t).or_default().push(s);
            }
        }
        Self {
            tcx,
            traits,
            judged,
            moved: vec![],
            speakers,
            given: given_by_impls(tcx),
            texts: OnceCell::new(),
            unread: OnceCell::new(),
        }
    }

    /// A loaded crate that Verus compiled and whose `.vir` file is gone: nobody can read its axioms, nor which of its types say something.
    fn unread(&self) -> Option<String> {
        let tcx = self.tcx;
        let plain = |c: &&CrateNum| {
            !self.judged.contains_key(c) && !rusts_own(tcx, **c) && !macros_only(tcx, **c)
        };
        let found = tcx.crates(()).iter().filter(plain).find(|c| {
            !tcx.crate_name(**c).as_str().starts_with("verus_")
                && ids(tcx, **c).any(|d| of_verus(tcx, d))
        });
        found.map(|c| tcx.crate_name(*c).to_string())
    }

    /// Ok: checked code learns nothing from this impl.
    pub fn nothing(&self, id: DefId) -> Said {
        let tcx = self.tcx;
        let head = tcx
            .impl_trait_ref(id)
            .instantiate_identity()
            .skip_normalization();
        if let Some(c) = self.unread.get_or_init(|| self.unread()) {
            return Err(format!(
                "Verus compiled the crate {c}, and its .vir file is gone"
            ));
        }
        let mut met = Met::default();
        self.of_trait(head.def_id, &mut met)?;
        for t in self.reached(head.def_id) {
            self.spoken_of(t)?;
        }
        for a in head.args.types() {
            self.of_type(a, id, &mut met)?;
        }
        self.signatures(head.def_id, head.args, id, &mut met)
    }

    /// The traits that a type with `t` has by it: those that `t` stands on, and each that an impl gives to a type because one of its types
    /// has one of these, `impl<T: Q> R for T` or `impl<T: Q> R for Row<T>`. What is believed of every type with R is believed of such a type too.
    fn reached(&self, t: DefId) -> Vec<DefId> {
        let tcx = self.tcx;
        let with_supers = |t| supertrait_def_ids(tcx, t).filter(|s| !compilers_own(tcx, *s));
        let mut all: Vec<DefId> = with_supers(t).collect();
        let mut met: HashSet<DefId> = all.iter().copied().collect();
        loop {
            let more: Vec<DefId> = self
                .given
                .iter()
                .filter(|(r, of)| !met.contains(r) && !of.is_disjoint(&met))
                .flat_map(|(r, _)| with_supers(*r))
                .collect();
            if more.is_empty() {
                return all;
            }
            for r in more {
                if met.insert(r) {
                    all.push(r);
                }
            }
        }
    }

    /// The trait, all that it stands on, and the bounds of its associated types.
    fn of_trait(&self, t: DefId, met: &mut Met<'tcx>) -> Said {
        let tcx = self.tcx;
        if compilers_own(tcx, t) || !met.traits.insert(t) {
            return Ok(());
        }
        let n = tcx.def_path_str(t);
        let Some(known) = self.traits.get(&name(tcx, t)) else {
            return Err(format!("{n} is a trait that checked code does not declare"));
        };
        if !known.own || !known.switches.is_empty() {
            return Err(format!("{n} has its specification from outside"));
        }
        if tcx.trait_def(t).safety.is_unsafe() {
            return Err(format!("{n} is an unsafe trait"));
        }
        let mut says: Vec<(String, &str)> = vec![];
        let mut left: HashSet<&Name> = known.says.keys().collect();
        let items: Vec<&ty::AssocItem> = tcx.associated_items(t).in_definition_order().collect();
        for item in &items {
            let i = item.name().to_string();
            match item.kind {
                AssocKind::Const { .. } => return Err(format!("{n}::{i} is a constant")),
                AssocKind::Type { .. } => {
                    let bounds = tcx.explicit_item_bounds(item.def_id).skip_binder();
                    for (bound, _) in bounds {
                        self.of_clause(*bound, t, met)?;
                    }
                }
                AssocKind::Fn { .. } => {
                    let at = name(tcx, item.def_id);
                    match known.says.get(&at) {
                        Some(None) => {}
                        Some(Some(what)) => says.push((i, what)),
                        // `verus!` writes the contract of `f` as a method of its own beside it, which Verus' file gives as part of `f`.
                        None if i
                            .strip_prefix("VERUS_SPEC__")
                            .is_some_and(|f| items.iter().any(|a| a.name().as_str() == f)) => {}
                        None => return Err(format!("the .vir file has no word of {n}::{i}")),
                    }
                    left.remove(&at);
                }
            }
            for (clause, _) in tcx.clauses_of(item.def_id).clauses {
                self.of_clause(*clause, t, met)?;
            }
        }
        if let Some((i, what)) = says.first() {
            return Err(format!("{n}::{i} {what}"));
        }
        // What rustc has no item of is ghost.
        if let Some(l) = left.iter().next() {
            let what = known.says[*l].unwrap_or("is not known to rustc");
            return Err(format!("an item {:?} of {n} {what}", l.path.last()));
        }
        for (clause, _) in tcx.clauses_of(t).clauses {
            self.of_clause(*clause, t, met)?;
        }
        Ok(())
    }

    fn of_clause(&self, c: Clause<'tcx>, at: DefId, met: &mut Met<'tcx>) -> Said {
        match self.tcx.instantiate_bound_regions_with_erased(c.kind()) {
            ClauseKind::Trait(p) => self.of_trait(p.def_id(), met),
            ClauseKind::Projection(p) => match p.term.as_type() {
                Some(t) => self.of_type(t, at, met),
                None => Ok(()),
            },
            ClauseKind::RegionOutlives(_)
            | ClauseKind::TypeOutlives(_)
            | ClauseKind::ConstArgHasType(..) => Ok(()),
            _ => Err(format!("the bound `{c}` is not one this program can read")),
        }
    }

    /// Nothing that is believed without a proof speaks of every type with this trait.
    fn spoken_of(&self, t: DefId) -> Said {
        let tcx = self.tcx;
        let n = tcx.def_path_str(t);
        let texts = self.texts.get_or_init(|| self.read_texts()).as_ref()?;
        for s in self.speakers.get(&t).into_iter().flatten() {
            if let Some(why) = s.trusted {
                return Err(format!("{} speaks of every {n} and {why}", s.who));
            }
            if let Some(admits) = &texts[&s.krate].admits {
                return Err(format!("{} speaks of every {n}, and {admits}", s.who));
            }
        }
        // By name: the trait, each that stands on it, and what these are called elsewhere.
        let own = self.judged.keys().flat_map(|c| tcx.traits(*c).iter());
        let own = own.filter(|d| supertrait_def_ids(tcx, **d).any(|s| s == t));
        let own = own.map(|d| tcx.item_name(*d).to_string()).collect();
        let names: BTreeSet<String> = all_names(own, texts.values());
        for text in texts.values() {
            if let Some(admits) = &text.admits
                && names.iter().any(|n| text.names.contains(n))
            {
                return Err(format!(
                    "a crate that names {n} may have a proof of every one admitted: {admits}"
                ));
            }
            for s in &text.trusted {
                if s.of_macro || names.iter().any(|n| s.names.contains(n)) {
                    let what = if s.of_macro { "may speak" } else { "speaks" };
                    return Err(format!("{} is believed and {what} of every {n}", s.who));
                }
            }
        }
        Ok(())
    }

    /// The text of every checked crate that is loaded, as Verus read it.
    fn read_texts(&self) -> Result<HashMap<CrateNum, Text>, String> {
        let all = self
            .judged
            .keys()
            .filter(|c| !matches!(crate_id(self.tcx, **c), CrateId::Vstd));
        all.map(|c| Ok((*c, self.read_text(*c)?))).collect()
    }

    fn read_text(&self, c: CrateNum) -> Result<Text, String> {
        self.tcx.import_source_files(c);
        let files = self.tcx.sess.source_map().files();
        let kind = files.iter().find(|f| f.cnum == c).map(|f| f.src_hash.kind);
        let kind = kind
            .ok_or_else(|| format!("rustc names no source file of {}", self.tcx.crate_name(c)))?;
        let mut all = Text::default();
        for (hash, file) in &self.judged[&c].sources {
            let Some(file) = file else { continue };
            let here = |(there, here): &(PathBuf, PathBuf)| {
                Some(here.join(file.strip_prefix(there).ok()?))
            };
            let places = self.moved.iter().filter_map(here).chain([file.clone()]);
            let as_read = |t: &Vec<u8>| {
                SourceFileHash::new_in_memory(kind, t).hash_bytes() == hash.as_slice()
            };
            let text = places.filter_map(|p| std::fs::read(p).ok()).find(as_read);
            let at = file.display().to_string();
            let text = text.ok_or_else(|| format!("{at} cannot be read as Verus read it"))?;
            // Of a file that is no Rust text, such as a picture, nothing is believed.
            if let Ok(text) = String::from_utf8(text) {
                all.add(&at, &text);
            }
        }
        Ok(all)
    }

    /// The types of the trait's methods and its associated types, with `args` for its parameters.
    fn signatures(
        &self,
        t: DefId,
        args: GenericArgsRef<'tcx>,
        at: DefId,
        met: &mut Met<'tcx>,
    ) -> Said {
        let tcx = self.tcx;
        for item in tcx.associated_items(t).in_definition_order() {
            let own = GenericArgs::identity_for_item(tcx, item.def_id).rebase_onto(tcx, t, args);
            match item.kind {
                AssocKind::Type { .. } => {
                    let of = Ty::new_projection(tcx, ty::IsRigid::No, item.def_id, own);
                    self.of_type(of, at, met)?;
                }
                AssocKind::Fn { .. } => {
                    let sig = tcx
                        .fn_sig(item.def_id)
                        .instantiate(tcx, own)
                        .skip_normalization();
                    for of in tcx
                        .instantiate_bound_regions_with_erased(sig)
                        .inputs_and_output
                    {
                        self.of_type(of, at, met)
                            .map_err(|e| format!("in the signature of {}: {e}", item.name()))?;
                    }
                }
                AssocKind::Const { .. } => return Err(format!("{} is a constant", item.name())),
            }
        }
        Ok(())
    }

    /// A value of this type tells checked code no more than its data. `at`: whose bounds hold where it stands.
    fn of_type(&self, of: Ty<'tcx>, at: DefId, met: &mut Met<'tcx>) -> Said {
        let tcx = self.tcx;
        let env = TypingEnv::post_analysis(tcx, at);
        let of = tcx
            .try_normalize_erasing_regions(env, Unnormalized::new_wip(of))
            .map_err(|_| format!("the type `{of}` cannot be looked through"))?;
        if !met.types.insert(of) {
            return Ok(());
        }
        if met.types.len() > MOST_TYPES {
            return Err(format!(
                "the type `{of}` cannot be looked through to its end"
            ));
        }
        match of.kind() {
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Str | ty::Never => {
                Ok(())
            }
            ty::RawPtr(t, _) | ty::Ref(_, t, _) | ty::Array(t, _) | ty::Slice(t) => {
                self.of_type(*t, at, met)
            }
            ty::Tuple(all) => all.iter().try_for_each(|t| self.of_type(t, at, met)),
            // Checked code can neither make nor call one, so it is no more than its address.
            ty::FnPtr(sig, _) => {
                let sig = tcx.instantiate_bound_regions_with_erased(*sig);
                sig.inputs_and_output
                    .iter()
                    .try_for_each(|t| self.of_type(t, at, met))
            }
            // A value behind a trait is what the trait says of it.
            ty::Dynamic(all, _) => {
                all.iter()
                    .try_for_each(|p| match tcx.instantiate_bound_regions_with_erased(p) {
                        ExistentialPredicate::AutoTrait(_) => Ok(()),
                        ExistentialPredicate::Projection(p) => match p.term.as_type() {
                            Some(t) => self.of_type(t, at, met),
                            None => Ok(()),
                        },
                        ExistentialPredicate::Trait(p) => {
                            self.of_trait(p.def_id, met)?;
                            self.spoken_of(p.def_id)?;
                            let p = p.with_self_ty(tcx, of);
                            self.signatures(p.def_id, p.args, at, met)
                        }
                    })
            }
            ty::Adt(adt, args) => {
                let n = tcx.def_path_str(adt.did());
                if tcx.crate_name(adt.did().krate).as_str() == "verus_builtin" {
                    return Err(format!("{n} is a type of ghost code"));
                }
                let as_verus = name(tcx, adt.did());
                if let Some(what) = self.judged.values().find_map(|j| j.types.get(&as_verus)) {
                    return Err(format!("the type {n} {what}"));
                }
                args.types().try_for_each(|t| self.of_type(t, at, met))?;
                // Rust's own libraries know no type of Verus: theirs hold one by a type argument only.
                if rusts_own(tcx, adt.did().krate) {
                    return Ok(());
                }
                adt.all_fields().try_for_each(|f| {
                    let of = f.ty(tcx, args).skip_normalization();
                    self.of_type(of, at, met)
                        .map_err(|e| format!("{n} has a field {}: {e}", f.name))
                })
            }
            _ => Err(format!("the type `{of}` cannot be looked through")),
        }
    }
}

/// Rust's traits without an item whose impls the compiler decides, such as `Send` and `Sized`: promises of Rust's, and none of Verus'.
fn compilers_own(tcx: TyCtxt<'_>, t: DefId) -> bool {
    (tcx.trait_is_auto(t) && rusts_own(tcx, t.krate))
        || matches!(
            tcx.as_lang_item(t),
            Some(LangItem::Sized | LangItem::MetaSized | LangItem::PointeeSized)
        )
}

fn rusts_own(tcx: TyCtxt<'_>, c: CrateNum) -> bool {
    matches!(crate_id(tcx, c), CrateId::Core | CrateId::Alloc)
        || tcx
            .get_diagnostic_item(sym::HashMap)
            .is_some_and(|d| d.krate == c)
}

/// A crate of procedural macros: a library for the compiler to load, whose metadata has no item but these.
fn macros_only(tcx: TyCtxt<'_>, c: CrateNum) -> bool {
    let source = tcx.used_crate_source(c);
    source.paths().count() > 0
        && source.paths().all(|p| {
            p.extension()
                .is_some_and(|e| e == std::env::consts::DLL_EXTENSION)
        })
}

/// The functions, types, traits and impls of a loaded crate.
fn ids(tcx: TyCtxt<'_>, c: CrateNum) -> impl Iterator<Item = DefId> {
    let count = rustc_metadata::creader::CStore::from_tcx(tcx).num_def_ids_untracked(c);
    let all = (0..count).map(move |i| DefId {
        krate: c,
        index: DefIndex::from_usize(i),
    });
    all.filter(move |d| {
        matches!(
            tcx.def_kind(*d),
            DefKind::Fn
                | DefKind::AssocFn
                | DefKind::AssocConst
                | DefKind::Struct
                | DefKind::Enum
                | DefKind::Union
                | DefKind::Trait
                | DefKind::Impl { .. }
        )
    })
}

/// Whether the item stands in `verus!` or has a mark for Verus.
#[allow(deprecated)] // the marks of a tool have no parsed form
fn of_verus(tcx: TyCtxt<'_>, id: DefId) -> bool {
    tcx.get_all_attrs(id).iter().any(|a| {
        let first = a.path().first().map(ToString::to_string);
        first.is_some_and(|t| t == "verus" || t == "verifier")
    })
}

/// Every impl of a loaded crate whose types are bound by a trait, with the trait that it gives.
fn given_by_impls(tcx: TyCtxt<'_>) -> Vec<(DefId, HashSet<DefId>)> {
    let impls = tcx
        .crates(())
        .iter()
        .filter(|c| !rusts_own(tcx, **c) && !macros_only(tcx, **c))
        .flat_map(|c| tcx.trait_impls_in_crate(*c));
    impls
        .filter(|i| matches!(tcx.def_kind(**i), DefKind::Impl { of_trait: true }))
        .map(|i| {
            (
                tcx.impl_trait_ref(*i).skip_binder().def_id,
                traits_of(tcx, *i),
            )
        })
        .filter(|(r, of)| !of.is_empty() && !compilers_own(tcx, *r))
        .collect()
}

/// Every function of the crate with a bound, by the traits that its types are bound by.
fn speakers_of(tcx: TyCtxt<'_>, c: CrateNum, j: &Judged) -> Vec<(DefId, Speaker)> {
    let mut all = vec![];
    let count = rustc_metadata::creader::CStore::from_tcx(tcx).num_def_ids_untracked(c);
    for index in 0..count {
        let f = DefId {
            krate: c,
            index: DefIndex::from_usize(index),
        };
        if !matches!(
            tcx.def_kind(f),
            DefKind::Fn | DefKind::AssocFn | DefKind::AssocConst
        ) {
            continue;
        }
        let trusted = trusted(tcx, f, j);
        for t in traits_of(tcx, f) {
            all.push((
                t,
                Speaker {
                    krate: c,
                    who: tcx.def_path_str(f),
                    trusted,
                },
            ));
        }
    }
    all
}

/// The traits that the types of `f` are bound by, its impl's and its trait's included, with all that they stand on, and those of
/// the trait objects in its signature.
fn traits_of(tcx: TyCtxt<'_>, f: DefId) -> HashSet<DefId> {
    let mut named = vec![];
    for c in tcx.clauses_of(f).instantiate_identity(tcx).clauses {
        if let ClauseKind::Trait(p) = c.skip_normalization().kind().skip_binder() {
            named.push(p.def_id());
        }
    }
    if matches!(tcx.def_kind(f), DefKind::Fn | DefKind::AssocFn) {
        let sig = tcx.fn_sig(f).instantiate_identity().skip_normalization();
        for t in sig
            .skip_binder()
            .inputs_and_output
            .iter()
            .flat_map(|t| t.walk())
        {
            if let Some(t) = t.as_type()
                && let ty::Dynamic(all, _) = t.kind()
            {
                named.extend(all.principal_def_id());
            }
        }
    }
    let all = named.into_iter().flat_map(|t| supertrait_def_ids(tcx, t));
    all.filter(|t| !compilers_own(tcx, *t)).collect()
}

/// Why what this function says is believed without a proof.
fn trusted(tcx: TyCtxt<'_>, f: DefId, j: &Judged) -> Option<&'static str> {
    let marked = |d: DefId, word: &str| has(tcx, d, "verifier", word) || has(tcx, d, "verus", word);
    // A block of `extern` functions is a parent too, and rustc has no attributes of one.
    let around = tcx
        .opt_parent(f)
        .filter(|d| tcx.def_kind(*d) == DefKind::Trait);
    if has(tcx, f, "verus", "spec") {
        return None; // without a body it is an unknown value, and no claim
    }
    if marked(f, "external_body") || j.trusted.contains(&name(tcx, f)) {
        Some("is an axiom, or has a body that Verus does not read")
    } else if marked(f, "external_fn_specification") {
        Some("is an `assume_specification`")
    } else if around.is_some_and(|d| marked(d, "external_trait_specification")) {
        Some("is of an `external_trait_specification`")
    } else {
        None
    }
}
