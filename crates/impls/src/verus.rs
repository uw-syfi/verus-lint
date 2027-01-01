//! What Verus says: the `.vir` file it writes beside each verified crate's `.rmeta`.
//!
//! `trait_impls` holds the impls Verus knows. `auto_imported` marks one that it took over from rustc without checking it: checked
//! code may use such an impl, and the trait's `ensures` is believed of it. Verus leaves an impl out altogether, with no message,
//! when a bound or a type of it is unknown to Verus, so this list alone never shows that nothing was skipped.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use vir::ast::{
    CrateId, Datatype, Dt, Function, FunctionAttrsX, FunctionKind, FunctionX, ItemKind, Krate,
    Mode, PathX, Segment,
};

/// A name as Verus writes it: the crate and the path segments, each with its namespace and rustc's own number.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Name {
    pub krate: String,
    /// Err: a segment Verus has no name for. It equals nothing that Verus writes.
    pub path: Vec<Result<Segment, String>>,
}

impl Name {
    fn of(p: &PathX) -> Self {
        Self {
            krate: crate_text(&p.krate),
            path: p.segments.iter().cloned().map(Ok).collect(),
        }
    }
}

/// The text of a crate's identity.
pub fn crate_text(id: &CrateId) -> String {
    match id {
        CrateId::Id(name, stable_id) => format!("{name}#{stable_id:x}"),
        other => format!("{other:?}"),
    }
}

/// How often Verus lists an impl of one name, by what it did with it, and the trait it says the impl is of.
#[derive(Default, Debug)]
pub struct Listed {
    pub judged: usize,
    pub skipped: usize,
    /// Its contract comes from `assume_specification`: Verus says the impl is external though it did not take it over, or a
    /// method of it has a proxy.
    pub assumed: bool,
    pub traits: HashSet<Name>,
}

/// A trait as one crate declares it to Verus.
#[derive(Default, Clone, Debug)]
pub struct Trait {
    /// Checked code declares it. False: it stands in plain Rust and has its specification from outside
    /// (`external_trait_specification`), as `Clone` has.
    pub own: bool,
    /// Checked code may get a fact from a method of it. In vstd's specifications: a method has an `ensures` or `returns`
    /// (`default_ensures` speaks of the default body only). In any other crate's: always, since the file leaves out the methods of a
    /// private specification, so that one without a promise cannot be told from one whose promise it does not show.
    pub promises: bool,
    /// The traits whose impl for a type switches the promises on (`external_trait_extension(.. via ..)`): for `PartialEq` it is vstd's
    /// `PartialEqSpecImpl`, and `eq` promises nothing for a type without an impl of it. One trait may have several, from several
    /// specifications of it: any of them switches on.
    pub switches: HashSet<Name>,
    /// Each function and constant that the trait has for Verus, with what it says beyond its types: None, nothing. The file leaves
    /// out those of a private trait, and then that is what is said of them.
    pub says: HashMap<Name, Option<&'static str>>,
}

/// One crate's `.vir` file.
pub struct Judged {
    pub crate_id: u64,
    /// The hash of every source file this run of Verus read for the crate, and where the file stood.
    pub sources: HashMap<Vec<u8>, Option<PathBuf>>,
    pub impls: HashMap<Name, Listed>,
    pub traits: HashMap<Name, Trait>,
    /// The types Verus knows whose values alone tell checked code something, with what it is.
    pub types: HashMap<Name, &'static str>,
    /// The public functions whose contract is believed: axioms, bodies that Verus does not read, and specifications from outside.
    pub trusted: HashSet<Name>,
}

/// The file's second part, `CrateMetadata` of rust_verify: the crate's id, then each source file's hash with its name and place.
type Metadata = (u64, HashMap<Vec<u8>, (Option<PathBuf>, u32, u32)>);

/// Reads the file of a crate, which is Verus' vstd or not. Anything else than the pinned release's format is an error.
pub fn read(file: &Path, vstd: bool) -> Result<Judged, String> {
    let open = std::fs::File::open(file).map_err(|e| format!("{}: {e}", file.display()))?;
    // The encoding rust_verify writes (`export_crate`).
    let (krate, (crate_id, files)): (Krate, Metadata) = bincode_next::serde::decode_from_std_read(
        &mut std::io::BufReader::new(open),
        bincode_next::config::legacy(),
    )
    .map_err(|e| {
        format!(
            "{}: not a .vir file of Verus {}: {e}",
            file.display(),
            crate::VERUS
        )
    })?;
    let mut impls: HashMap<Name, Listed> = HashMap::new();
    for i in &krate.trait_impls {
        let at = impls.entry(Name::of(&i.x.impl_path)).or_default();
        if i.x.auto_imported {
            at.skipped += 1;
        } else {
            at.judged += 1;
        }
        // `is_external` without `auto_imported`: written for the functions of an `assume_specification`.
        at.assumed |= i.x.is_external && !i.x.auto_imported;
        at.traits.insert(Name::of(&i.x.trait_path));
    }
    let mut traits: HashMap<Name, Trait> = HashMap::new();
    for t in &krate.traits {
        let switches =
            t.x.external_trait_extension
                .iter()
                .map(|(_, by_impl)| Name::of(by_impl));
        // A file may hold a trait more than once: what any of them says counts.
        let all: &mut Trait = traits.entry(Name::of(&t.x.name)).or_default();
        all.own |= t.x.proxy.is_none();
        all.promises |= !vstd;
        all.switches.extend(switches);
        for f in t.x.methods.iter() {
            all.says.insert(
                Name::of(&f.path),
                Some("is private: the .vir file leaves it out"),
            );
        }
    }
    for f in &krate.functions {
        if let FunctionKind::TraitMethodDecl { trait_path, .. } = &f.x.kind
            && let Some(t) = traits.get_mut(&Name::of(trait_path))
        {
            t.promises |= !f.x.ensure.0.is_empty() || f.x.returns.is_some();
            t.says.insert(Name::of(&f.x.name.path), says(f));
        }
        let (FunctionKind::TraitMethodImpl { impl_path, .. }
        | FunctionKind::ForeignTraitMethodImpl { impl_path, .. }) = &f.x.kind
        else {
            continue;
        };
        let Some(at) = impls.get_mut(&Name::of(impl_path)) else {
            continue;
        };
        at.assumed |= f.x.proxy.is_some();
    }
    Ok(Judged {
        crate_id,
        sources: files
            .into_iter()
            .map(|(hash, (file, _, _))| (hash, file))
            .collect(),
        impls,
        traits,
        types: krate.datatypes.iter().filter_map(tells).collect(),
        trusted: krate
            .functions
            .iter()
            .filter(|f| f.x.mode != Mode::Spec) // one without a body is an unknown value, and no claim
            .filter(|f| f.x.attrs.is_external_body || f.x.proxy.is_some())
            .map(|f| Name::of(&f.x.name.path))
            .collect(),
    })
}

/// What a method's declaration says beyond the types of its signature, in words; None when it says nothing. Every field of Verus'
/// own record is named here, so that a release with another one does not build until someone has read it.
fn says(f: &Function) -> Option<&'static str> {
    let FunctionX {
        name: _,
        proxy,
        kind: _,
        visibility: _,
        body_visibility: _,
        opaqueness: _,
        owning_module: _,
        mode,
        typ_params: _,
        typ_bounds: _, // rustc's are read
        params,
        outer_ret,
        inner_ret,
        require,
        ensure: (ensures, default_ensures),
        returns,
        decrease,
        decrease_when,
        decrease_by,
        fndef_axioms,
        mask_spec,
        atomic_update,
        unwind_spec,
        item_kind,
        attrs,
        body: _, // of a default method: checked where it stands
        return_opaque_type_eqs: _,
        extra_dependencies: _,
        hidden: _,
    } = &f.x;
    let ghost = |p: &vir::ast::Param| p.x.mode != Mode::Exec || p.x.unwrapped_info.is_some();
    let said = [
        (!matches!(item_kind, ItemKind::Function), "is a constant"),
        (*mode == Mode::Spec, "is a spec function"),
        (*mode == Mode::Proof, "is a proof function"),
        (proxy.is_some(), "has its specification from outside"),
        (!require.is_empty(), "has a `requires`"),
        (!ensures.is_empty(), "has an `ensures`"),
        (!default_ensures.is_empty(), "has a `default_ensures`"),
        (returns.is_some(), "has a `returns`"),
        (
            !decrease.is_empty() || decrease_when.is_some() || decrease_by.is_some(),
            "has a `decreases`",
        ),
        (mask_spec.is_some(), "has an `opens_invariants`"),
        (unwind_spec.is_some(), "has a `no_unwind`"),
        (atomic_update.is_some(), "has an atomic specification"),
        (fndef_axioms.is_some(), "has axioms of its own"),
        (
            params.iter().any(ghost) || ghost(outer_ret) || ghost(inner_ret),
            "takes or gives a ghost value",
        ),
        (marked(attrs), "has an attribute of Verus that says more"),
    ];
    said.iter().find(|(yes, _)| *yes).map(|(_, what)| *what)
}

/// Whether the attributes differ from a plain function's in more than how messages are printed and how a proof is searched.
fn marked(attrs: &FunctionAttrsX) -> bool {
    let plain = FunctionAttrsX::default();
    let rest = FunctionAttrsX {
        print_zero_args: plain.print_zero_args,
        print_as_method: plain.print_as_method,
        auto_ext_equal: plain.auto_ext_equal.clone(),
        rlimit: plain.rlimit,
        ..attrs.clone()
    };
    format!("{rest:?}") != format!("{plain:?}")
}

/// A type whose value is more than its data: it has an invariant that checked code may use, or a part of it is ghost.
fn tells(d: &Datatype) -> Option<(Name, &'static str)> {
    let Dt::Path(path) = &d.x.name else {
        return None;
    };
    let fields = || d.x.variants.iter().flat_map(|v| v.fields.iter());
    let what = if d.x.user_defined_invariant_fn.is_some() {
        "has a `type_invariant`"
    } else if d.x.mode != Mode::Exec || fields().any(|f| f.a.1 != Mode::Exec) {
        "is ghost, or has a ghost field"
    } else {
        return None;
    };
    Some((Name::of(path), what))
}
