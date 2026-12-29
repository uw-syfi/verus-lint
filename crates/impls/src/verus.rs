//! What Verus says: the `.vir` file it writes beside each verified crate's `.rmeta`.
//!
//! `trait_impls` holds the impls Verus knows. `auto_imported` marks one that it took over from rustc without checking it: checked
//! code may use such an impl, and the trait's `ensures` is believed of it. Verus leaves an impl out altogether, with no message,
//! when a bound or a type of it is unknown to Verus, so this list alone never shows that nothing was skipped.

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};

use vir::ast::{CrateId, FunctionKind, Krate, PathX, Segment};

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
}

/// One crate's `.vir` file.
pub struct Judged {
    pub crate_id: u64,
    /// The hash of every source file this run of Verus read for the crate, and where the file stood.
    pub sources: HashMap<Vec<u8>, Option<PathBuf>>,
    pub impls: HashMap<Name, Listed>,
    pub traits: HashMap<Name, Trait>,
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
    }
    for f in &krate.functions {
        if let FunctionKind::TraitMethodDecl { trait_path, .. } = &f.x.kind
            && let Some(t) = traits.get_mut(&Name::of(trait_path))
        {
            t.promises |= !f.x.ensure.0.is_empty() || f.x.returns.is_some();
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
    })
}
