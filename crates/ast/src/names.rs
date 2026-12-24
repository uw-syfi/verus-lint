//! The names a rule instance's parameters hold: which keys hold them, and how the rule reads each.
//!
//! Every rule kind declares its keys once, beside its parameters, as [`NameParam`]s
//! ([`crate::RuleRegistry::register_with_names`]). [`crate::rules::rule_names`] resolves what an instance
//! wrote under those keys against the workspace.

use crate::config::{AstConfig, RuleInstanceCfg};
use std::path::PathBuf;

/// How a rule reads a name, so what must exist for the name to be live.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NameKind {
    /// A function: `f`, or `Owner::f` with `Owner` its impl's type, its impl's trait or its trait.
    Fn,
    /// A struct, enum, `type` alias or trait of the workspace, or a type it imports with `use`.
    Type,
    /// An item of any kind, by the last segment of a path.
    Item,
    /// A `const` or `static`.
    Const,
    /// A module.
    Module,
    /// A named field.
    Field,
    /// A parameter, field or `type` alias.
    Site,
    /// A Cargo feature some crate declares: `x`, `<crate>/x`, or a glob that one matches.
    Feature,
    /// A rule instance's id, or the kind of one.
    Instance,
    /// A file or directory of the workspace.
    Path,
    /// A token pattern: each identifier in it is code of the workspace somewhere (keywords and primitive types are
    /// the language's and need nothing).
    Words,
    /// A regex: `^(a|b)$` over plain identifiers is a list of names, read as [`Self::Words`] each. Any other regex
    /// describes a class of names and holds none.
    Alternatives,
    /// Prose (`help`, `reason`): each `a::b` path and each backticked identifier in it, read as [`Self::Words`].
    Prose,
}

/// One key of a rule's parameters that holds names.
///
/// `key` is a dotted path into the instance's table. A segment ending in `[]` goes into each element of an array,
/// one ending in `{}` takes the keys of a table; the last segment is a string or an array of strings.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NameParam {
    /// The key (`tracked_types`, `constructors[].function`, `symbols{}`).
    pub key: &'static str,
    /// How the rule reads it.
    pub kind: NameKind,
}

impl NameParam {
    /// `key`, read as `kind`.
    #[must_use]
    pub const fn new(key: &'static str, kind: NameKind) -> Self {
        Self { key, kind }
    }
}

/// The keys every instance has.
const COMMON: [NameParam; 2] = [
    NameParam::new("help", NameKind::Prose),
    NameParam::new("reason", NameKind::Prose),
];

/// One name an instance wrote.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NameUse {
    /// Its key.
    pub key: &'static str,
    /// The text as written.
    pub text: String,
    /// How the rule reads it.
    pub kind: NameKind,
}

/// One enabled instance and the names it uses.
#[derive(Debug, Clone)]
pub struct InstanceNames {
    /// The instance's id.
    pub id: String,
    /// Its rule.
    pub kind: String,
    /// The config file holding it, when known.
    pub file: Option<PathBuf>,
    /// It judges test code, so a name that only test code defines is live for it.
    pub tests: bool,
    /// Its `absent` list.
    pub absent: Vec<String>,
    /// Its names; `None` when its rule never declared which keys hold names.
    pub uses: Option<Vec<NameUse>>,
}

/// The strings at `path` below `v`.
fn at(v: &toml::Value, path: &[&str], out: &mut Vec<String>) {
    let Some((seg, rest)) = path.split_first() else {
        match v {
            toml::Value::String(s) => out.push(s.clone()),
            toml::Value::Array(a) => {
                out.extend(a.iter().filter_map(|x| x.as_str().map(String::from)));
            }
            _ => {}
        }
        return;
    };
    if let Some(k) = seg.strip_suffix("[]") {
        for x in v
            .get(k)
            .and_then(toml::Value::as_array)
            .into_iter()
            .flatten()
        {
            at(x, rest, out);
        }
    } else if let Some(k) = seg.strip_suffix("{}") {
        let t = v.get(k).and_then(toml::Value::as_table);
        out.extend(t.into_iter().flat_map(|t| t.keys().cloned()));
    } else if let Some(x) = v.get(seg) {
        at(x, rest, out);
    }
}

impl InstanceNames {
    /// The names instance `id` of rule `kind` wrote under the keys `declared` lists.
    #[must_use]
    pub fn of(
        id: &str,
        kind: &str,
        icfg: &RuleInstanceCfg,
        cfg: &AstConfig,
        declared: Option<&[NameParam]>,
    ) -> Self {
        let table = toml::Value::Table(icfg.params.clone());
        let uses = declared.map(|d| {
            let mut uses = Vec::new();
            for p in d.iter().chain(&COMMON) {
                let mut found = Vec::new();
                at(&table, &p.key.split('.').collect::<Vec<_>>(), &mut found);
                uses.extend(found.into_iter().map(|text| NameUse {
                    key: p.key,
                    text,
                    kind: p.kind,
                }));
            }
            uses
        });
        Self {
            id: id.to_string(),
            kind: kind.to_string(),
            file: icfg
                .file(cfg.path.as_deref())
                .map(std::path::Path::to_path_buf),
            tests: icfg.tests,
            absent: icfg.absent.clone(),
            uses,
        }
    }

    /// The names of the `[ast]` table itself (`test_features`).
    #[must_use]
    pub fn of_table(cfg: &AstConfig) -> Self {
        Self {
            id: "ast".to_string(),
            kind: String::new(),
            file: cfg.path.clone(),
            tests: true,
            absent: Vec::new(),
            uses: Some(
                cfg.test_features
                    .iter()
                    .map(|f| NameUse {
                        key: "test_features",
                        text: f.clone(),
                        kind: NameKind::Feature,
                    })
                    .collect(),
            ),
        }
    }
}
