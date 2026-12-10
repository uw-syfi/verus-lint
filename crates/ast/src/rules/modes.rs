//! A `modes = ["spec", "proof", "exec"]` parameter: which function modes a rule judges.

use crate::parse::{FnCtx, FnMode};
use serde::Deserialize;

/// The modes a rule judges; empty means every mode, and code outside any function.
#[derive(Debug, Default, Deserialize)]
#[serde(transparent)]
pub struct Modes(Vec<ModeName>);

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
enum ModeName {
    Spec,
    Proof,
    Exec,
}

impl Modes {
    /// Does a construct inside `func` fall under these modes?
    #[must_use]
    pub fn admits(&self, func: Option<&FnCtx>) -> bool {
        self.0.is_empty() || func.is_some_and(|f| self.has(f.mode))
    }

    /// Is `mode` listed (or the list empty)?
    #[must_use]
    pub fn has(&self, mode: FnMode) -> bool {
        self.0.is_empty()
            || self.0.iter().any(|m| {
                matches!(
                    (m, mode),
                    (ModeName::Spec, FnMode::Spec)
                        | (ModeName::Proof, FnMode::Proof)
                        | (ModeName::Exec, FnMode::Exec)
                )
            })
    }
}
