//! Diagnostics: what a rule reports, and how the runner prints it.

use crate::config::Level;
use serde::{Deserialize, Serialize};

/// One finding. A rule fills `file`, `line`, `col`, `message` and `help`; the runner fills
/// `rule` (the instance id), `kind` (the rule's id) and `level`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Diagnostic {
    /// Workspace-relative file, `/`-separated; `None` for a workspace-level finding.
    pub file: Option<String>,
    /// 1-based line (0 when the finding has no line).
    pub line: u32,
    /// 1-based column (0 when unknown).
    pub col: u32,
    /// The rule instance id from the config (`[ast.rules.<id>]`).
    pub rule: String,
    /// The rule's own id ([`crate::AstRule::id`]).
    pub kind: String,
    /// Effective level.
    pub level: Level,
    /// What is wrong, in one sentence.
    pub message: String,
    /// What to do about it.
    pub help: Option<String>,
}

impl Diagnostic {
    /// A finding at `file:line:col`.
    #[must_use]
    pub fn at(file: &str, line: u32, col: u32, message: impl Into<String>) -> Self {
        Self {
            file: Some(file.to_string()),
            line,
            col,
            rule: String::new(),
            kind: String::new(),
            level: Level::Deny,
            message: message.into(),
            help: None,
        }
    }

    /// A finding about the workspace as a whole (or about a non-source file, named in the message).
    #[must_use]
    pub fn workspace(message: impl Into<String>) -> Self {
        Self {
            file: None,
            line: 0,
            col: 0,
            rule: String::new(),
            kind: String::new(),
            level: Level::Deny,
            message: message.into(),
            help: None,
        }
    }

    /// Attach a help line.
    #[must_use]
    pub fn help(mut self, help: impl Into<String>) -> Self {
        self.help = Some(help.into());
        self
    }

    /// `level[rule]: file:line:col: message` plus an indented help line.
    #[must_use]
    pub fn render(&self) -> String {
        let at = match &self.file {
            Some(f) if self.line > 0 => format!("{f}:{}:{}: ", self.line, self.col.max(1)),
            Some(f) => format!("{f}: "),
            None => String::new(),
        };
        let mut s = format!("{}[{}]: {at}{}", self.level.word(), self.rule, self.message);
        if let Some(h) = &self.help {
            s.push_str("\n  help: ");
            s.push_str(h);
        }
        s
    }
}
