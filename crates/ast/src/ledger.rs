//! Markdown ledgers.
//!
//! A ledger is a table in a checked-in `.md` file that a rule keeps in sync with the code
//! (a trusted-code inventory, an allowlist of call sites). One table is a header row, a
//! separator row and body rows; any non-table line ends it.
//!
//! A ledger path names a file or a directory. A directory ledger holds one row per file: every
//! `.md` file under it, at any depth, holds the rows named by its path relative to the
//! directory without `.md` (`TRUSTED.d/open-once.md` holds row `open-once`, `TRUSTED.d/core/tcb.md`
//! row `core/tcb`), so two changes to different rows never touch the same file.

use crate::diag::Diagnostic;
use std::collections::BTreeSet;

/// One markdown table.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MdTable {
    /// Header cells, trimmed.
    pub header: Vec<String>,
    /// Body rows: `(1-based line, cells)`.
    pub rows: Vec<(u32, Vec<String>)>,
}

impl MdTable {
    /// Index of the header cell `name`.
    #[must_use]
    pub fn column(&self, name: &str) -> Option<usize> {
        self.header.iter().position(|h| h == name)
    }
}

fn cells(line: &str) -> Vec<String> {
    line.trim()
        .trim_matches('|')
        .split('|')
        .map(|c| c.trim().to_string())
        .collect()
}

/// Every table in `text`.
#[must_use]
pub fn tables(text: &str) -> Vec<MdTable> {
    let mut out: Vec<MdTable> = Vec::new();
    let mut cur: Option<MdTable> = None;
    let mut saw_sep = false;
    for (i, line) in text.lines().enumerate() {
        if !line.trim_start().starts_with('|') {
            out.extend(cur.take());
            continue;
        }
        let c = cells(line);
        match &mut cur {
            None => {
                cur = Some(MdTable {
                    header: c,
                    rows: Vec::new(),
                });
                saw_sep = false;
            }
            Some(t) => {
                if !saw_sep
                    && c.iter()
                        .all(|x| !x.is_empty() && x.chars().all(|ch| matches!(ch, '-' | ':' | ' ')))
                {
                    saw_sep = true;
                } else {
                    t.rows.push((u32::try_from(i + 1).unwrap_or(u32::MAX), c));
                }
            }
        }
    }
    out.extend(cur);
    out
}

/// The backticked spans of a cell: ``"`a` and `b`"`` gives `["a", "b"]`.
#[must_use]
pub fn backticked(cell: &str) -> Vec<String> {
    cell.split('`')
        .skip(1)
        .step_by(2)
        .map(String::from)
        .collect()
}

/// The first table whose header has every named column.
#[must_use]
pub fn table_with<'a>(tables: &'a [MdTable], columns: &[&str]) -> Option<&'a MdTable> {
    tables
        .iter()
        .find(|t| columns.iter().all(|c| t.column(c).is_some()))
}

/// One file of a ledger.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LedgerFile {
    /// Workspace-relative path.
    pub path: String,
    /// The row a directory ledger's file holds (its relative path without `.md`); `None` for a
    /// single-file ledger.
    pub row: Option<String>,
    /// Its tables.
    pub tables: Vec<MdTable>,
    /// Its text.
    pub text: String,
}

/// A ledger: one file, or every `.md` file under a directory, sorted by path.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ledger {
    /// The configured path.
    pub path: String,
    /// Whether the path is a directory.
    pub dir: bool,
    /// Its files.
    pub files: Vec<LedgerFile>,
}

/// One body row of a ledger table with the named columns.
#[derive(Debug, Clone, Copy)]
pub struct LedgerRow<'a> {
    /// The file it is in.
    pub file: &'a LedgerFile,
    /// 1-based line.
    pub line: u32,
    /// The row's cells.
    pub cells: &'a [String],
    /// The table it is in.
    pub table: &'a MdTable,
}

impl LedgerRow<'_> {
    /// The cell under header `name` (empty when the table has no such column).
    #[must_use]
    pub fn cell(&self, name: &str) -> &str {
        self.table
            .column(name)
            .and_then(|i| self.cells.get(i))
            .map_or("", String::as_str)
    }

    /// `path:line`, for messages.
    #[must_use]
    pub fn at(&self) -> String {
        format!("{}:{}", self.file.path, self.line)
    }
}

impl Ledger {
    /// Build from `(workspace-relative path, text)` pairs; `dir` says whether `path` names a
    /// directory (each file then holds the row its relative path names).
    #[must_use]
    pub fn new(path: &str, dir: bool, mut files: Vec<(String, String)>) -> Self {
        files.sort();
        let prefix = format!("{}/", path.trim_end_matches('/'));
        let files = files
            .into_iter()
            .map(|(p, text)| LedgerFile {
                row: dir.then(|| {
                    let r = p.strip_prefix(&prefix).unwrap_or(&p);
                    r.strip_suffix(".md").unwrap_or(r).to_string()
                }),
                tables: tables(&text),
                text,
                path: p,
            })
            .collect();
        Self {
            path: path.to_string(),
            dir,
            files,
        }
    }

    /// The body rows of every table, in every file, whose header has each of `columns`.
    #[must_use]
    pub fn rows_with(&self, columns: &[&str]) -> Vec<LedgerRow<'_>> {
        let mut out = Vec::new();
        for f in &self.files {
            for t in &f.tables {
                if columns.iter().all(|c| t.column(c).is_some()) {
                    for (line, cells) in &t.rows {
                        out.push(LedgerRow {
                            file: f,
                            line: *line,
                            cells,
                            table: t,
                        });
                    }
                }
            }
        }
        out
    }

    /// Whether any table has every named column.
    #[must_use]
    pub fn has_table_with(&self, columns: &[&str]) -> bool {
        self.files
            .iter()
            .flat_map(|f| &f.tables)
            .any(|t| columns.iter().all(|c| t.column(c).is_some()))
    }

    /// The row names a tag may cite: a directory ledger's file rows; a file ledger's
    /// first-column names (the first backticked span of each body row's first cell).
    #[must_use]
    pub fn row_names(&self) -> BTreeSet<String> {
        if self.dir {
            return self.files.iter().filter_map(|f| f.row.clone()).collect();
        }
        self.files
            .iter()
            .flat_map(|f| &f.tables)
            .flat_map(|t| &t.rows)
            .filter_map(|(_, cells)| backticked(cells.first()?).into_iter().next())
            .collect()
    }

    /// A directory ledger's misfiled rows: a body row whose first-column name is not the row its
    /// file holds, and a file that holds no row.
    #[must_use]
    pub fn misfiled(&self) -> Vec<Diagnostic> {
        let mut out = Vec::new();
        for f in &self.files {
            let Some(row) = &f.row else { continue };
            let mut any = false;
            for t in &f.tables {
                for (line, cells) in &t.rows {
                    let name = cells.first().and_then(|c| backticked(c).into_iter().next());
                    if name.as_deref() == Some(row.as_str()) {
                        any = true;
                    } else {
                        out.push(
                            Diagnostic::workspace(format!(
                                "{}:{line}: a row of `{}`, in the file of row `{row}`",
                                f.path,
                                name.unwrap_or_default()
                            ))
                            .help(format!(
                                "each row lives in its own file, {}/<row>.md",
                                self.path
                            )),
                        );
                    }
                }
            }
            if !any {
                out.push(
                    Diagnostic::workspace(format!("{} holds no row `{row}`", f.path)).help(
                        "a row file holds a table whose rows name the file's row in their first column",
                    ),
                );
            }
        }
        out
    }
}

/// Parse a count cell such as `2,193`.
#[must_use]
pub fn count(cell: &str) -> Option<u64> {
    cell.replace(',', "").trim().parse().ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_tables_and_cells() {
        let md = "# T\n| Row | Sites |\n| --- | ---: |\n| `a` | `x.rs`, `y.rs` |\n| `b` | none |\n\ntext\n| K | V |\n|---|---|\n| 1 | 2 |\n";
        let t = tables(md);
        assert_eq!(t.len(), 2);
        assert_eq!(t[0].rows.len(), 2);
        assert_eq!(t[0].rows[0].0, 4);
        assert_eq!(backticked(&t[0].rows[0].1[1]), ["x.rs", "y.rs"]);
        assert!(table_with(&t, &["K", "V"]).is_some());
        assert_eq!(count("2,193"), Some(2193));
    }

    #[test]
    fn directory_ledgers_hold_one_row_per_file() {
        let a = "| Row | Sites |\n| --- | --- |\n| `a` | `x.rs` |\n| `a` | none |\n";
        let nested = "| Crate | Premise |\n| --- | --- |\n| `core/t` | p |\n";
        let l = Ledger::new(
            "T.d",
            true,
            vec![
                ("T.d/core/t.md".into(), nested.into()),
                ("T.d/a.md".into(), a.into()),
            ],
        );
        assert_eq!(
            l.row_names().into_iter().collect::<Vec<_>>(),
            ["a", "core/t"]
        );
        assert_eq!(l.rows_with(&["Row", "Sites"]).len(), 2);
        assert_eq!(l.rows_with(&["Crate"])[0].cell("Premise"), "p");
        let d = l.misfiled();
        assert!(d.is_empty(), "{d:#?}");
        // Negative controls: a row in another row's file, and a file with no row of its own.
        let l = Ledger::new(
            "T.d",
            true,
            vec![
                ("T.d/b.md".into(), a.into()),
                ("T.d/c.md".into(), "text\n".into()),
            ],
        );
        let d = l.misfiled();
        assert_eq!(d.len(), 4, "{d:#?}");
        assert!(
            d.iter()
                .any(|d| d.message.contains("T.d/c.md holds no row `c`"))
        );
        // A file ledger's rows are its first-column names.
        let l = Ledger::new("T.md", false, vec![("T.md".into(), a.into())]);
        assert_eq!(l.row_names().into_iter().collect::<Vec<_>>(), ["a"]);
        let d = l.misfiled();
        assert!(d.is_empty(), "{d:#?}");
    }
}
