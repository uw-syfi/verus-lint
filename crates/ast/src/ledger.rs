//! Markdown ledgers.
//!
//! A ledger is a table in a checked-in `.md` file that a rule keeps in sync with the code
//! (a trusted-code inventory, an allowlist of call sites). One table is a header row, a
//! separator row and body rows; any non-table line ends it.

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
}
