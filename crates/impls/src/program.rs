//! Which crates of a program Verus does not compile, by `cargo metadata`: what this check leaves to others.

use std::collections::{BTreeSet, HashMap};

use serde_json::Value;

/// The workspace's crates that `program` links (normal dependencies, itself included) and Verus does not compile, as rustc names them.
/// `file` holds `cargo metadata --format-version 1`.
pub fn not_verified(file: &str, program: &str) -> Result<BTreeSet<String>, String> {
    let text = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
    let m: Value = serde_json::from_str(&text).map_err(|e| format!("{file}: {e}"))?;
    walk(&m, program).ok_or_else(|| {
        format!("{file}: no package {program}, or no `resolve` in it (written with --no-deps?)")
    })
}

fn walk(m: &Value, program: &str) -> Option<BTreeSet<String>> {
    let members: BTreeSet<&str> = m["workspace_members"]
        .as_array()?
        .iter()
        .filter_map(Value::as_str)
        .collect();
    let packages: HashMap<&str, &Value> = m["packages"]
        .as_array()?
        .iter()
        .filter_map(|p| Some((p["id"].as_str()?, p)))
        .collect();
    let nodes: HashMap<&str, &Value> = m["resolve"]["nodes"]
        .as_array()?
        .iter()
        .filter_map(|n| Some((n["id"].as_str()?, n)))
        .collect();
    let mut todo = vec![
        *packages
            .iter()
            .find(|(id, p)| members.contains(*id) && p["name"] == program)?
            .0,
    ];
    let (mut seen, mut found) = (BTreeSet::new(), BTreeSet::new());
    while let Some(id) = todo.pop() {
        if !members.contains(id) || !seen.insert(id) {
            continue;
        }
        let p = packages.get(id)?;
        if p["metadata"]["verus"]["verify"] != true {
            found.insert(p["name"].as_str()?.replace('-', "_"));
        }
        for d in nodes.get(id)?["deps"].as_array()? {
            if d["dep_kinds"]
                .as_array()?
                .iter()
                .any(|k| k["kind"].is_null())
            {
                todo.push(d["pkg"].as_str()?);
            }
        }
    }
    Some(found)
}

#[cfg(test)]
mod tests {
    use super::walk;
    use serde_json::json;

    #[test]
    fn only_linked_unverified_members() {
        let p =
            |n: &str, v: bool| json!({"id": n, "name": n, "metadata": {"verus": {"verify": v}}});
        let d = |n: &str, kind: serde_json::Value| json!({"pkg": n, "dep_kinds": [{"kind": kind}]});
        let m = json!({"workspace_members": ["server", "a-b", "proved", "tests", "loose"],
            "packages": [p("server", false), p("a-b", false), p("proved", true), p("tests", false), p("loose", false), {"id": "serde", "name": "serde"}],
            "resolve": {"nodes": [
                {"id": "server", "deps": [d("proved", json!(null)), d("tests", json!("dev")), d("serde", json!(null))]},
                {"id": "proved", "deps": [d("a-b", json!(null))]}, {"id": "a-b", "deps": []}, {"id": "tests", "deps": []}, {"id": "loose", "deps": []}]}});
        assert_eq!(
            walk(&m, "server").unwrap().into_iter().collect::<Vec<_>>(),
            ["a_b", "server"]
        );
        assert!(walk(&m, "nobody").is_none());
        assert!(walk(&json!({}), "server").is_none());
    }
}
