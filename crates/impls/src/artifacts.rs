//! What cargo says it built: the messages of `--message-format=json`, one JSON object a line.

use std::collections::HashMap;
use std::path::PathBuf;

use serde_json::Value;

/// Each package's library: its name to rustc and its `.rmeta` file. Of two messages for one package the later counts.
pub fn libraries(files: &[String]) -> Result<HashMap<String, (String, PathBuf)>, String> {
    let mut found = HashMap::new();
    for file in files {
        let text = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
        for line in text.lines().filter(|l| l.starts_with('{')) {
            let m: Value = serde_json::from_str(line).map_err(|e| format!("{file}: {e}"))?;
            found.extend(library(&m));
        }
    }
    Ok(found)
}

fn library(m: &Value) -> Option<(String, (String, PathBuf))> {
    if m["reason"] != "compiler-artifact"
        || !m["target"]["kind"]
            .as_array()?
            .iter()
            .any(|k| k == "lib" || k == "rlib")
    {
        return None;
    }
    let rmeta = m["filenames"]
        .as_array()?
        .iter()
        .filter_map(Value::as_str)
        .find(|f| f.ends_with(".rmeta"))?;
    let name = m["target"]["name"].as_str()?.replace('-', "_");
    Some((package(m["package_id"].as_str()?)?, (name, rmeta.into())))
}

/// The package's name in cargo's id: `path+file:///x/dir#name@1.0.0`, or `path+file:///x/name#1.0.0`.
fn package(id: &str) -> Option<String> {
    let (at, spec) = id.rsplit_once('#')?;
    Some(
        spec.split_once('@')
            .map_or_else(|| at.rsplit('/').next().unwrap_or(at), |(name, _)| name)
            .to_owned(),
    )
}

#[cfg(test)]
mod tests {
    use super::package;

    #[test]
    fn both_forms_of_a_package_id() {
        assert_eq!(
            package("path+file:///x/core/verify#coral-verify@0.1.0").as_deref(),
            Some("coral-verify")
        );
        assert_eq!(
            package("path+file:///x/planted#0.1.0").as_deref(),
            Some("planted")
        );
    }
}
