//! What cargo says it built: the messages of `--message-format=json`, one JSON object a line.

use std::collections::HashMap;
use std::path::PathBuf;

use serde_json::Value;

/// A library to check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Library {
    /// The name rustc knows it by.
    pub name: String,
    pub rmeta: PathBuf,
    /// Its root source file, in this checkout.
    pub root: PathBuf,
}

/// What a package gives to check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Built {
    Library(Library),
    /// Programs only, and Verus compiled none of them. Their own `main.rs` is not read.
    Programs,
    /// Programs only, and Verus compiled one: it judged impls that nothing here reads.
    CheckedPrograms,
}

/// Each package that cargo built a library or a program of. Of two messages for one library the later counts. A build script alone is no
/// sign that its package was built.
pub fn packages(files: &[String]) -> Result<HashMap<String, Built>, String> {
    let mut found = HashMap::new();
    for file in files {
        let text = std::fs::read_to_string(file).map_err(|e| format!("{file}: {e}"))?;
        for line in text.lines().filter(|l| l.starts_with('{')) {
            let m: Value = serde_json::from_str(line).map_err(|e| format!("{file}: {e}"))?;
            if let Some((package, built)) = artifact(&m) {
                add(&mut found, package, built);
            }
        }
    }
    Ok(found)
}

fn add(found: &mut HashMap<String, Built>, package: String, built: Built) {
    match (found.get(&package), &built) {
        (_, Built::Library(_)) | (None | Some(Built::Programs), _) => {
            found.insert(package, built);
        }
        _ => {}
    }
}

fn artifact(m: &Value) -> Option<(String, Built)> {
    let kind = |k: &str| {
        m["target"]["kind"]
            .as_array()
            .is_some_and(|a| a.iter().any(|x| x == k))
    };
    if m["reason"] != "compiler-artifact" {
        return None;
    }
    let package = package(m["package_id"].as_str()?)?;
    let rmeta = m["filenames"]
        .as_array()?
        .iter()
        .filter_map(Value::as_str)
        .find(|f| f.ends_with(".rmeta"))
        .map(PathBuf::from);
    if kind("lib") || kind("rlib") {
        let library = Library {
            name: m["target"]["name"].as_str()?.replace('-', "_"),
            rmeta: rmeta?,
            root: m["target"]["src_path"].as_str()?.into(),
        };
        return Some((package, Built::Library(library)));
    }
    let checked = rmeta.is_some_and(|f| f.with_extension("vir").exists());
    kind("bin").then_some((
        package,
        if checked {
            Built::CheckedPrograms
        } else {
            Built::Programs
        },
    ))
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
    use super::{Built, Library, add, artifact, package};
    use serde_json::json;
    use std::collections::HashMap;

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

    #[test]
    fn a_library_counts_before_a_program_and_a_build_script_not_at_all() {
        let m = |kind: &str, file: &str| json!({"reason": "compiler-artifact", "package_id": "path+file:///x/a-b#0.1.0", "target": {"kind": [kind], "name": "a-b", "src_path": "/x/src/lib.rs"}, "filenames": [file]});
        let library = Built::Library(Library {
            name: "a_b".to_owned(),
            rmeta: "/x/liba_b-1.rmeta".into(),
            root: "/x/src/lib.rs".into(),
        });
        assert_eq!(artifact(&m("custom-build", "/x/build-script-build")), None);
        assert_eq!(
            artifact(&m("lib", "/x/liba_b-1.rmeta")),
            Some(("a-b".to_owned(), library.clone()))
        );
        assert_eq!(
            artifact(&m("bin", "/x/liba_b-2.rmeta")),
            Some(("a-b".to_owned(), Built::Programs))
        );
        for order in [
            [library.clone(), Built::Programs],
            [Built::CheckedPrograms, library.clone()],
        ] {
            let mut found = HashMap::new();
            for b in order {
                add(&mut found, "a-b".to_owned(), b);
            }
            assert_eq!(found["a-b"], library);
        }
        let mut found = HashMap::new();
        for b in [Built::CheckedPrograms, Built::Programs] {
            add(&mut found, "a-b".to_owned(), b);
        }
        assert_eq!(found["a-b"], Built::CheckedPrograms);
    }
}
