//! `[ast] test_features`: code gated only by development-only test-support features is test code.
#![allow(clippy::unwrap_used, reason = "test helpers")]

use verus_lint_ast::Workspace;

const LIB: &str = "pub fn f() {}\n\
#[cfg(any(test, feature = \"test-support\"))]\n\
pub mod test_support;\n\
#[cfg(feature = \"test-support\")]\n\
pub fn inline_fake() {\n    let _ = 1;\n}\n";
const FAKE: &str = "pub fn fake() {}\npub fn fake2() {}\n";

fn ws(features: &[&str]) -> Workspace {
    let mut ws = Workspace::from_memory(
        &[
            ("tcb/a/Cargo.toml", "[package]\nname = \"a\"\n"),
            ("tcb/a/src/lib.rs", LIB),
            ("tcb/a/src/test_support.rs", FAKE),
        ],
        &[],
    )
    .unwrap();
    ws.apply_test_features(
        &features
            .iter()
            .map(|s| (*s).to_string())
            .collect::<Vec<_>>(),
    );
    ws
}

fn file<'a>(ws: &'a Workspace, path: &str) -> &'a verus_lint_ast::parse::ParsedFile {
    ws.files.iter().find(|f| f.path == path).unwrap()
}

/// A listed feature: the module it gates is a test file and the inline item it gates is test code.
#[test]
fn listed_feature_code_is_test_code() {
    let ws = ws(&["test-support"]);
    let fake = file(&ws, "tcb/a/src/test_support.rs");
    assert!(fake.is_test_file);
    assert_eq!(fake.non_test_lines, 0);
    let lib = file(&ws, "tcb/a/src/lib.rs");
    assert_eq!(lib.non_test_lines, 1, "only `pub fn f() {{}}` counts");
}

/// A `<crate>/<feature>` entry for the file's own crate works like the bare feature.
#[test]
fn crate_qualified_feature_code_is_test_code() {
    let ws = ws(&["a/test-support"]);
    assert!(file(&ws, "tcb/a/src/test_support.rs").is_test_file);
    assert_eq!(file(&ws, "tcb/a/src/lib.rs").non_test_lines, 1);
}

/// Negative control: the same code behind a feature not listed (or with no list, or listed for
/// another crate) counts as non-test code.
#[test]
fn unlisted_feature_code_counts() {
    for features in [&["other"][..], &[][..], &["b/test-support"][..]] {
        let ws = ws(features);
        let fake = file(&ws, "tcb/a/src/test_support.rs");
        assert!(!fake.is_test_file, "{features:?}");
        assert_eq!(fake.non_test_lines, 2, "{features:?}");
        assert_eq!(
            file(&ws, "tcb/a/src/lib.rs").non_test_lines,
            7,
            "{features:?}"
        );
    }
}
