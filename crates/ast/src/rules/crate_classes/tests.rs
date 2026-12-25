use crate::check_snippet;

const CFG: &str = "proposer = [\"models/*\"]\ntrusted = [\"tcb/*\"]\nshell = [\"server\"]\ntrusted_verified = [\"tcb/records\"]\n";
const VERIFY: &str = "[package]\nname = \"v\"\n[package.metadata.verus]\nverify = true\n";
const PLAIN: &str = "[package]\nname = \"p\"\n";

const GOOD: [(&str, &str); 5] = [
    ("engine/Cargo.toml", VERIFY),
    ("models/lm/Cargo.toml", PLAIN),
    ("server/Cargo.toml", PLAIN),
    ("tcb/ffi/Cargo.toml", PLAIN),
    ("tcb/records/Cargo.toml", VERIFY),
];

fn run(cfg: &str, files: &[(&str, &str)]) -> Vec<String> {
    check_snippet("crate_classes", cfg, files)
        .unwrap()
        .into_iter()
        .map(|d| d.message)
        .collect()
}

#[test]
fn one_class_each_passes() {
    assert_eq!(run(CFG, &GOOD), Vec::<String>::new());
}

#[test]
fn a_crate_with_no_class_is_named() {
    let files = [&GOOD[..], &[("tools/new/Cargo.toml", PLAIN)]].concat();
    assert_eq!(
        run(CFG, &files),
        ["tools/new: crate `p` is in no class (verified, proposer, trusted or shell)"]
    );
}

#[test]
fn a_crate_in_two_classes_is_named() {
    let files = [
        &GOOD[..],
        &[
            ("models/checked/Cargo.toml", VERIFY),
            ("tcb/checked/Cargo.toml", VERIFY),
        ],
    ]
    .concat();
    let d = run(CFG, &files);
    assert_eq!(d.len(), 2, "{d:#?}");
    assert!(d[0].starts_with("models/checked: crate `v` is in 2 classes: verified"));
    assert!(d[0].ends_with(", proposer"), "{d:#?}");
    assert!(d[1].starts_with("tcb/checked: crate `v` is in 2 classes: verified"));
    let both = CFG.replace("\"tcb/*\"", "\"tcb/*\", \"models/lm\"");
    assert_eq!(
        run(&both, &GOOD),
        ["models/lm: crate `p` is in 2 classes: proposer, trusted"]
    );
    let both = CFG.replace("\"server\"", "\"server\", \"tcb/ffi\"");
    assert_eq!(
        run(&both, &GOOD),
        ["tcb/ffi: crate `p` is in 2 classes: trusted, shell"]
    );
}

#[test]
fn an_entry_that_decides_nothing_is_named() {
    let cfg = CFG
        .replace("\"models/*\"", "\"models/*\", \"gone/*\"")
        .replace("\"server\"", "\"server\", \"old-server\"")
        .replace("\"tcb/records\"", "\"tcb/records\", \"tcb/ffi\"");
    let d = run(&cfg, &GOOD);
    assert_eq!(d.len(), 3, "{d:#?}");
    assert!(d.contains(&"shell entry `old-server`: matches no crate".to_string()));
    assert!(d.contains(&"proposer entry `gone/*`: matches no crate".to_string()));
    assert!(
        d.iter()
            .any(|m| m.starts_with("trusted_verified entry `tcb/ffi`: not a crate")),
        "{d:#?}"
    );
}

// The tiers.

const TIERS: &str = r#"
trusted = ["tcb/ffi", "tcb/key"]
proposer = ["model", "wire/ids"]
shell = ["server"]

[tiers]
ground = ["vstd"]
data = "lint.d/data.toml"
assembly = ["root"]
outside = { "tcb/ffi" = ["libc"] }
exceptions = []
"#;
const DATA: &str = "[ast.rules.data]\nkind = \"data_only_crates\"\ncrates = [\"wire/*\"]\nderives = []\ntypes = []\n";
const WORKSPACE: &str = "[workspace]\nmembers = [\"*\"]\n[workspace.dependencies]\nvstd = \"1\"\nserde = \"1\"\n\
    ffi = { path = \"tcb/ffi\" }\nkey = { path = \"tcb/key\" }\nroot = { path = \"root\" }\nmodel = { path = \"model\" }\n\
    server = { path = \"server\" }\ncore = { path = \"core\" }\nids = { path = \"wire/ids\" }\n";

/// The tree: `core` and `engine` are verified, `root` picks `tcb/ffi`; each crate with its dependency lines.
fn tree(extra: &[(&str, &str)]) -> Vec<(String, String)> {
    let mut deps: Vec<(&str, bool, String)> = [
        ("core", true, "[dependencies]\nvstd.workspace = true\n"),
        (
            "engine",
            true,
            "[dev-dependencies]\nserver.workspace = true\n[dependencies]\ncore.workspace = true\nids.workspace = true\n",
        ),
        ("root", true, "[dependencies]\nffi.workspace = true\ncore.workspace = true\n"),
        ("tcb/ffi", false, "[dependencies]\nlibc = \"1\"\ncore.workspace = true\n"),
        ("tcb/key", false, "[dependencies]\nffi.workspace = true\n"),
        ("model", false, "[dependencies]\nserde = \"1\"\n"),
        ("server", false, "[dependencies]\nroot.workspace = true\nmodel.workspace = true\n"),
        ("wire/ids", false, ""),
    ]
    .map(|(d, v, t)| (d, v, t.to_string()))
    .to_vec();
    for (d, more) in extra {
        deps.iter_mut().find(|(c, ..)| c == d).unwrap().2 += more;
    }
    let mut out = vec![
        ("Cargo.toml".to_string(), WORKSPACE.to_string()),
        ("lint.d/data.toml".to_string(), DATA.to_string()),
    ];
    for (d, verified, deps) in deps {
        let name = d.rsplit('/').next().unwrap();
        let verify = if verified {
            "[package.metadata.verus]\nverify = true\n"
        } else {
            ""
        };
        let text = format!("[package]\nname = \"{name}\"\n{verify}{deps}");
        out.push((format!("{d}/Cargo.toml"), text));
        out.push((format!("{d}/src/lib.rs"), "pub mod a {}\n".to_string()));
    }
    out
}

fn judge(cfg: &str, files: &[(String, String)]) -> Vec<String> {
    let files: Vec<(&str, &str)> = files.iter().map(|(p, t)| (&**p, &**t)).collect();
    // In memory the workspace's own manifest counts as a crate without a name.
    let mut found = run(cfg, &files);
    found.retain(|m| !m.starts_with(": crate `` is in no class"));
    found
}

fn one(found: &[String], needles: &[&str]) {
    assert_eq!(found.len(), 1, "{found:#?}");
    for n in needles {
        assert!(found[0].contains(n), "{n}: {found:#?}");
    }
}

#[test]
fn a_tree_that_keeps_the_tiers_passes() {
    assert_eq!(judge(TIERS, &tree(&[])), Vec::<String>::new());
}

#[test]
fn each_forbidden_pair_is_refused_in_every_form() {
    let pairs = [
        (
            "core",
            "tcb/key",
            "key",
            "a verified crate and uses `tcb/key`, a trusted crate",
        ),
        (
            "core",
            "root",
            "root",
            "a verified crate and uses `root`, an assembly crate",
        ),
        (
            "core",
            "model",
            "model",
            "a verified crate and uses `model`, a proposer",
        ),
        (
            "core",
            "server",
            "server",
            "a verified crate and uses `server`, a shell",
        ),
        (
            "root",
            "model",
            "model",
            "an assembly crate and uses `model`, a proposer",
        ),
        (
            "root",
            "server",
            "server",
            "an assembly crate and uses `server`, a shell",
        ),
        (
            "tcb/key",
            "model",
            "model",
            "a trusted crate and uses `model`, a proposer",
        ),
        (
            "tcb/key",
            "server",
            "server",
            "a trusted crate and uses `server`, a shell",
        ),
    ];
    for (from, to, name, says) in pairs {
        let up = "../".repeat(from.split('/').count());
        let forms = [
            (
                format!("[target.'cfg(unix)'.dependencies]\n{name}.workspace = true\n"),
                "[target.cfg(unix).dependencies]",
            ),
            (
                format!(
                    "[target.x86_64-unknown-linux-gnu.build-dependencies]\nq = {{ path = \"{up}{to}\", package = \"{name}\" }}\n"
                ),
                "`q`",
            ),
            (
                format!("[build-dependencies]\n{name} = {{ path = \"{up}{to}\" }}\n"),
                "[build-dependencies]",
            ),
            (
                format!("[build_dependencies]\n{name}.workspace = true\n"),
                "[build_dependencies]",
            ),
            (
                format!(
                    "[target.'cfg(unix)'.dependencies]\n{name} = {{ workspace = true, optional = true }}\n"
                ),
                "[target.cfg(unix).dependencies]",
            ),
            (
                format!("[dependencies.other]\npath = \"{up}{to}\"\npackage = \"{name}\"\n"),
                "[dependencies] `other`",
            ),
        ];
        for (form, at) in forms {
            let mut files = tree(&[]);
            let own = files
                .iter_mut()
                .find(|(p, _)| *p == format!("{from}/Cargo.toml"))
                .unwrap();
            own.1 += &form;
            one(
                &judge(TIERS, &files),
                &[&format!("{from}/Cargo.toml: "), says, at],
            );
        }
        // Only its tests use it.
        let dev = format!(
            "[dev-dependencies]\n{name}.workspace = true\n[target.'cfg(unix)'.dev_dependencies]\n{name}.workspace = true\n"
        );
        assert_eq!(judge(TIERS, &tree(&[(from, &dev)])), Vec::<String>::new());
    }
}

#[test]
fn a_file_of_another_crate_mounted_by_path_is_an_edge() {
    let mount = |to: &str| format!("#[path = \"../../{to}/src/raw.rs\"]\nmod raw;\n");
    let with = |file: &str, text: String| {
        let mut files = tree(&[]);
        for d in ["core", "tcb/ffi", "server"] {
            files.push((format!("{d}/src/raw.rs"), "pub mod b {}\n".into()));
        }
        files.push((file.into(), text));
        judge(TIERS, &files)
    };
    for (to, says) in [("tcb/ffi", "a trusted crate"), ("server", "a shell")] {
        one(
            &with("engine/src/m.rs", mount(to)),
            &[
                "engine/Cargo.toml",
                &format!("uses `{to}`, {says} (`#[path]` at engine/src/m.rs:2)"),
            ],
        );
        let some = format!("#[cfg_attr(unix, path = \"../../{to}/src/raw.rs\")]\nmod raw;\n");
        one(
            &with("engine/src/m.rs", some),
            &[&format!("uses `{to}`, {says}")],
        );
        // The path may stand on a module around it.
        let around = format!("#[path = \"../../{to}/src\"]\nmod m {{ mod raw; }}\n");
        one(
            &with("engine/src/m.rs", around),
            &[&format!("uses `{to}`, {says}")],
        );
        // For tests only, in each way to say so.
        let test = format!("#[cfg(test)]\n{}", mount(to));
        for (file, text) in [
            ("engine/src/m.rs", test),
            ("engine/tests/t.rs", mount(to)),
            (
                "engine/src/m.rs",
                format!("#[cfg(test)]\nmod t {{\n{}}}\n", mount(to)),
            ),
        ] {
            assert_eq!(with(file, text), Vec::<String>::new(), "{file}");
        }
    }
    // A verified crate's file, and one of its own.
    assert_eq!(with("engine/src/m.rs", mount("core")), Vec::<String>::new());
    let own = "#[path = \"lib.rs\"]\nmod raw;\n";
    assert_eq!(with("engine/src/m.rs", own.into()), Vec::<String>::new());
}

#[test]
fn a_target_whose_file_is_another_crates_is_an_edge() {
    let cases = [
        (
            "[lib]\npath = \"../tcb/ffi/src/lib.rs\"\n",
            "`tcb/ffi`, a trusted crate (`[lib] path`)",
        ),
        (
            "[[bin]]\nname = \"a\"\npath = \"src/a.rs\"\n[[bin]]\nname = \"b\"\npath = \"src/../../server/src/lib.rs\"\n",
            "`server`, a shell (`[[bin]] path`)",
        ),
    ];
    for (more, says) in cases {
        one(
            &judge(TIERS, &tree(&[("engine", more)])),
            &["engine/Cargo.toml", says],
        );
    }
    let build = |to: &str| {
        let mut files = tree(&[]);
        let own = files
            .iter_mut()
            .find(|(p, _)| p == "engine/Cargo.toml")
            .unwrap();
        own.1 = own
            .1
            .replace("[package]\n", &format!("[package]\nbuild = \"{to}\"\n"));
        judge(TIERS, &files)
    };
    one(
        &build("../model/build.rs"),
        &["`model`, a proposer (`package.build`)"],
    );
    // Its own files, a verified crate's, and a test's.
    assert_eq!(build("build/main.rs"), Vec::<String>::new());
    for more in [
        "[lib]\npath = \"src/lib.rs\"\n",
        "[[bin]]\nname = \"a\"\npath = \"../core/src/lib.rs\"\n",
        "[[test]]\nname = \"a\"\npath = \"../server/src/lib.rs\"\n",
    ] {
        assert_eq!(
            judge(TIERS, &tree(&[("engine", more)])),
            Vec::<String>::new()
        );
    }
}

#[test]
fn two_tables_with_one_edge_are_one_finding() {
    let more = "key.workspace = true\n[build-dependencies]\nkey.workspace = true\n";
    one(
        &judge(TIERS, &tree(&[("core", more)])),
        &["([dependencies] `key`, [build-dependencies] `key`)"],
    );
}

#[test]
fn an_outside_package_is_refused_unless_it_is_listed() {
    let serde = "serde.workspace = true\n";
    one(
        &judge(TIERS, &tree(&[("core", serde)])),
        &["core/Cargo.toml", "uses `serde`, an outside package"],
    );
    one(
        &judge(TIERS, &tree(&[("tcb/key", serde)])),
        &[
            "tcb/key/Cargo.toml",
            "uses `serde`, an outside package that `outside` does not list for it",
        ],
    );
    // libc is listed for tcb/ffi, not for the crate beside it; a rename hides nothing.
    let libc = "c = { package = \"libc\", version = \"1\" }\n";
    one(
        &judge(TIERS, &tree(&[("tcb/key", libc)])),
        &["uses `libc`", "`c`"],
    );
    let fake = "libc2 = { package = \"serde\", version = \"1\" }\n";
    one(
        &judge(TIERS, &tree(&[("tcb/ffi", fake)])),
        &["uses `serde`"],
    );
    // An entry for a verified crate gives it nothing.
    let cfg = TIERS.replace("outside = {", "outside = { core = [\"serde\"],");
    let found = judge(&cfg, &tree(&[("core", serde)]));
    assert_eq!(found.len(), 2, "{found:#?}");
    assert!(found[1].starts_with("outside entry `core`: "), "{found:#?}");
}

#[test]
fn a_place_that_is_not_known_is_refused() {
    let out = "vstd = { path = \"../../elsewhere/vstd\" }\n";
    one(
        &judge(TIERS, &tree(&[("engine", out)])),
        &["uses `vstd`, a package from a place that is not known"],
    );
    let undeclared = "nobody.workspace = true\n";
    one(
        &judge(TIERS, &tree(&[("tcb/ffi", undeclared)])),
        &["uses `nobody`, a package from a place"],
    );
    let gone = "libc3 = { package = \"libc\", path = \"../old\" }\n";
    one(
        &judge(TIERS, &tree(&[("tcb/ffi", gone)])),
        &["uses `tcb/old`, a directory that is no crate"],
    );
}

#[test]
fn a_verified_crate_holds_no_trusted_item() {
    let body = "verus! { impl Store { #[verifier::external_body] fn read(&self) {} } }\n";
    let cases = [
        (
            "engine/src/files.rs",
            body,
            "`external_body` at `Store::read`, in `engine`, a verified crate",
        ),
        (
            "engine/src/files.rs",
            "fn raw() { unsafe { f() } }\n",
            "`unsafe` at `raw`",
        ),
        (
            "engine/tests/t.rs",
            "fn raw() { unsafe { f() } }\n",
            "`unsafe` at `raw`",
        ),
        (
            "engine/src/m.rs",
            "macro_rules! m { () => { unsafe { f() } } }\n",
            "`unsafe` at",
        ),
        ("root/src/files.rs", body, "in `root`, an assembly crate"),
    ];
    for (path, text, says) in cases {
        let mut files = tree(&[]);
        files.push((path.into(), text.into()));
        one(&judge(TIERS, &files), &[path, says]);
    }
    // Trusted code, a shell, a comment and the attribute that forbids the word pass.
    let mut files = tree(&[]);
    files.push(("tcb/ffi/src/files.rs".into(), body.into()));
    files.push((
        "server/src/raw.rs".into(),
        "fn raw() { unsafe { f() } }\n".into(),
    ));
    files.push((
        "engine/src/c.rs".into(),
        "#![forbid(unsafe_code)]\n// unsafe external_body\n".into(),
    ));
    assert_eq!(judge(TIERS, &files), Vec::<String>::new());
}

#[test]
fn an_exception_covers_one_breach_and_no_more() {
    let edge = "{ crate = \"core\", uses = \"tcb/key\", until = \"T1\" }";
    let item = "{ item = \"engine/src/files.rs::read\", has = \"external_body\", lines = 1, until = \"T2\" }";
    let with = |list: &str| TIERS.replace("exceptions = []", &format!("exceptions = [{list}]"));
    let key = "key.workspace = true\n";
    let read = "verus! { #[verifier::external_body] fn read() {} }\n";
    let mut files = tree(&[("core", key)]);
    files.push(("engine/src/files.rs".into(), read.into()));
    assert_eq!(
        judge(&with(&format!("{edge}, {item}")), &files),
        Vec::<String>::new()
    );
    // A second item, a second one of the same name, another word in the same item, and another edge.
    let two = format!("{read}verus! {{ #[verifier::external_body] fn write() {{}} }}\n");
    let twin =
        format!("{read}mod m {{ verus! {{ #[verifier::external_body] fn read() {{}} }} }}\n");
    let more = "verus! { #[verifier::external_body] fn read() { unsafe { f() } } }\n";
    for (text, says) in [
        (two, "`write`"),
        (twin, "`read`"),
        (more.into(), "`unsafe` at `read`"),
    ] {
        files.last_mut().unwrap().1 = text;
        one(&judge(&with(&format!("{edge}, {item}")), &files), &[says]);
    }
    let found = judge(&with(edge), &tree(&[("core", key), ("engine", key)]));
    one(&found, &["engine/Cargo.toml"]);
}

#[test]
fn an_exception_that_decides_nothing_is_refused() {
    let with = |list: &str| TIERS.replace("exceptions = []", &format!("exceptions = [{list}]"));
    let stale = [
        (
            "{ crate = \"core\", uses = \"tcb/key\", until = \"T1\" }",
            "exception `core` uses `tcb/key`: breaks the rule no longer",
        ),
        (
            "{ crate = \"gone\", uses = \"tcb/key\", until = \"T1\" }",
            "`gone` uses",
        ),
        (
            "{ item = \"core/src/lib.rs::f\", has = \"unsafe\", until = \"T1\" }",
            "exception `core/src/lib.rs::f` has `unsafe`: breaks the rule no longer",
        ),
    ];
    for (e, says) in stale {
        one(&judge(&with(e), &tree(&[])), &[says]);
    }
    // One entry too many for one breach.
    let twice = "{ crate = \"core\", uses = \"tcb/key\", until = \"T1\" }, ".repeat(2);
    let key = "key.workspace = true\n";
    one(
        &judge(&with(&twice), &tree(&[("core", key)])),
        &["breaks the rule no longer"],
    );
    // A glob covers nothing: the breach stands, and the entry is refused.
    for e in [
        "{ crate = \"*\", uses = \"tcb/key\", until = \"T1\" }",
        "{ crate = \"core\", uses = \"tcb/*\", until = \"T1\" }",
        "{ crate = \"cor[e]\", uses = \"tcb/{key,ffi}\", until = \"T1\" }",
    ] {
        let found = judge(&with(e), &tree(&[("core", key)]));
        assert_eq!(found.len(), 2, "{found:#?}");
        assert!(found[0].starts_with("core/Cargo.toml: "), "{found:#?}");
        assert!(
            found[1].contains("a glob: an entry names one crate"),
            "{found:#?}"
        );
    }
}

#[test]
fn an_exception_says_what_and_until_when() {
    let with = |list: &str| TIERS.replace("exceptions = []", &format!("exceptions = [{list}]"));
    for e in [
        "{ crate = \"core\", until = \"T1\" }",
        "{ crate = \"core\", uses = \"tcb/key\", item = \"a\", until = \"T1\" }",
        "{ item = \"core/src/lib.rs::f\", until = \"T1\" }",
        "{ crate = \"core\", uses = \"tcb/key\" }",
        "{ crate = \"core\", uses = \"tcb/key\", until = \" \" }",
        "{ crate = \"core\", uses = \"tcb/key\", lines = 1, until = \"T1\" }",
        "{ item = \"core/src/lib.rs::f\", has = \"unsafe\", lines = 1, until = \"T1\" }",
    ] {
        assert!(
            check_snippet("crate_classes", &with(e), &GOOD).is_err(),
            "{e}"
        );
    }
}

#[test]
fn an_entry_of_the_tiers_that_decides_nothing_is_refused() {
    let with = |from: &str, to: &str| {
        assert!(TIERS.contains(from));
        TIERS.replace(from, to)
    };
    let cases = [
        (
            with("\"root\"", "\"root\", \"engine\""),
            "assembly entry `engine`: uses no trusted crate",
        ),
        (
            with("\"root\"", "\"root\", \"root\""),
            "assembly entry `root`: listed twice",
        ),
        (
            with("\"root\"", "\"root\", \"gone\""),
            "assembly entry `gone`: not one crate",
        ),
        (
            with("\"root\"", "\"root\", \"c*\""),
            "assembly entry `c*`: not one crate",
        ),
        (
            with("\"root\"", "\"root\", \"tcb/ffi\""),
            "assembly entry `tcb/ffi`: not one crate that its manifest makes verified",
        ),
        (
            with("\"vstd\"", "\"vstd\", \"serde\""),
            "ground entry `serde`: no crate this rule judges uses it",
        ),
        (
            with("[\"libc\"]", "[\"libc\", \"serde\"]"),
            "outside entry `tcb/ffi`: no trusted or assembly crate there uses the package `serde`",
        ),
        (
            with("outside = {", "outside = { \"tcb/*\" = [\"libc\"],"),
            "outside entry `tcb/*`",
        ),
        (
            with("outside = {", "outside = { \"tcb/key\" = [],"),
            "outside entry `tcb/key`: lists no package",
        ),
    ];
    for (cfg, says) in cases {
        one(&judge(&cfg, &tree(&[])), &[says]);
    }
}

#[test]
fn the_data_crates_are_the_other_rules() {
    // Without them the proposer's data is a proposer again.
    let cfg = TIERS.replace("data = \"lint.d/data.toml\"\n", "");
    one(
        &judge(&cfg, &tree(&[])),
        &["engine/Cargo.toml", "uses `wire/ids`, a proposer"],
    );
    let cfg = TIERS.replace("lint.d/data.toml", "lint.d/gone.toml");
    let found = judge(&cfg, &tree(&[]));
    assert_eq!(found.len(), 2, "{found:#?}");
    assert!(
        found[1].contains("tiers.data: `lint.d/gone.toml` cannot be read"),
        "{found:#?}"
    );
}

#[test]
fn a_ground_crate_states_facts_and_runs_nothing() {
    let cfg = TIERS.replace("[\"vstd\"]", "[\"vstd\", \"tcb/key\"]");
    let key = "key.workspace = true\n";
    // tcb/key uses tcb/ffi, which no verified crate may reach through it.
    let mut files = tree(&[("core", key)]);
    one(
        &judge(&cfg, &files),
        &[
            "tcb/key/Cargo.toml",
            "a ground crate and uses `tcb/ffi`, a trusted crate",
        ],
    );
    let own = files
        .iter_mut()
        .find(|(p, _)| p == "tcb/key/Cargo.toml")
        .unwrap();
    own.1 = "[package]\nname = \"key\"\n".into();
    files.push(("tcb/key/src/facts.rs".into(), "verus! { pub uninterp spec fn exp(x: real) -> real; }\n#[cfg(test)]\nmod t { fn f() {} }\n".into()));
    assert_eq!(judge(&cfg, &files), Vec::<String>::new());
    files.last_mut().unwrap().1 = "verus! { pub fn run() {} }\n".into();
    one(
        &judge(&cfg, &files),
        &["ground crate `key` has the executable function `run`"],
    );
    // A proposer is no ground.
    let cfg = TIERS.replace("[\"vstd\"]", "[\"vstd\", \"model\"]");
    let found = judge(&cfg, &tree(&[("core", "model.workspace = true\n")]));
    assert!(
        found
            .iter()
            .any(|m| m.contains("ground entry `model`: neither a verified nor a trusted crate")),
        "{found:#?}"
    );
}

#[test]
fn a_crate_with_no_single_class_is_used_by_none() {
    let cfg = TIERS.replace("shell = [\"server\"]", "shell = []");
    let found = judge(&cfg, &tree(&[("core", "server.workspace = true\n")]));
    assert_eq!(found.len(), 2, "{found:#?}");
    assert!(
        found[1].starts_with("server: crate `server` is in no class"),
        "{found:#?}"
    );
    assert!(
        found[0].contains("uses `server`, a crate with no single class"),
        "{found:#?}"
    );
}

/// An excepted `external_body` function, and what it runs in its crate: `Copy::of`, `key` and `word`, 10 lines with its own 3.
const STORE: &str = "use crate::words::word;
verus! {
#[verifier::external_body]
fn read(x: u8) -> u8 {
    key(x) + checked(x)
}
fn checked(x: u8) -> u8 { behind(x) }
}
/// Copies.
fn key(x: u8) -> u8 {
    // The copy.
    Copy::of(x)

}
struct Copy;
impl Copy {
    fn of(x: u8) -> u8 { word(x) }
}
fn behind(x: u8) -> u8 { x }
fn unused() {}
#[cfg(test)]
mod tests { fn word() {} fn t() { super::key(1); } }
";

#[test]
fn an_excepted_body_is_as_long_as_its_entry_says() {
    let with = |lines: &str| {
        let e = format!(
            "{{ item = \"engine/src/store.rs::read\", has = \"external_body\", {lines}until = \"T\" }}"
        );
        TIERS.replace("exceptions = []", &format!("exceptions = [{e}]"))
    };
    let of = |store: &str, words: &str| {
        let mut files = tree(&[]);
        files.push(("engine/src/store.rs".into(), store.into()));
        files.push(("engine/src/words.rs".into(), words.into()));
        // Another crate's function of the name is not this one's.
        files.push((
            "core/src/words.rs".into(),
            "pub fn word(x: u8) -> u8 {\n    x\n}\n".into(),
        ));
        files
    };
    let words = "pub fn word(x: u8) -> u8 {\n    x\n}\n";
    let files = of(STORE, words);
    assert_eq!(judge(&with("lines = 10, "), &files), Vec::<String>::new());
    let each = "10 code lines are trusted there: read 3, key 3, Copy::of 1, word 3";
    // No number, one too many: write the lower one down. One too few: the code grew.
    one(&judge(&with(""), &files), &["has no `lines`", each]);
    one(
        &judge(&with("lines = 11, "), &files),
        &["has `lines = 11`", each],
    );
    one(
        &judge(&with("lines = 9, "), &files),
        &["has `lines = 9`", each],
    );
    // One plain line more in a function that it reaches, in its file or another; a comment and a blank line are none.
    let more = STORE.replace("    // The copy.", "    let x = x;");
    one(
        &judge(&with("lines = 10, "), &of(&more, words)),
        &["engine/src/store.rs::read", "11 code lines", "key 4"],
    );
    let more = words.replace("    x", "    let x = x;\n    x");
    one(
        &judge(&with("lines = 10, "), &of(STORE, &more)),
        &["word 4"],
    );
    let less = STORE.replace("Copy::of(x)", "x");
    one(
        &judge(&with("lines = 10, "), &of(&less, words)),
        &["6 code lines"],
    );
    let same = STORE.replace("    // The copy.", "    // One.\n\n    /* two\n    */");
    let same = same.replace("fn unused() {}", "fn unused() {\n    word(2);\n}");
    assert_eq!(
        judge(&with("lines = 10, "), &of(&same, words)),
        Vec::<String>::new()
    );
}
