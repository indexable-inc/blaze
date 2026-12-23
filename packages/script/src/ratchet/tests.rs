use super::*;

fn parts(path: &str) -> Vec<String> {
    path.split('/').map(str::to_owned).collect()
}

#[test]
fn ignores_test_markers_inside_comments_and_raw_literals() {
    let text = "/*\n#![cfg(test)]\n*/\nconst S: &str = r#\"\n#[cfg(test)]\nmod hidden;\n\"#;\nmod live;";
    let found = Tests::new("ratchet").of(text);
    assert!(!found.whole);
    assert_eq!(found.mods, vec![("live".to_owned(), false)]);
}

#[test]
fn rejects_missing_and_overflowing_diff_bodies() {
    assert!(since_of("+++ b/a\n@@ -0,0 +1,2 @@\n+only one\n").is_err());
    assert!(since_of("+++ b/a\n@@ -0 +1 @@\n-x\n+y\n").is_err());
    assert!(since_of(&format!("+++ b/a\n@@ -{},2 +0,0 @@\n-x\n-y\n", usize::MAX)).is_err());
    assert!(since_of(&format!("+++ b/a\n@@ -0,0 +{},2 @@\n+x\n+y\n", usize::MAX)).is_err());
    assert!(since_of("+++ \"b/quoted\"\n").is_err());
}

#[test]
fn workspace_strings_are_toml_values() {
    let members = Members::of("[workspace]\nmembers = ['crates/[ab]', # comment\n'crates/c#d']\n");
    assert_eq!(members.globs, ["crates/[ab]", "crates/c#d"]);
}

#[test]
fn glob_matches_multi_segment_depths() {
    // 2-level (`crates/*`)
    assert!(glob_matches("crates/*", "crates/blaze-cli"));
    assert!(!glob_matches("crates/*", "crates/std/blaze-std"));
    assert!(!glob_matches("crates/*", "crates/blaze/front/blaze-scope"));

    // 3-level (`crates/std/*`, `crates/*/*`)
    assert!(glob_matches("crates/std/*", "crates/std/blaze-std"));
    assert!(glob_matches("crates/*/*", "crates/std/blaze-std"));
    assert!(glob_matches("crates/*/*", "crates/poc/blaze-cad"));
    assert!(!glob_matches("crates/std/*", "crates/std/base/blaze-std"));

    // 4-level (`crates/blaze/*/*`, `crates/*/*/*`)
    assert!(glob_matches("crates/blaze/*/*", "crates/blaze/front/blaze-scope"));
    assert!(glob_matches("crates/*/*/*", "crates/blaze/front/blaze-scope"));
    assert!(glob_matches("crates/*/*/*", "crates/apps/harness/harness"));
    assert!(glob_matches("crates/apps/harness/*", "crates/apps/harness/harness"));
    assert!(!glob_matches("crates/*/*/*", "crates/std/blaze-std"));

    // Exact paths and trailing slash tolerance
    assert!(glob_matches("scripts", "scripts"));
    assert!(glob_matches("crates/apps/harness/harness", "crates/apps/harness/harness/"));
    assert!(!glob_matches("packages/harness", "packages/harness/harness"));
}

#[test]
fn members_and_workspaces_hold_2_3_and_4_level_paths() {
    let w1 = r#"
[workspace]
members = [
"crates/*",
"crates/std/*",
"crates/blaze/*/*",
"scripts",
]
exclude = [
"crates/parked",
"crates/blaze/engine/blaze-hvbox",
"crates/apps",
]
"#;
    let w2 = r#"
[workspace]
members = [
"../crates/apps/*/*",
"../crates/poc/*",
]
exclude = [
"../crates/apps/harness/vendor",
"../crates/blaze/front/blaze-scope",
]
"#;
    let wildcard_4 = Members::of("[workspace]\nmembers = [\"crates/*/*/*\"]\nexclude = [\"crates/blaze/engine/blaze-hvbox\"]\n");
    assert!(wildcard_4.holds("crates/blaze/front/blaze-scope"));
    assert!(wildcard_4.holds("crates/apps/harness/harness"));
    assert!(!wildcard_4.holds("crates/blaze/engine/blaze-hvbox"));
    assert!(!wildcard_4.holds("crates/std/blaze-std"));
    let m1 = Members::of(w1);
    assert!(m1.holds("crates/flat-crate"));
    assert!(!m1.holds("crates/parked"));
    assert!(m1.holds("crates/std/blaze-std"));
    assert!(m1.holds("crates/blaze/front/blaze-scope"));
    assert!(!m1.holds("crates/blaze/engine/blaze-hvbox"));
    assert!(m1.holds("scripts"));

    let m2 = Members::of_in("apps", w2);
    assert!(m2.holds("crates/apps/harness/harness"));
    assert!(m2.holds("crates/poc/blaze-cad"));
    assert!(!m2.holds("crates/apps/harness/vendor"));

    let ws = Workspaces::of(w1, Some(w2));
    // Union: W1 holds blaze-scope even though W2 excludes it; W2 holds apps/harness/harness.
    assert!(ws.holds("crates/blaze/front/blaze-scope"));
    assert!(ws.holds("crates/std/blaze-std"));
    assert!(ws.holds("crates/apps/harness/harness"));
    assert!(ws.holds("crates/poc/blaze-cad"));
    assert!(!ws.holds("crates/apps/harness/vendor"));
    assert!(!ws.holds("crates/blaze/engine/blaze-hvbox"));

    // File-level checks at 2, 3, and 4 levels + excluded subtrees.
    assert!(ws.holds_file(&parts("crates/flat-crate/src/lib.rs")));
    assert!(ws.holds_file(&parts("crates/std/blaze-std/src/lib.rs")));
    assert!(ws.holds_file(&parts("crates/blaze/front/blaze-scope/src/lib.rs")));
    assert!(ws.holds_file(&parts("crates/apps/harness/harness/src/main.rs")));
    assert!(ws.holds_file(&parts("crates/poc/blaze-cad/src/lib.rs")));
    assert!(!ws.holds_file(&parts("crates/apps/harness/vendor/dep/src/lib.rs")));
    assert!(!ws.holds_file(&parts("crates/blaze/engine/blaze-hvbox/src/lib.rs")));
    assert!(!ws.holds_file(&parts("crates/parked/src/lib.rs")));
}

#[test]
fn expand_dirs_and_package_of_resolve_nested_crates() {
    let tree = BaseTree::new().unwrap();
    let root = tree.dir.as_path();
    let put = |rel: &str, text: &str| {
        let full = root.join(rel);
        std::fs::create_dir_all(full.parent().unwrap()).unwrap();
        std::fs::write(&full, text).unwrap();
    };

    let w1 = r#"
[workspace]
members = ["crates/*", "crates/std/*", "crates/blaze/*/*", "utilities"]
exclude = ["crates/blaze/engine/blaze-hvbox", "crates/blaze", "crates/std", "crates/apps", "crates/poc"]
"#;
    let w2 = r#"
[workspace]
members = ["../crates/apps/*/*", "../crates/poc/*"]
exclude = ["../crates/apps/harness/vendor"]
"#;
    put("Cargo.toml", w1);
    put("apps/Cargo.toml", w2);
    put("crates/flat-one/Cargo.toml", "[package]\nname = \"flat-one\"\n");
    put("crates/flat-one/src/lib.rs", "");
    put("crates/std/blaze-std/Cargo.toml", "[package]\nname = \"bstd\"\n");
    put("crates/std/blaze-std/src/lib.rs", "");
    put("crates/blaze/front/blaze-scope/Cargo.toml", "[package]\nname = \"blaze-scope\"\n");
    put("crates/blaze/front/blaze-scope/src/lib.rs", "");
    put("crates/blaze/engine/blaze-hvbox/Cargo.toml", "[package]\nname = \"blaze-hvbox\"\n");
    put("crates/apps/harness/harness/Cargo.toml", "[package]\nname = \"harness\"\n");
    put("crates/apps/harness/harness/src/main.rs", "");
    put("crates/apps/harness/vendor/Cargo.toml", "[package]\nname = \"vendor-root\"\n");
    put("crates/poc/blaze-cad/Cargo.toml", "[package]\nname = \"blaze-cad\"\n");
    put("crates/poc/blaze-cad/src/lib.rs", "");
    put("utilities/Cargo.toml", "[package]\nname = \"utilities\"\n");

    // A rewritten source still present in the checkout earns no move credit.
    let mut since = Since::default();
    since.renamed.push(("crates/flat-one/src/lib.rs".to_owned(), "crates/poc/blaze-cad/src/lib.rs".to_owned()));
    let moves = moves_since(root, "unused", &since, &FileCounts::<1>::new(), |_| unreachable!()).unwrap();
    assert!(moves.files.is_empty());

    let ws = Workspaces::of(w1, Some(w2));
    let expanded = ws.expand_dirs(root).unwrap();
    assert_eq!(
        expanded,
        BTreeSet::from([
            "crates/apps/harness/harness".to_owned(),
            "crates/blaze/front/blaze-scope".to_owned(),
            "crates/flat-one".to_owned(),
            "crates/poc/blaze-cad".to_owned(),
            "crates/std/blaze-std".to_owned(),
            "utilities".to_owned(),
        ])
    );

    let mut pkg_cache = BTreeMap::new();
    assert_eq!(package_of(root, &parts("crates/flat-one/src/lib.rs"), &mut pkg_cache), "flat-one");
    assert_eq!(package_of(root, &parts("crates/std/blaze-std/src/lib.rs"), &mut pkg_cache), "bstd");
    assert_eq!(package_of(root, &parts("crates/blaze/front/blaze-scope/src/lib.rs"), &mut pkg_cache), "blaze-scope");
    assert_eq!(package_of(root, &parts("crates/apps/harness/harness/src/main.rs"), &mut pkg_cache), "harness");
    assert_eq!(package_of(root, &parts("crates/poc/blaze-cad/src/lib.rs"), &mut pkg_cache), "blaze-cad");

    let mut dir_cache = BTreeMap::new();
    assert_eq!(
        crate_dir_of(root, &parts("crates/blaze/front/blaze-scope/src/lib.rs"), &mut dir_cache).as_deref(),
        Some("crates/blaze/front/blaze-scope")
    );
    assert_eq!(
        crate_dir_of(root, &parts("crates/std/blaze-std/src/lib.rs"), &mut dir_cache).as_deref(),
        Some("crates/std/blaze-std")
    );
}
