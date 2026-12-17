use super::{FeatureCfg, FeatureSources, LibFeatures, LibFeaturesOpts, Listed, ScanError, Vector};
use blaze_own::Alloc;

struct Files(&'static [(&'static str, &'static str)]);

impl FeatureSources<'static> for Files {
    fn read(&self, path: &str) -> Option<&'static str> {
        self.0.iter().find(|(p, _)| *p == path).map(|(_, text)| *text)
    }
}

struct Disabled;

impl FeatureCfg for Disabled {
    fn eval(&self, predicate: &str) -> Option<bool> {
        (predicate == "off").then_some(false)
    }
}

fn listed<'a>(files: &'static [(&'static str, &'static str)], alloc: Alloc<'a>) -> Result<Listed<'static, 'a>, ScanError<'a>> {
    let mut features = LibFeatures::new(LibFeaturesOpts { alloc });
    features.scan_with::<Vector, _, _>(&Files(files), files[0].0, &Disabled)?;
    Ok(features.listed(alloc))
}

#[test]
fn feature_lists_ignore_discovery_order_and_repeated_mentions() {
    const A: &str = r#"#[stable(feature = "z")] struct Z;
        macro_rules! a { () => { #[unstable(feature = "m")] fn f() {} } }"#;
    const B: &str = r#"#[stable(feature = "a")] struct A;
        macro_rules! b { () => { #[stable(feature = "z")] #[stable(feature = "m")] #[stable(feature = "b")] fn g() {} } }"#;
    let alloc = blaze_own::testing::heap().alloc();
    for roots in [["/a.rs", "/b.rs"], ["/b.rs", "/a.rs"]] {
        let mut features = LibFeatures::new(LibFeaturesOpts { alloc });
        let files = Files(&[("/a.rs", A), ("/b.rs", B)]);
        for root in roots {
            features.scan_with::<Vector, _, _>(&files, root, &Disabled).expect("scan feature declarations");
        }
        let found = features.listed(alloc);
        assert_eq!(found.declared.as_slice(), &["a", "z"]);
        assert_eq!(found.mentioned.as_slice(), &["b", "m"]);
    }
}

#[test]
fn nested_includes_set_the_file_and_module_directories() {
    const TREE: &[(&str, &str)] = &[
        ("/src/lib.rs", r#"mod inline { include!("sub/a.rs"); mod sibling; }"#),
        ("/src/sub/a.rs", r#"include!("./deep/d.rs"); mod peer;"#),
        ("/src/sub/deep/d.rs", r#"mod child; #[path = "../extra.rs"] mod extra;"#),
        ("/src/sub/deep/child.rs", r#"#[stable(feature = "child")] pub struct Child;"#),
        ("/src/sub/extra.rs", r#"#[stable(feature = "extra")] pub struct Extra;"#),
        ("/src/sub/peer.rs", r#"#[stable(feature = "peer")] pub struct Peer;"#),
        ("/src/inline/sibling.rs", r#"#[stable(feature = "sibling")] pub struct Sibling;"#),
    ];
    let found = listed(TREE, blaze_own::testing::heap().alloc()).expect("included modules");
    assert_eq!(found.declared.as_slice(), &["child", "extra", "peer", "sibling"]);
    assert_eq!(found.files, TREE.len());
}

#[test]
fn include_and_path_decode_rust_strings() {
    const TREE: &[(&str, &str)] = &[
        ("/lib.rs", r##"include!["\x61.rs"]; include![r"a.rs"]; include![r#"\x61.rs"#];
            #[path = "\u{62}\
                .rs"] mod b;"##),
        ("/a.rs", r#"#[stable(feature = "a")] pub struct A;"#),
        (r"/\x61.rs", r#"#[stable(feature = "raw")] pub struct Raw;"#),
        ("/b.rs", r#"#[stable(feature = "b")] pub struct B;"#),
    ];
    let alloc = blaze_own::testing::heap().alloc();
    let found = listed(TREE, alloc).expect("decoded paths");
    assert_eq!(found.declared.as_slice(), &["a", "b", "raw"]);
    assert_eq!(found.files, 5);
    const CRLF: &[(&str, &str)] = &[("/lib.rs", "include!(\"a\\\r\n\t.rs\");"), ("/a.rs", "")];
    assert_eq!(listed(CRLF, alloc).expect("CRLF continuation").files, 2);
    const RAW: &[(&str, &str)] = &[("/lib.rs", "include!(r\"a\r\n.rs\");"), ("/a\n.rs", "")];
    assert_eq!(listed(RAW, alloc).expect("raw CRLF").files, 2);
    for files in [
        &[("/lib.rs", "include!(r\"a\r.rs\");")],
        &[("/lib.rs", "include!(\"a\\\n\r.rs\");")],
        &[("/lib.rs", r#"#[path = "a.rs"suffix] mod bad;"#)],
        &[("/lib.rs", r#"include!["\q.rs"];"#)],
        &[("/lib.rs", r#"#[path = "\xGG.rs"] mod bad;"#)],
        &[("/lib.rs", r#"include!(br"a.rs");"#)],
        &[("/lib.rs", "include!(c\"a.rs\");")],
    ] {
        assert!(matches!(listed(files, alloc), Err(ScanError::Unfollowed { .. })));
    }
}

#[test]
fn disabled_include_checks_groups_without_following_paths() {
    let alloc = blaze_own::testing::heap().alloc();
    const OFF: &[(&str, &str)] = &[("/lib.rs", r#"#[cfg(off)] include!["a.rs"]; #[cfg(off)] include![concat!("a", ".rs")];"#)];
    assert_eq!(listed(OFF, alloc).expect("disabled include").files, 1);
    for files in [
        &[("/lib.rs", r#"#[cfg(off)] include!["a.rs");"#)],
        &[("/lib.rs", r#"#[cfg(off)] include![concat!("a.rs"}];"#)],
    ] {
        assert!(matches!(listed(files, alloc), Err(ScanError::Text { .. })));
    }
}

#[test]
fn include_rejects_mismatched_closers_before_reading_the_file() {
    let alloc = blaze_own::testing::heap().alloc();
    for files in [
        &[("/lib.rs", r#"include!("a.rs"];"#)],
        &[("/lib.rs", r#"include!["a.rs"};"#)],
        &[("/lib.rs", r#"include!{"a.rs")"#)],
    ] {
        assert!(matches!(listed(files, alloc), Err(ScanError::Text { at: 15, .. })));
    }
}

#[test]
fn borrowed_scanner_needs_only_source_text_and_predicates() {
    struct Fixture;
    impl FeatureSources<'static> for Fixture {
        fn read(&self, path: &str) -> Option<&'static str> {
            match path {
                "/lib.rs" => Some(r#"#[cfg(on)] include!["sub/a.rs",]; #[cfg(off)] mod missing;"#),
                "/sub/a.rs" => Some(r#"#[unstable(feature = "local")] pub fn local() {}"#),
                _ => None,
            }
        }
    }
    impl FeatureCfg for Fixture {
        fn eval(&self, predicate: &str) -> Option<bool> {
            match predicate {
                "on" => Some(true),
                "off" => Some(false),
                _ => None,
            }
        }
    }
    let alloc = blaze_own::testing::heap().alloc();
    let mut scanner = LibFeatures::new(LibFeaturesOpts { alloc });
    scanner.scan_with::<Vector, _, _>(&Fixture, "/lib.rs", &Fixture).expect("borrowed input");
    let found = scanner.listed(alloc);
    assert_eq!(found.declared.as_slice(), &["local"]);
    assert_eq!(found.files, 2);
}

#[test]
fn relative_sources_keep_unresolved_parents() {
    const TREE: &[(&str, &str)] = &[
        ("../lib.rs", r#"include!("sub/../../a.rs"); #[path = "/../b.rs"] mod b;"#),
        ("../../a.rs", r#"#[stable(feature = "a")] struct A;"#),
        ("/b.rs", r#"#[stable(feature = "b")] struct B;"#),
    ];
    let found = listed(TREE, blaze_own::testing::heap().alloc()).expect("relative paths");
    assert_eq!(found.declared.as_slice(), &["a", "b"]);
}

#[test]
fn malformed_groups_cannot_end_the_scan_or_declare_features() {
    let alloc = blaze_own::testing::heap().alloc();
    for files in [
        &[("/lib.rs", r#"} #[stable(feature = "hidden")] struct S;"#)],
        &[("/lib.rs", "mod incomplete {")],
        &[("/lib.rs", "mod wrong { ]")],
        &[("/lib.rs", "mod }")],
        &[("/lib.rs", "macro_rules! ] {}")],
        &[("/lib.rs", "fn f() { ]")],
        &[("/lib.rs", "enum E { V(u8} }")],
        &[("/lib.rs", "cfg_select! { _ => { } ]")],
        &[("/lib.rs", "#[cfg_attr(off, stable()] struct S;")],
        &[("/lib.rs", r#"#[stable(feature = "bad"] ] struct S;"#)],
        &[("/lib.rs", r#"#[stable(feature = "bad")) struct S;"#)],
        &[("/lib.rs", r#"#[stable(feature = "orphan")]"#)],
        &[("/lib.rs", r#"#[stable(feature = "orphan")];"#)],
        &[("/lib.rs", r#"enum E { #[stable(feature = "orphan")] }"#)],
        &[("/lib.rs", r#"struct S(#[stable(feature = "orphan")], u8);"#)],
        &[("/lib.rs", r#"#[stable(feature = "a", feature = "b")] struct S;"#)],
    ] {
        assert!(matches!(listed(files, alloc), Err(ScanError::Text { .. })));
    }
}

#[test]
fn stability_requires_a_borrowable_string_feature() {
    let alloc = blaze_own::testing::heap().alloc();
    for files in [
        &[("/lib.rs", r#"#[unstable(feature = b"bad")] struct S;"#)],
        &[("/lib.rs", r#"#[unstable(feature = "bad"suffix)] struct S;"#)],
        &[("/lib.rs", r#"#[unstable(feature = "\x61")] struct S;"#)],
        &[("/lib.rs", r#"#[unstable(feature = "")] struct S;"#)],
        &[("/lib.rs", r#"#[unstable(issue = "none")] struct S;"#)],
    ] {
        assert!(matches!(listed(files, alloc), Err(ScanError::Unfollowed { .. })));
    }
    const VALID: &[(&str, &str)] = &[("/lib.rs", r#"#[unstable(issue = "none", feature = r"ok",)] struct S;"#)];
    assert_eq!(listed(VALID, alloc).expect("raw feature").declared.as_slice(), &["ok"]);
}

#[test]
fn failed_attribute_does_not_retain_pending_features() {
    let alloc = blaze_own::testing::heap().alloc();
    let mut features = LibFeatures::new(LibFeaturesOpts { alloc });
    let files = Files(&[("/bad.rs", r#"#[stable(feature = "lost")"#), ("/ok.rs", "")]);
    assert!(matches!(features.scan_with::<Vector, _, _>(&files, "/bad.rs", &Disabled), Err(ScanError::Text { .. })));
    assert!(features.pending.is_empty());
    features.scan_with::<Vector, _, _>(&files, "/ok.rs", &Disabled).expect("next scan");
    assert!(features.listed(alloc).declared.as_slice().is_empty());
}
