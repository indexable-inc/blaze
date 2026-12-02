//! Tests for `[workspace.metadata.blaze.unsafe-scripts]` parsing, matching, exact line/column
//! refusals, and rule-21 determinism independent of TOML key order or free-form `reason` text.

use blaze_toml::{Document, Limits};

use super::{CanonicalPolicyEntry, UnsafeScriptAllowlist, UnsafeScriptKind};

fn parse_err(text: &str) -> std::string::String {
    let alloc = blaze_own::testing::heap().alloc();
    Document::with_parsed(text, Limits::CARGO, alloc, |doc| {
        UnsafeScriptAllowlist::read(doc, alloc)
            .expect_err("expected refusal")
            .to_string()
    })
    .expect("valid TOML")
}

#[test]
fn absent_or_empty_table_allows_nothing() {
    let alloc = blaze_own::testing::heap().alloc();
    for text in [
        "[workspace]\nmembers = []\n",
        "[workspace.metadata.blaze]\nlock = \"required\"\n",
        "[workspace.metadata.blaze.unsafe-scripts]\n",
    ] {
        let list = Document::with_parsed(text, Limits::CARGO, alloc, |doc| {
            UnsafeScriptAllowlist::read(doc, alloc)
        })
        .expect("TOML")
        .expect("read");
        assert!(list.is_empty());
        assert_eq!(list.len(), 0);
        assert!(list.matches("foo", "1.0.0", UnsafeScriptKind::BuildScript).is_none());
        assert!(!list.policy_digest_for("foo", "1.0.0", UnsafeScriptKind::BuildScript));
    }
}

#[test]
fn valid_parsing_defaults_and_kind_filtering() {
    let text = r#"
[workspace.metadata.blaze.unsafe-scripts]
default-both = { reason = "uses raw FFI in both surfaces" }

[workspace.metadata.blaze.unsafe-scripts.only-script]
reason = "invokes vendored build helper"
kind = "build-script"

[workspace.metadata.blaze.unsafe-scripts.only-macro]
reason = "uses raw pointer table"
kind = "proc-macro"

[workspace.metadata.blaze.unsafe-scripts.explicit-both]
reason = "audited both surfaces"
kind = "both"
"#;
    let alloc = blaze_own::testing::heap().alloc();
    let list = Document::with_parsed(text, Limits::CARGO, alloc, |doc| {
        UnsafeScriptAllowlist::read(doc, alloc)
    })
    .expect("TOML")
    .expect("read");
    assert_eq!(list.len(), 4);

    // Entries are stored sorted by package name.
    let names: std::vec::Vec<&str> = list.entries.iter().map(|e| e.package.as_str()).collect();
    assert_eq!(names, ["default-both", "explicit-both", "only-macro", "only-script"]);

    // Default kind is `Both`.
    let default_entry = list
        .matches("default-both", "0.1.0", UnsafeScriptKind::BuildScript)
        .expect("default-both build-script");
    assert_eq!(default_entry.kind, UnsafeScriptKind::Both);
    assert_eq!(default_entry.reason.as_str(), "uses raw FFI in both surfaces");
    assert!(list.policy_digest_for("default-both", "9.9.9", UnsafeScriptKind::ProcMacro));
    assert!(list.policy_digest_for("default-both", "9.9.9", UnsafeScriptKind::Both));

    // `build-script` only authorizes BuildScript, not ProcMacro or Both.
    assert!(list.matches("only-script", "1.0.0", UnsafeScriptKind::BuildScript).is_some());
    assert!(list.matches("only-script", "1.0.0", UnsafeScriptKind::ProcMacro).is_none());
    assert!(list.matches("only-script", "1.0.0", UnsafeScriptKind::Both).is_none());
    assert!(list.policy_digest_for("only-script", "1.0.0", UnsafeScriptKind::BuildScript));
    assert!(!list.policy_digest_for("only-script", "1.0.0", UnsafeScriptKind::ProcMacro));

    // `proc-macro` only authorizes ProcMacro, not BuildScript or Both.
    assert!(list.matches("only-macro", "2.0.0", UnsafeScriptKind::ProcMacro).is_some());
    assert!(list.matches("only-macro", "2.0.0", UnsafeScriptKind::BuildScript).is_none());
    assert!(list.matches("only-macro", "2.0.0", UnsafeScriptKind::Both).is_none());

    // `explicit-both` authorizes all kinds.
    assert!(list.policy_digest_for("explicit-both", "1.0.0", UnsafeScriptKind::BuildScript));
    assert!(list.policy_digest_for("explicit-both", "1.0.0", UnsafeScriptKind::ProcMacro));
    assert!(list.policy_digest_for("explicit-both", "1.0.0", UnsafeScriptKind::Both));
}

#[test]
fn version_pinning_via_key_and_field_and_specificity() {
    let text = r#"
[workspace.metadata.blaze.unsafe-scripts."pinned-key@1.2.3"]
reason = "audited 1.2.3 build script"
kind = "build-script"

[workspace.metadata.blaze.unsafe-scripts.pinned-field]
version = "0.4.0-alpha.1"
reason = "audited prerelease proc-macro"
kind = "proc-macro"

[workspace.metadata.blaze.unsafe-scripts.layered]
reason = "general proc-macro allow"
kind = "proc-macro"

[workspace.metadata.blaze.unsafe-scripts."layered@2.0.0"]
reason = "2.0.0 also needs build-script"
kind = "both"
"#;
    let alloc = blaze_own::testing::heap().alloc();
    let list = Document::with_parsed(text, Limits::CARGO, alloc, |doc| {
        UnsafeScriptAllowlist::read(doc, alloc)
    })
    .expect("TOML")
    .expect("read");

    // Key-pinned entry matches only 1.2.3.
    let e = list
        .matches("pinned-key", "1.2.3", UnsafeScriptKind::BuildScript)
        .expect("1.2.3 matches");
    assert_eq!(e.version.as_ref().map(|v| v.as_str()), Some("1.2.3"));
    assert!(list.matches("pinned-key", "1.2.4", UnsafeScriptKind::BuildScript).is_none());
    assert!(!list.policy_digest_for("pinned-key", "1.2.4", UnsafeScriptKind::BuildScript));

    // Field-pinned entry matches only 0.4.0-alpha.1.
    assert!(list.policy_digest_for("pinned-field", "0.4.0-alpha.1", UnsafeScriptKind::ProcMacro));
    assert!(!list.policy_digest_for("pinned-field", "0.4.0", UnsafeScriptKind::ProcMacro));

    // When both unpinned and version-pinned entries exist, exact pin wins for matching version.
    let specific = list
        .matches("layered", "2.0.0", UnsafeScriptKind::ProcMacro)
        .expect("layered 2.0.0");
    assert_eq!(specific.version.as_ref().map(|v| v.as_str()), Some("2.0.0"));
    assert_eq!(specific.reason.as_str(), "2.0.0 also needs build-script");
    assert!(list.policy_digest_for("layered", "2.0.0", UnsafeScriptKind::BuildScript));

    // Other versions fall back to the unpinned entry (`ProcMacro` only).
    let general = list
        .matches("layered", "3.0.0", UnsafeScriptKind::ProcMacro)
        .expect("layered 3.0.0");
    assert!(general.version.is_none());
    assert!(!list.policy_digest_for("layered", "3.0.0", UnsafeScriptKind::BuildScript));
}

#[test]
fn refuses_unknown_keys_with_exact_line_and_column() {
    let text = "\
[workspace.metadata.blaze.unsafe-scripts.foo]
reason = \"audited\"
kind = \"proc-macro\"
unsandboxed = true
";
    let err = parse_err(text);
    assert!(err.starts_with("Cargo.toml:4:"), "expected line 4: {err}");
    assert!(err.contains("unknown field \"unsandboxed\""), "{err}");
    assert!(err.contains("\"reason\""), "known keys listed: {err}");
    assert!(err.contains("\"version\""), "known keys listed: {err}");
    assert!(err.contains("\"kind\""), "known keys listed: {err}");
}

#[test]
fn refuses_empty_or_missing_reason_with_exact_line_and_column() {
    let empty = "\
[workspace.metadata.blaze.unsafe-scripts.foo]
kind = \"build-script\"
reason = \"\"
";
    let err = parse_err(empty);
    assert!(err.starts_with("Cargo.toml:3:10:"), "expected line 3 col 10: {err}");
    assert!(err.contains("foo.reason: not a non-empty reason"), "{err}");

    let whitespace = "\
[workspace.metadata.blaze.unsafe-scripts.foo]
reason = \"   \t \"
";
    let ws_err = parse_err(whitespace);
    assert!(ws_err.starts_with("Cargo.toml:2:10:"), "expected line 2 col 10: {ws_err}");
    assert!(ws_err.contains("foo.reason: not a non-empty reason"), "{ws_err}");

    let missing = "\
[workspace.metadata.blaze.unsafe-scripts.foo]
kind = \"build-script\"
";
    let miss_err = parse_err(missing);
    assert!(miss_err.starts_with("Cargo.toml:1:1:"), "expected table line 1 col 1: {miss_err}");
    assert!(miss_err.contains("foo.reason: missing"), "{miss_err}");
}

#[test]
fn refuses_invalid_kind_version_key_and_duplicates() {
    let bad_kind = "\
[workspace.metadata.blaze.unsafe-scripts.foo]
reason = \"audited\"
kind = \"proc_macro\"
";
    let err = parse_err(bad_kind);
    assert!(err.starts_with("Cargo.toml:3:8:"), "expected line 3 col 8: {err}");
    assert!(err.contains("unknown variant \"proc_macro\""), "{err}");
    assert!(err.contains("\"proc-macro\""), "{err}");

    let bad_key = "\
[workspace.metadata.blaze.unsafe-scripts.\"9bad\"]
reason = \"audited\"
";
    assert!(parse_err(bad_key).contains("package name"));

    let bad_key_ver = "\
[workspace.metadata.blaze.unsafe-scripts.\"foo@not-semver\"]
reason = \"audited\"
";
    assert!(parse_err(bad_key_ver).contains("semver version"));

    let bad_field_ver = "\
[workspace.metadata.blaze.unsafe-scripts.foo]
reason = \"audited\"
version = \"v1.2.3\"
";
    let ver_err = parse_err(bad_field_ver);
    assert!(ver_err.starts_with("Cargo.toml:3:11:"), "expected line 3 col 11: {ver_err}");
    assert!(ver_err.contains("semver version"), "{ver_err}");

    let double_pin = "\
[workspace.metadata.blaze.unsafe-scripts.\"foo@1.2.3\"]
reason = \"audited\"
version = \"1.2.3\"
";
    let pin_err = parse_err(double_pin);
    assert!(pin_err.starts_with("Cargo.toml:3:11:"), "expected line 3 col 11: {pin_err}");
    assert!(pin_err.contains("already pinned"), "{pin_err}");

    let duplicate = "\
[workspace.metadata.blaze.unsafe-scripts.foo]
version = \"1.2.3\"
reason = \"first\"

[workspace.metadata.blaze.unsafe-scripts.\"foo@1.2.3\"]
reason = \"second\"
";
    let dup_err = parse_err(duplicate);
    assert!(dup_err.starts_with("Cargo.toml:5:1:"), "expected second table on line 5: {dup_err}");
    assert!(dup_err.contains("duplicate allowlist entry"), "{dup_err}");
}

#[test]
fn canonical_policy_and_digest_ignore_key_order_spelling_and_reason() {
    let first = r#"
[workspace.metadata.blaze.unsafe-scripts.zeta]
reason = "reason one"
kind = "proc-macro"

[workspace.metadata.blaze.unsafe-scripts."alpha@1.2.3"]
reason = "pinned in key with note A"
kind = "build-script"

[workspace.metadata.blaze.unsafe-scripts.beta]
reason = "default kind note A"
"#;

    let reordered_and_reworded = r#"
[workspace.metadata.blaze.unsafe-scripts.beta]
kind = "both"
reason = "completely rewritten justification for beta"

[workspace.metadata.blaze.unsafe-scripts.alpha]
version = "1.2.3"
kind = "build-script"
reason = "pinned in field with totally different prose"

[workspace.metadata.blaze.unsafe-scripts.zeta]
reason = "updated audit link https://example.invalid/ticket-42"
kind = "proc-macro"
"#;

    let alloc = blaze_own::testing::heap().alloc();
    let list_a = Document::with_parsed(first, Limits::CARGO, alloc, |doc_a| {
        UnsafeScriptAllowlist::read(doc_a, alloc)
    })
    .expect("doc_a")
    .expect("list_a");
    let list_b = Document::with_parsed(reordered_and_reworded, Limits::CARGO, alloc, |doc_b| {
        UnsafeScriptAllowlist::read(doc_b, alloc)
    })
    .expect("doc_b")
    .expect("list_b");

    assert!(list_a.policy_eq(&list_b));

    let canon_a: std::vec::Vec<CanonicalPolicyEntry<'_>> = list_a.canonical_policy().collect();
    let canon_b: std::vec::Vec<CanonicalPolicyEntry<'_>> = list_b.canonical_policy().collect();
    assert_eq!(canon_a, canon_b);
    assert_eq!(
        canon_a,
        [
            CanonicalPolicyEntry {
                package: "alpha",
                version: Some("1.2.3"),
                kind: UnsafeScriptKind::BuildScript,
            },
            CanonicalPolicyEntry {
                package: "beta",
                version: None,
                kind: UnsafeScriptKind::Both,
            },
            CanonicalPolicyEntry {
                package: "zeta",
                version: None,
                kind: UnsafeScriptKind::ProcMacro,
            },
        ]
    );

    let mut rendered_a = std::string::String::new();
    let mut rendered_b = std::string::String::new();
    list_a.write_canonical_policy(&mut rendered_a).expect("write a");
    list_b.write_canonical_policy(&mut rendered_b).expect("write b");
    assert_eq!(rendered_a, rendered_b);
    assert_eq!(rendered_a, "alpha@1.2.3\tbuild-script\nbeta\tboth\nzeta\tproc-macro\n");

    for (pkg, ver, kind) in [
        ("alpha", "1.2.3", UnsafeScriptKind::BuildScript),
        ("alpha", "1.2.3", UnsafeScriptKind::ProcMacro),
        ("alpha", "1.2.4", UnsafeScriptKind::BuildScript),
        ("beta", "0.1.0", UnsafeScriptKind::BuildScript),
        ("beta", "0.1.0", UnsafeScriptKind::ProcMacro),
        ("zeta", "5.0.0", UnsafeScriptKind::ProcMacro),
        ("zeta", "5.0.0", UnsafeScriptKind::BuildScript),
    ] {
        assert_eq!(
            list_a.policy_digest_for(pkg, ver, kind),
            list_b.policy_digest_for(pkg, ver, kind),
            "mismatch for {pkg}@{ver} ({kind})"
        );
    }
}
