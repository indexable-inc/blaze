use super::{Lang, detect, detect_from_extension};

mod validation;

#[test]
fn test_detect_rust() {
    assert_eq!(detect("src/main.rs"), Some(Lang::Rust));
}

#[test]
fn test_detect_python() {
    assert_eq!(detect("script.py"), Some(Lang::Python));
    assert_eq!(detect("types.pyi"), Some(Lang::Python));
}

#[test]
fn test_detect_toml() {
    assert_eq!(detect("Cargo.toml"), Some(Lang::Toml));
    assert_eq!(detect("clippy.toml"), Some(Lang::Toml));
    assert_eq!(detect("crates/app/Cargo.toml/"), Some(Lang::Toml));
}

#[test]
fn test_detect_unknown() {
    assert_eq!(detect("file.xyz"), None);
    assert_eq!(detect("flake.nix"), None);
    assert_eq!(detect("BUCK"), None);
    // A leading `.` starts the name, not an extension; no name, no language.
    assert_eq!(detect("dir/.rs"), None);
    assert_eq!(detect(""), None);
    assert_eq!(detect("src/.."), None);
}

#[test]
fn test_detect_from_extension() {
    assert_eq!(detect_from_extension("rs"), Some(Lang::Rust));
    assert_eq!(detect_from_extension(".rs"), Some(Lang::Rust));
    assert_eq!(detect_from_extension("toml"), Some(Lang::Toml));
    assert_eq!(detect_from_extension("py"), Some(Lang::Python));
    assert_eq!(detect_from_extension("unknown"), None);
}
