//! The native-input reader: what it takes, and that each refusal names the key, the path and
//! why. Each test flips by the one line of the manifest or pin it writes.

use blaze_own::{Alloc, String, format_in, testing::heap};
use blaze_toml::{Document, Limits};

use super::{CSafetyMode, GuestPath, NativeInputs, NativePin, PackageNativeC, PackageNativeRefused, TreePin};

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

fn read(text: &str) -> Result<usize, String<Alloc<'static>>> {
    let alloc = blaze_own::testing::heap().alloc();
    Document::with_parsed(text, Limits::CARGO, alloc, |doc| {
        NativeInputs::read(doc, alloc).map(|inputs| inputs.inputs.len()).map_err(|refused| format_in!(alloc, "{refused}"))
    })
    .map_err(|error| format_in!(alloc, "invalid TOML: {error}"))?
}

const TWO: &str = r#"
[workspace.metadata.blaze.native.llvm]
pin = "pins/llvm.json"
env = "LLVM_SYS_231_PREFIX"
packages = ["llvm-sys", "blaze-stencil/llvm-stencils"]

[workspace.metadata.blaze.native.cef]
pin = "pins/cef.json"
env = "CEF_PATH"
packages = ["cef-dll-sys"]
"#;

#[test]
fn two_inputs_are_read_sorted_with_their_grants() -> TestResult {
    let alloc = blaze_own::testing::heap().alloc();
    let inputs = Document::with_parsed(TWO, Limits::CARGO, alloc, |doc| NativeInputs::read(doc, alloc))??;
    assert!(inputs.inputs.iter().map(|input| input.name.as_str()).eq(["cef", "llvm"]));
    let llvm = inputs.get("llvm").ok_or("missing llvm input")?;
    assert!(llvm.granted("llvm-sys", |_| false));
    assert!(!llvm.granted("blaze-stencil", |_| false), "the feature is off");
    assert!(llvm.granted("blaze-stencil", |feature| feature == "llvm-stencils"));
    assert!(!llvm.granted("cef-dll-sys", |_| true));
    assert_eq!(format_in!(alloc, "{}", inputs.get("cef").ok_or("missing cef input")?.mount()).as_str(), "/native/cef");
    assert_eq!(format_in!(alloc, "{}", GuestPath { name: "x" }).as_str(), "/native/x");
    Ok(())
}

#[test]
fn no_table_is_no_inputs() {
    assert_eq!(read("[workspace]\nmembers = []\n[workspace.metadata.blaze]\nlock = \"required\"\n"), Ok(0));
}

#[test]
fn an_unknown_key_is_refused_by_name_with_the_known_ones() -> TestResult {
    let error = read("[workspace.metadata.blaze.native.cef]\npin = \"pins/cef.json\"\nenvs = \"CEF_PATH\"\nenv = \"CEF_PATH\"\npackages = [\"cef-dll-sys\"]\n").err().ok_or("expected refusal")?;
    assert!(error.contains("unknown field \"envs\""), "{error}");
    assert!(error.contains("\"env\""), "the known keys are listed: {error}");
    assert!(error.starts_with("Cargo.toml:1:"), "the table's line: {error}");
    Ok(())
}

#[test]
fn the_old_sandbox_opt_out_is_not_a_native_key() -> TestResult {
    let error = read("[workspace.metadata.blaze.native.x]\npin = \"p.json\"\nenv = \"X_DIR\"\npackages = [\"x\"]\nunsandboxed = true\n").err().ok_or("expected refusal")?;
    assert!(error.contains("unknown field \"unsandboxed\""), "{error}");
    Ok(())
}

#[test]
fn a_missing_key_is_refused_by_its_path() -> TestResult {
    let error = read("[workspace.metadata.blaze.native.cef]\npin = \"pins/cef.json\"\npackages = [\"cef-dll-sys\"]\n").err().ok_or("expected refusal")?;
    assert!(error.contains("cef.env: missing"), "{error}");
    Ok(())
}

#[test]
fn a_variable_blaze_sets_is_refused() -> TestResult {
    for var in ["OUT_DIR", "CARGO_MANIFEST_DIR", "DEP_Z_INCLUDE", "PATH", "lower"] {
        let text = format_in!(heap().alloc(), "[workspace.metadata.blaze.native.x]\npin = \"p.json\"\nenv = \"{var}\"\npackages = [\"x\"]\n");
        let error = read(&text).err().ok_or("expected refusal")?;
        assert!(error.contains("x.env: not a variable name"), "{var}: {error}");
    }
    Ok(())
}

#[test]
fn one_variable_set_by_two_inputs_is_refused() -> TestResult {
    let text = "[workspace.metadata.blaze.native.a]\npin = \"a.json\"\nenv = \"SAME\"\npackages = [\"a\"]\n\
                [workspace.metadata.blaze.native.b]\npin = \"b.json\"\nenv = \"SAME\"\npackages = [\"b\"]\n";
    let error = read(text).err().ok_or("expected refusal")?;
    assert!(error.contains("already set by the native input `a`"), "{error}");
    Ok(())
}

#[test]
fn a_date_is_not_a_pin_path() -> TestResult {
    let suffix = "env = 'X_DIR'\npackages = ['x']\n";
    let header = "[workspace.metadata.blaze.native.x]";
    let text = format_in!(heap().alloc(), "{header}\npin = 2026-01-02\n{suffix}");
    assert!(read(&text).err().ok_or("expected refusal")?.contains("found a datetime"));
    let quoted = format_in!(heap().alloc(), "{header}\npin = '2026-01-02'\n{suffix}");
    assert_eq!(read(&quoted), Ok(1));
    Ok(())
}

#[test]
fn a_pin_path_that_leaves_the_workspace_is_refused() -> TestResult {
    for pin in ["../pins/cef.json", "/etc/cef.json", "pins//cef.json", "pins/./cef.json", "pins/C:/cef.json", r"pins\\cef.json"] {
        let text = format_in!(heap().alloc(), "[workspace.metadata.blaze.native.x]\npin = \"{pin}\"\nenv = \"X_DIR\"\npackages = [\"x\"]\n");
        let error = read(&text).err().ok_or("expected refusal")?;
        assert!(error.contains("x.pin: not a workspace-relative path"), "{pin}: {error}");
    }
    Ok(())
}

#[test]
fn a_bad_name_or_grant_is_refused() -> TestResult {
    assert!(read("[workspace.metadata.blaze.native.CEF]\npin = \"p.json\"\nenv = \"X\"\npackages = [\"x\"]\n").err().ok_or("expected refusal")?.contains("native input name"));
    assert!(read("[workspace.metadata.blaze.native.x]\npin = \"p.json\"\nenv = \"X\"\npackages = []\n").err().ok_or("expected refusal")?.contains("granted to no package"));
    assert!(read("[workspace.metadata.blaze.native.x]\npin = \"p.json\"\nenv = \"X\"\npackages = [\"x/\"]\n").err().ok_or("expected refusal")?.contains("feature name"));
    assert!(read("[workspace.metadata.blaze.native.x]\npin = \"p.json\"\nenv = \"X\"\npackages = [\"9x\"]\n").err().ok_or("expected refusal")?.contains("package name"));
    Ok(())
}

fn pin(text: &str) -> Result<(), String<Alloc<'static>>> {
    let alloc = heap().alloc();
    NativePin::read(text.as_bytes(), alloc).map(|_| ()).map_err(|error| format_in!(alloc, "{error}"))
}

#[test]
fn the_checked_in_cef_pin_reads_with_its_tree_pending() -> TestResult {
    let alloc = blaze_own::testing::heap().alloc();
    let read = NativePin::read(include_bytes!("../../../../tools/pins/cef.json"), alloc)?;
    let archive = read.archive("aarch64-apple-darwin").ok_or("missing Mac archive")?;
    assert_eq!(archive.size, 135_024_501);
    assert_eq!(archive.sha256[..4], [0xa2, 0x7f, 0x1d, 0x85]);
    assert_eq!(archive.tree, TreePin::Pending);
    assert!(read.archive("x86_64-unknown-linux-gnu").is_none());
    Ok(())
}

const ARCHIVE: &str = r#""name": "a.tar.gz", "size": 10, "sha256": "0000000000000000000000000000000000000000000000000000000000000000", "tree": "PENDING""#;

#[test]
fn a_pin_refuses_unknown_keys_bad_digests_and_insecure_releases() -> TestResult {
    let alloc = heap().alloc();
    let good = format_in!(alloc, r#"{{"version": "1", "release": "https://h/", "targets": {{"t": {{{ARCHIVE}}}}}}}"#);
    assert_eq!(pin(&good), Ok(()));
    for (from, to, expected) in [
        ("\"size\"", "\"bytes\": 1, \"size\"", "unknown field \"bytes\""),
        ("\"0000000000000000000000000000000000000000000000000000000000000000\"", "\"00\"", "not a SHA-256"),
        ("https://h/", "http://h/", "not a release URL"),
        ("\"size\": 10", "\"size\": 0", "not a archive size"),
        ("a.tar.gz", "../a.tar.gz", "archive name"),
        ("\"PENDING\"", "\"pending\"", "tree digest"),
    ] {
        let (before, after) = good.split_once(from).ok_or("fixture lacks field to change")?;
        let bad = format_in!(alloc, "{before}{to}{after}");
        assert!(pin(&bad).err().ok_or("expected refusal")?.contains(expected));
    }
    Ok(())
}

// Keep fixture syntax and edition failures separate from the refusal under test.
fn read_c(text: &str) -> TestResult<Result<PackageNativeC<'static>, PackageNativeRefused<'static>>> {
    let alloc = blaze_own::testing::heap().alloc();
    Document::with_parsed(text, Limits::CARGO, alloc, |doc| -> TestResult<_> {
        let edition = doc.root().get("package").and_then(|package| package.get("edition")).and_then(|item| item.as_str());
        let edition = match edition {
            Some(spelling) => edition::PackageEdition::of_manifest(spelling)?,
            None => edition::PackageEdition::DEFAULT,
        };
        Ok(PackageNativeC::read(doc, edition, alloc))
    })?
}

#[test]
fn a_flat_c_unit_reads_and_renders_all_fields() -> TestResult {
    let text = r#"[package.metadata.blaze.native]
sources = ["src/a.c", "src/b.c"]
include_dirs = ["include", "vendor/include"]
defines = ["FOO", "BAR=42", "EMPTY=", 'TEXT="hello=world"']
link_libs = ["m", "stdc++", "my-lib_2"]
safety = "checked"
std = "c17"
"#;
    let parsed = read_c(text)??;
    assert_eq!(parsed.units.len(), 1);
    let unit = &parsed.units[0];
    assert_eq!(unit.name.as_str(), "default");
    assert!(unit.sources.iter().map(|s| s.as_str()).eq(["src/a.c", "src/b.c"]));
    assert!(unit.include_dirs.iter().map(|s| s.as_str()).eq(["include", "vendor/include"]));
    let defines = unit.defines.iter().map(|d| (d.name.as_str(), d.value.as_ref().map(|s| s.as_str())));
    assert!(defines.eq([("FOO", None), ("BAR", Some("42")), ("EMPTY", Some("")), ("TEXT", Some("\"hello=world\""))]));
    assert!(unit.link_libs.iter().map(|s| s.as_str()).eq(["m", "stdc++", "my-lib_2"]));
    assert_eq!(unit.safety, CSafetyMode::CheckedPointers);
    assert_eq!(unit.dialect.map(blaze_c::CDialect::as_str), Some("c17"));
    let rendered = parsed.render_toml(blaze_own::testing::heap().alloc());
    assert!(rendered.contains(r#""TEXT=\"hello=world\"""#));
    assert_eq!(read_c(rendered.as_str())??, parsed);
    Ok(())
}

#[test]
fn native_c_defaults_follow_the_edition_when_opted_in() -> TestResult {
    for (edition, safety) in [
        ("blaze-2026.11", CSafetyMode::CheckedPointers),
        ("blaze-2027", CSafetyMode::CheckedPointers),
        ("2024", CSafetyMode::RawC),
    ] {
        let text = format_in!(heap().alloc(), "[package]\nedition = {edition:?}\n[package.metadata.blaze.native]\nsources = [\"a.c\"]\n");
        let parsed = read_c(&text)??;
        assert_eq!(parsed.units[0].safety, safety);
        let rendered = parsed.render_toml(blaze_own::testing::heap().alloc());
        assert_eq!(read_c(rendered.as_str())??, parsed);
    }
    let explicit = r#"[package]
edition = "blaze-2027"
[package.metadata.blaze.native]
sources = ["a.c"]
safety = "raw"
"#;
    assert_eq!(read_c(explicit)??.units[0].safety, CSafetyMode::RawC);
    let with_build_script = "[package]\nname = \"with-build-script\"\nedition = \"2024\"\nbuild = \"build.rs\"\n";
    assert!(read_c(with_build_script)??.units.is_empty());
    Ok(())
}

#[test]
fn named_c_units_are_sorted_and_rendered_with_their_own_safety() -> TestResult {
    let text = r#"[package.metadata.blaze.native.fast]
sources = ["fast.c"]
safety = "raw"

[package.metadata.blaze.native.crypto]
sources = ["crypto.c"]
safety = "sfi"
std = "gnu23"

[package.metadata.blaze.native."shared.util"]
sources = ["shared.c"]

[package.metadata.blaze.native.sources]
sources = ["sources.c"]
"#;
    let parsed = read_c(text)??;
    let units = parsed.units.iter().map(|unit| (unit.name.as_str(), unit.safety));
    assert!(units.eq([
        ("crypto", CSafetyMode::LeanSfi),
        ("fast", CSafetyMode::RawC),
        ("shared.util", CSafetyMode::RawC),
        ("sources", CSafetyMode::RawC),
    ]));
    let rendered = parsed.render_toml(blaze_own::testing::heap().alloc());
    assert!(rendered.as_str().starts_with("[package.metadata.blaze.native.crypto]\n"));
    assert_eq!(read_c(rendered.as_str())??, parsed);
    Ok(())
}

#[test]
fn native_c_accepts_every_declared_dialect() -> TestResult {
    for dialect in ["c11", "c17", "c23", "gnu11", "gnu17", "gnu23"] {
        let text = format_in!(heap().alloc(), "[package.metadata.blaze.native]\nsources = [\"a.c\"]\nstd = {dialect:?}\n");
        let parsed = read_c(&text)??;
        assert_eq!(parsed.units[0].dialect.map(blaze_c::CDialect::as_str), Some(dialect));
        let rendered = parsed.render_toml(blaze_own::testing::heap().alloc());
        assert_eq!(read_c(rendered.as_str())??, parsed);
    }
    Ok(())
}

#[test]
fn unknown_c_unit_fields_are_reported_with_the_known_fields() -> TestResult {
    let flat = "[package.metadata.blaze.native]\nsources = [\"a.c\"]\nsource = [\"extra.c\"]\n";
    let typo = "[package.metadata.blaze.native]\nsource = [\"a.c\"]\n";
    let named = "[package.metadata.blaze.native.crypto]\nsource = [\"a.c\"]\n";
    for (text, header) in [
        (flat, "[package.metadata.blaze.native]"),
        (typo, "[package.metadata.blaze.native]"),
        (named, "[package.metadata.blaze.native.crypto]"),
    ] {
        let refused = read_c(text)?.err().ok_or("expected C unit refusal")?;
        let error = format_in!(heap().alloc(), "{refused}");
        assert_eq!(&text[refused.span], header);
        assert!(error.starts_with("Cargo.toml:1:1: [package.metadata.blaze.native]"), "{error}");
        assert!(error.contains("unknown field \"source\""), "{error}");
        assert!(error.contains("known: \"sources\", \"include_dirs\", \"defines\", \"link_libs\", \"safety\", \"std\""), "{error}");
    }
    Ok(())
}

#[test]
fn native_c_refuses_invalid_or_missing_fields() -> TestResult {
    for (body, expected) in [
        ("include_dirs = [\"include\"]", "sources: missing"),
        ("sources = []", "sources: not a source list"),
        ("sources = [\"../a.c\"]", "sources[0]: not a package-relative path"),
        ("sources = [\"C:/src/a.c\"]", "sources[0]: not a package-relative path"),
        ("sources = [\"src/c:a.c\"]", "sources[0]: not a package-relative path"),
        (r#"sources = ['src\a.c']"#, "sources[0]: not a package-relative path"),
        (r#"sources = ["a\u0000.c"]"#, "sources[0]: not a package-relative path"),
        ("sources = [\"a.c\"]\ninclude_dirs = [\"../include\"]", "include_dirs[0]: not a package-relative path"),
        ("sources = [\"a.c\"]\ninclude_dirs = [\"D:include\"]", "include_dirs[0]: not a package-relative path"),
        ("sources = [\"a.c\"]\nsafety = \"fast\"", "safety: not a C safety mode"),
        ("sources = [\"a.c\"]\nstd = \"c99\"", "std: unknown variant \"c99\""),
        ("sources = [\"a.c\"]\nlink_libs = [\"\"]", "link_libs[0]: not a library name"),
        ("sources = [\"a.c\"]\nlink_libs = [\"-L/tmp\"]", "link_libs[0]: not a library name"),
        ("sources = [\"a.c\"]\ndefines = [\"=42\"]", "defines[0]: not a C definition"),
        ("sources = [\"a.c\"]\ndefines = [\"X\", \"Y=1\", \"X=42\"]", "defines[2]: not a C definition: name already defined"),
        ("sources = [2026-11-01]", "sources[0]: not a TOML string"),
    ] {
        let text = format_in!(heap().alloc(), "[package.metadata.blaze.native]\n{body}\n");
        let refused = read_c(&text)?.err().ok_or("expected C unit refusal")?;
        let error = format_in!(heap().alloc(), "{refused}");
        assert!(error.contains(expected), "{body}: {error}");
    }
    Ok(())
}
