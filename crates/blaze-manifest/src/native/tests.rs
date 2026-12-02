//! The native-input reader: what it takes, and that each refusal names the key, the path and
//! why. Each test flips by the one line of the manifest or pin it writes.

use blaze_toml::{Document, Limits};

use super::{GuestPath, NativeInputs, NativePin, TreePin};

fn read(text: &str) -> Result<usize, std::string::String> {
    let alloc = blaze_own::testing::heap().alloc();
    Document::with_parsed(text, Limits::CARGO, alloc, |doc| {
        NativeInputs::read(doc, alloc).map(|inputs| inputs.inputs.len()).map_err(|refused| refused.to_string())
    })
    .expect("TOML")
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
fn two_inputs_are_read_sorted_with_their_grants() {
    let alloc = blaze_own::testing::heap().alloc();
    let inputs = Document::with_parsed(TWO, Limits::CARGO, alloc, |doc| NativeInputs::read(doc, alloc))
        .expect("TOML")
        .expect("read");
    let names: std::vec::Vec<&str> = inputs.inputs.iter().map(|input| input.name.as_str()).collect();
    assert_eq!(names, ["cef", "llvm"]);
    let llvm = inputs.get("llvm").expect("llvm");
    assert!(llvm.granted("llvm-sys", |_| false));
    assert!(!llvm.granted("blaze-stencil", |_| false), "the feature is off");
    assert!(llvm.granted("blaze-stencil", |feature| feature == "llvm-stencils"));
    assert!(!llvm.granted("cef-dll-sys", |_| true));
    assert_eq!(std::format!("{}", inputs.get("cef").expect("cef").mount()), "/native/cef");
    assert_eq!(std::format!("{}", GuestPath { name: "x" }), "/native/x");
}

#[test]
fn no_table_is_no_inputs() {
    assert_eq!(read("[workspace]\nmembers = []\n[workspace.metadata.blaze]\nlock = \"required\"\n"), Ok(0));
}

#[test]
fn an_unknown_key_is_refused_by_name_with_the_known_ones() {
    let error = read("[workspace.metadata.blaze.native.cef]\npin = \"pins/cef.json\"\nenvs = \"CEF_PATH\"\nenv = \"CEF_PATH\"\npackages = [\"cef-dll-sys\"]\n").unwrap_err();
    assert!(error.contains("unknown field \"envs\""), "{error}");
    assert!(error.contains("\"env\""), "the known keys are listed: {error}");
    assert!(error.starts_with("Cargo.toml:1:"), "the table's line: {error}");
}

#[test]
fn the_old_sandbox_opt_out_is_not_a_native_key() {
    let error = read("[workspace.metadata.blaze.native.x]\npin = \"p.json\"\nenv = \"X_DIR\"\npackages = [\"x\"]\nunsandboxed = true\n").unwrap_err();
    assert!(error.contains("unknown field \"unsandboxed\""), "{error}");
}

#[test]
fn a_missing_key_is_refused_by_its_path() {
    let error = read("[workspace.metadata.blaze.native.cef]\npin = \"pins/cef.json\"\npackages = [\"cef-dll-sys\"]\n").unwrap_err();
    assert!(error.contains("cef.env: missing"), "{error}");
}

#[test]
fn a_variable_blaze_sets_is_refused() {
    for var in ["OUT_DIR", "CARGO_MANIFEST_DIR", "DEP_Z_INCLUDE", "PATH", "lower"] {
        let text = std::format!("[workspace.metadata.blaze.native.x]\npin = \"p.json\"\nenv = \"{var}\"\npackages = [\"x\"]\n");
        let error = read(&text).unwrap_err();
        assert!(error.contains("x.env: not a variable name"), "{var}: {error}");
    }
}

#[test]
fn one_variable_set_by_two_inputs_is_refused() {
    let text = "[workspace.metadata.blaze.native.a]\npin = \"a.json\"\nenv = \"SAME\"\npackages = [\"a\"]\n\
                [workspace.metadata.blaze.native.b]\npin = \"b.json\"\nenv = \"SAME\"\npackages = [\"b\"]\n";
    let error = read(text).unwrap_err();
    assert!(error.contains("already set by the native input `a`"), "{error}");
}

#[test]
fn a_pin_path_that_leaves_the_workspace_is_refused() {
    for pin in ["../pins/cef.json", "/etc/cef.json", "pins//cef.json", "pins/./cef.json"] {
        let text = std::format!("[workspace.metadata.blaze.native.x]\npin = \"{pin}\"\nenv = \"X_DIR\"\npackages = [\"x\"]\n");
        let error = read(&text).unwrap_err();
        assert!(error.contains("x.pin: not a workspace-relative path"), "{pin}: {error}");
    }
}

#[test]
fn a_bad_name_or_grant_is_refused() {
    assert!(read("[workspace.metadata.blaze.native.CEF]\npin = \"p.json\"\nenv = \"X\"\npackages = [\"x\"]\n").unwrap_err().contains("native input name"));
    assert!(read("[workspace.metadata.blaze.native.x]\npin = \"p.json\"\nenv = \"X\"\npackages = []\n").unwrap_err().contains("granted to no package"));
    assert!(read("[workspace.metadata.blaze.native.x]\npin = \"p.json\"\nenv = \"X\"\npackages = [\"x/\"]\n").unwrap_err().contains("feature name"));
    assert!(read("[workspace.metadata.blaze.native.x]\npin = \"p.json\"\nenv = \"X\"\npackages = [\"9x\"]\n").unwrap_err().contains("package name"));
}

fn pin(text: &str) -> Result<(), std::string::String> {
    NativePin::read(text.as_bytes(), blaze_own::testing::heap().alloc()).map(|_| ()).map_err(|error| error.to_string())
}

#[test]
fn the_checked_in_cef_pin_reads_with_its_tree_pending() {
    let alloc = blaze_own::testing::heap().alloc();
    let read = NativePin::read(include_bytes!("../../../../pins/cef.json"), alloc).expect("pins/cef.json");
    let archive = read.archive("aarch64-apple-darwin").expect("the Mac's archive");
    assert_eq!(archive.size, 135_024_501);
    assert_eq!(archive.sha256[..4], [0xa2, 0x7f, 0x1d, 0x85]);
    assert_eq!(archive.tree, TreePin::Pending);
    assert!(read.archive("x86_64-unknown-linux-gnu").is_none());
}

const ARCHIVE: &str = r#""name": "a.tar.gz", "size": 10, "sha256": "0000000000000000000000000000000000000000000000000000000000000000", "tree": "PENDING""#;

#[test]
fn a_pin_refuses_unknown_keys_bad_digests_and_insecure_releases() {
    let good = std::format!(r#"{{"version": "1", "release": "https://h/", "targets": {{"t": {{{ARCHIVE}}}}}}}"#);
    assert_eq!(pin(&good), Ok(()));
    let unknown = good.replace("\"size\"", "\"bytes\": 1, \"size\"");
    assert!(pin(&unknown).unwrap_err().contains("unknown field \"bytes\""));
    let short = good.replace("\"0000000000000000000000000000000000000000000000000000000000000000\"", "\"00\"");
    assert!(pin(&short).unwrap_err().contains("not a SHA-256"));
    let plain = good.replace("https://h/", "http://h/");
    assert!(pin(&plain).unwrap_err().contains("not a release URL"));
    let empty = good.replace("\"size\": 10", "\"size\": 0");
    assert!(pin(&empty).unwrap_err().contains("not a archive size"));
    let escaping = good.replace("a.tar.gz", "../a.tar.gz");
    assert!(pin(&escaping).unwrap_err().contains("archive name"));
    let tree = good.replace("\"PENDING\"", "\"pending\"");
    assert!(pin(&tree).unwrap_err().contains("tree digest"));
}
