//! Decision D111 (2026-11-16, amending D60; the owner: "sure allow it but give a warning for
//! include str"): a workspace member's include may read under the workspace root; one that
//! leaves its own package is allowed and reported as a warning finding at the call
//! (names/include_outside.rs), never an error; one that leaves the workspace is refused by its
//! path and the rule. The dependency's bound (its own package) is blaze-scope's
//! `tests::include_roots::a_dependency_reads_only_inside_its_package` (a registry package
//! cannot be made in this simulation). A child of main.rs's tests: its helpers are theirs.
//!
//! The crates are `#![no_core]` and declare `include_str!` as core does, so the names step
//! expands the calls (statement calls in a body, where tempo's are).

use super::{
    BUDGET, Checked, Checkout, Content, Durable, Io, Limits, Path, SimWorld, TASK_FRAME, View, check, check_in,
    engine_check_tests, fix, stdout, write, write_in,
};

/// A member at `crates/a` whose body reads `text` (statement calls), beside `other-dir/file.txt`
/// at the workspace root and `crates/a/assets/own.json` in its package.
fn workspace(seed: u64, body: &str) -> Io {
    let io = Io::simulated(SimWorld::new(seed, Limits::USUAL));
    write(&io, "Cargo.toml", "[workspace]\nmembers = [\"crates/a\"]\nresolver = \"2\"\n");
    write(&io, "crates/a/Cargo.toml", "[package]\nname = \"a\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    write(&io, "crates/a/src/lib.rs", &format!("#![no_core]\n#[rustc_builtin_macro]\nmacro_rules! include_str {{ () => {{}} }}\npub fn f() {{\n{body}}}\n"));
    write(&io, "crates/a/assets/own.json", "{\"own\": true}\n");
    write(&io, "other-dir/file.txt", "outside the package, inside the workspace\n");
    io
}

const WARNED: &str = "outside its package";

/// tempo's shape (`crates/precompiles/src/zone_verifier/attestation.rs` reading
/// `../../../nitro-attestation/..`): `crates/a/src/lib.rs` reads `../../../other-dir/file.txt`.
/// Allowed: the check answers, nothing fails, no error; exactly one finding, a warning, says
/// "`include_str!` reads `other-dir/file.txt`, outside its package `crates/a`". A repeat
/// check runs nothing and shows it again from the record. Without D111's member arm the read
/// is `Outside` (refused); without `left_package` there is no warning.
///
/// Prints `warned: <the finding's line>`.
#[test]
fn a_member_reading_outside_its_package_inside_the_workspace_is_allowed_and_warned() {
    let io = workspace(51, "    include_str!(\"../../../other-dir/file.txt\");\n");
    let first = check(&io);
    let out = stdout(&io);
    assert_eq!(first.failures, 0, "{}", first.profile);
    assert_eq!(first.errors, 0, "a warning is no error:\n{out}");
    assert_eq!(out.matches(WARNED).count(), 1, "exactly one finding:\n{out}");
    let line = out.lines().find(|line| line.contains(WARNED)).unwrap_or("");
    assert!(line.contains("include_str!") && line.contains("other-dir/file.txt") && line.contains("crates/a"), "{line}");
    let seen = out.len();
    let repeat = check(&io);
    let again = &stdout(&io)[seen..];
    assert!(repeat.stood(), "the repeat stands on its certificate:\n{}", repeat.profile);
    assert_eq!(again.matches(WARNED).count(), 1, "the repeat shows it from the record:\n{again}");
    println!("warned: {line}");
}

/// An include inside its own package: read, no finding.
///
/// Prints nothing; passes as `.. an_include_inside_its_own_package_is_not_warned ... ok`.
#[test]
fn an_include_inside_its_own_package_is_not_warned() {
    let io = workspace(52, "    include_str!(\"../assets/own.json\");\n");
    let checked = check(&io);
    let out = stdout(&io);
    assert_eq!(checked.failures, 0, "{}", checked.profile);
    assert_eq!((checked.errors, out.matches(WARNED).count()), (0, 0), "{out}");
}

/// An include that points to a missing file outside the workspace root (`../../../../x.txt`
/// from `crates/a/src`) fails cleanly naming `x.txt`, with no spurious outside-package warning
/// and never an `UnseenFile` ("this read was not served") failure.
///
/// Prints `refused: <the line naming the path>`.
#[test]
fn an_include_leaving_the_workspace_is_refused_by_name() {
    let io = workspace(53, "    include_str!(\"../../../../x.txt\");\n");
    let checked = check(&io);
    let out = stdout(&io);
    assert!(checked.errors > 0, "a missing external path is an error:\n{out}\n{}", checked.profile);
    assert!(!out.contains("this read was not served"), "must not fail with UnseenFile:\n{out}");
    assert_eq!(out.matches(WARNED).count(), 0, "{out}");
    let line = out.lines().find(|line| line.contains("x.txt")).unwrap_or_else(|| panic!("no line names the path:\n{out}"));
    println!("refused: {line}");
}

/// Writes `bytes` at `path` relative to the simulation's top-level root (outside `ws/`).
fn write_outside(io: &Io, path: &str, bytes: &[u8]) {
    let cx = io.cx(BUDGET, TASK_FRAME).expect("a root context");
    io.need_fs()
        .expect("files")
        .root()
        .publish(&cx, &Path::new(path).expect("a path"), Content::bytes(bytes), Durable::No)
        .expect("write outside");
}

fn check_at(io: &Io, checkout: Checkout) -> Checked {
    let opts = || {
        let mut opts = engine_check_tests::opts(io, 1, false);
        opts.place.checkout = checkout.dir;
        opts
    };
    check_in::<fix::Atomic>(io, checkout, &opts, View::Person, None)
}

/// Issue #1638: `include!("../../../far/code.rs")` resolving via `..` to a readable file outside
/// the workspace root compiles cleanly in `Names`/`Heads`/`Bodies`/`Lints`, stands on its
/// certificate on repeat, and invalidates cleanly when the external file is edited (catching a
/// newly introduced type error and recovering when fixed).
#[test]
fn include_outside_workspace_root_compiles_and_invalidates_on_edit() {
    let io = Io::simulated(SimWorld::new(16381, Limits::USUAL));
    const EXT_WS: Checkout = Checkout { dir: "a/ws", shown: "/a/ws" };
    write_in(&io, EXT_WS, "Cargo.toml", "[package]\nname = \"i1638\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    write_in(
        &io,
        EXT_WS,
        "src/lib.rs",
        "#![no_core]\n#[rustc_builtin_macro]\nmacro_rules! include { () => {} }\ninclude!(\"../../../far/code.rs\");\npub fn caller() -> u32 { from_far() }\n",
    );
    write_outside(&io, "far/code.rs", b"pub fn from_far() -> u32 { 42 }\n");

    let first = check_at(&io, EXT_WS);
    let out = stdout(&io);
    assert_eq!(first.failures, 0, "external include! must not fail tasks:\n{out}\n{}", first.profile);
    assert_eq!(first.errors, 0, "external include! must check cleanly:\n{out}");
    assert!(!out.contains("this read was not served"), "{out}");

    // Repeat with unchanged external file stands on its certificate.
    let repeat = check_at(&io, EXT_WS);
    assert!(repeat.stood(), "unchanged external include! must hit certificate:\n{}", repeat.profile);

    // Edit external file to return the wrong type -> cache invalidates and catches the type error.
    let seen = stdout(&io).len();
    write_outside(&io, "far/code.rs", b"pub fn from_far() -> bool { true }\n");
    let broken = check_at(&io, EXT_WS);
    let broken_out = &stdout(&io)[seen..];
    assert!(!broken.stood(), "editing external file must invalidate certificate");
    assert_eq!(broken.failures, 0, "type error must be a clean diagnostic, not a task failure:\n{broken_out}\n{}", broken.profile);
    assert!(broken.errors > 0, "type mismatch after editing external file must error:\n{broken_out}");

    // Fix external file -> recovers cleanly.
    let seen = stdout(&io).len();
    write_outside(&io, "far/code.rs", b"pub fn from_far() -> u32 { 99 }\n");
    let fixed = check_at(&io, EXT_WS);
    let fixed_out = &stdout(&io)[seen..];
    assert_eq!((fixed.failures, fixed.errors), (0, 0), "fixed external file must pass:\n{fixed_out}\n{}", fixed.profile);
}

/// Issue #1638 (rule 54: entire `include*!` class): `include_str!`, `include_bytes!` (with
/// non-UTF-8 bytes), body-level `include!`, and computed `include_str!(concat!(..))` resolving
/// via `..` outside the workspace root all compile cleanly, stand on repeat, and invalidate when
/// their external files change.
#[test]
fn include_str_bytes_and_body_include_outside_workspace_invalidate_on_edit() {
    let io = Io::simulated(SimWorld::new(16382, Limits::USUAL));
    const EXT_WS: Checkout = Checkout { dir: "a/ws", shown: "/a/ws" };
    write_in(&io, EXT_WS, "Cargo.toml", "[package]\nname = \"i1638_all\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    write_in(
        &io,
        EXT_WS,
        "src/lib.rs",
        concat!(
            "#![no_core]\n",
            "#[rustc_builtin_macro]\nmacro_rules! include { () => {} }\n",
            "#[rustc_builtin_macro]\nmacro_rules! include_str { () => {} }\n",
            "#[rustc_builtin_macro]\nmacro_rules! include_bytes { () => {} }\n",
            "#[rustc_builtin_macro]\nmacro_rules! concat { () => {} }\n",
            "pub const S: &str = include_str!(\"../../../far/text.txt\");\n",
            "pub const B: &[u8; 4] = include_bytes!(\"../../../far/raw.bin\");\n",
            "pub fn f() -> (&'static str, &'static [u8; 4], u32, &'static str) {\n",
            "    let s: &'static str = include_str!(\"../../../far/text.txt\");\n",
            "    let b: &'static [u8; 4] = include_bytes!(\"../../../far/raw.bin\");\n",
            "    let v: u32 = include!(\"../../../far/expr.in\");\n",
            "    let c: &'static str = include_str!(concat!(\"../../../far/\", \"dyn.txt\"));\n",
            "    (s, b, v, c)\n",
            "}\n",
        ),
    );
    write_outside(&io, "far/text.txt", b"hello external\n");
    write_outside(&io, "far/raw.bin", &[0xff, 0x00, 0xfe, 0x01]);
    write_outside(&io, "far/expr.in", b"123u32\n");
    write_outside(&io, "far/dyn.txt", b"dynamic external\n");

    let first = check_at(&io, EXT_WS);
    let out = stdout(&io);
    assert_eq!((first.failures, first.errors), (0, 0), "all external include*! forms must pass:\n{out}\n{}", first.profile);

    // Unchanged repeat hits certificate.
    let repeat = check_at(&io, EXT_WS);
    assert!(repeat.stood(), "unchanged external data includes must stand:\n{}", repeat.profile);

    // Changing raw.bin length from 4 to 5 breaks `&[u8; 4]` -> proves invalidation for include_bytes!.
    let seen = stdout(&io).len();
    write_outside(&io, "far/raw.bin", &[0xff, 0x00, 0xfe, 0x01, 0x02]);
    let bad_len = check_at(&io, EXT_WS);
    let bad_out = &stdout(&io)[seen..];
    assert!(!bad_len.stood(), "editing external include_bytes! file must invalidate certificate");
    assert!(bad_len.errors > 0, "length mismatch in external include_bytes! must error:\n{bad_out}");
    write_outside(&io, "far/raw.bin", &[0xff, 0x00, 0xfe, 0x01]);

    // Writing invalid UTF-8 to text.txt breaks include_str! -> proves invalidation for include_str!.
    let seen = stdout(&io).len();
    write_outside(&io, "far/text.txt", &[0xff, 0xfe]);
    let bad_utf8 = check_at(&io, EXT_WS);
    let bad_utf8_out = &stdout(&io)[seen..];
    assert!(!bad_utf8.stood(), "editing external include_str! file must invalidate certificate");
    assert!(bad_utf8.errors > 0, "non-UTF-8 external include_str! must error:\n{bad_utf8_out}");
    write_outside(&io, "far/text.txt", b"hello external\n");

    // Writing invalid UTF-8 to computed dyn.txt breaks computed include_str!(concat!(..)) -> proves Given cell invalidation!
    let seen = stdout(&io).len();
    write_outside(&io, "far/dyn.txt", &[0xff, 0xfe]);
    let bad_dyn = check_at(&io, EXT_WS);
    let bad_dyn_out = &stdout(&io)[seen..];
    assert!(!bad_dyn.stood(), "editing external computed include_str! file must invalidate certificate");
    assert!(bad_dyn.errors > 0, "non-UTF-8 external computed include_str! must error:\n{bad_dyn_out}");
    write_outside(&io, "far/dyn.txt", b"dynamic external\n");

    // Editing body-level include! expression to wrong type breaks `v: u32`.
    let seen = stdout(&io).len();
    write_outside(&io, "far/expr.in", b"true\n");
    let bad_expr = check_at(&io, EXT_WS);
    let bad_expr_out = &stdout(&io)[seen..];
    assert!(!bad_expr.stood(), "editing external body include! file must invalidate certificate");
    assert!(bad_expr.errors > 0, "wrong type in external body include! must error:\n{bad_expr_out}");
    write_outside(&io, "far/expr.in", b"123u32\n");

    // Restoring all files checks cleanly again.
    let restored = check_at(&io, EXT_WS);
    assert_eq!((restored.failures, restored.errors), (0, 0), "restored files must pass:\n{}", restored.profile);
}

/// Issue #1638: missing external `include!` fails cleanly with a diagnostic naming the missing
/// file (never `"this read was not served"`), and creating the file afterwards makes the next
/// check pass cleanly.
#[test]
fn missing_external_include_errors_cleanly_and_recovers_when_created() {
    let io = Io::simulated(SimWorld::new(16383, Limits::USUAL));
    const EXT_WS: Checkout = Checkout { dir: "a/ws", shown: "/a/ws" };
    write_in(&io, EXT_WS, "Cargo.toml", "[package]\nname = \"i1638_missing\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    write_in(
        &io,
        EXT_WS,
        "src/lib.rs",
        "#![no_core]\n#[rustc_builtin_macro]\nmacro_rules! include { () => {} }\ninclude!(\"../../../far/later.rs\");\npub fn caller() -> u32 { later() }\n",
    );

    let missing = check_at(&io, EXT_WS);
    let out = stdout(&io);
    assert_eq!(missing.failures, 0, "missing external include! must not abort phase Names:\n{out}\n{}", missing.profile);
    assert!(missing.errors > 0, "missing external include! must report an error:\n{out}");
    assert!(!out.contains("this read was not served"), "must not fail with UnseenFile:\n{out}");
    assert!(out.contains("later.rs"), "diagnostic must name the missing file:\n{out}");

    // Creating the external file invalidates the absent probe and passes cleanly.
    let seen = stdout(&io).len();
    write_outside(&io, "far/later.rs", b"pub fn later() -> u32 { 7 }\n");
    let created = check_at(&io, EXT_WS);
    let created_out = &stdout(&io)[seen..];
    assert_eq!((created.failures, created.errors), (0, 0), "creating external include! file must pass:\n{created_out}\n{}", created.profile);
}

/// Rule 25 (zero machine-path leakage): two checkouts at DIFFERENT paths sharing one home
/// (`p1/a/ws` and `p2/b/ws`), each with identical relative `include!("../../../far/code.rs")`
/// content, share the exact same store records (zero re-entries on the second checkout's cold check).
#[test]
fn external_include_keys_have_no_machine_path_and_share_across_checkouts() {
    let io = Io::simulated(SimWorld::new(16384, Limits::USUAL));
    const WS1: Checkout = Checkout { dir: "p1/a/ws", shown: "/p1/a/ws" };
    const WS2: Checkout = Checkout { dir: "p2/b/ws", shown: "/p2/b/ws" };
    let manifest = "[package]\nname = \"i1638_share\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    let lib = "#![no_core]\n#[rustc_builtin_macro]\nmacro_rules! include { () => {} }\ninclude!(\"../../../far/code.rs\");\npub fn caller() -> u32 { shared() }\n";
    let ext = b"pub fn shared() -> u32 { 55 }\n";

    write_in(&io, WS1, "Cargo.toml", manifest);
    write_in(&io, WS1, "src/lib.rs", lib);
    write_outside(&io, "p1/far/code.rs", ext);

    write_in(&io, WS2, "Cargo.toml", manifest);
    write_in(&io, WS2, "src/lib.rs", lib);
    write_outside(&io, "p2/far/code.rs", ext);

    let first = check_at(&io, WS1);
    assert_eq!((first.failures, first.errors), (0, 0), "first checkout must pass:\n{}", first.profile);
    assert!(first.engine().entered > 0, "first checkout must enter tasks:\n{}", first.profile);

    let second = check_at(&io, WS2);
    assert_eq!((second.failures, second.errors), (0, 0), "second checkout must pass:\n{}", second.profile);
    assert_eq!(second.engine().entered, 0, "second checkout must reuse store records (zero machine-path leakage):\n{}\n--- first:\n{}", second.profile, first.profile);
    assert_eq!(&second.ids, &first.ids, "second checkout's record IDs must match first's");
}

/// Wave 15A E2E: a multi-package silo repo (no top-level `[workspace]`) with sibling `path = "../..."`
/// dependencies, transitive sibling `path = "../..."` dependencies, AND repo-internal
/// `#[path = "../../coordinator/src/credentials.rs"]` compiles cleanly end-to-end under the widened
/// repo anchor, hits its certificate on repeat, invalidates cleanly when a transitive sibling
/// dependency or `#[path]` file is edited, shares store records across two different repo checkouts
/// (Rule 25), and refuses escaping `#[path = "../../../../../../etc/passwd"]`.
#[test]
fn sibling_path_deps_and_repo_internal_path_attr_check_end_to_end_and_refuse_escape() {
    let io = Io::simulated(SimWorld::new(15010, Limits::USUAL));
    const REPO_A: Checkout = Checkout { dir: "repo_a", shown: "/repo_a" };
    const REPO_B: Checkout = Checkout { dir: "repo_b", shown: "/repo_b" };
    let coord_v2_toml = "\
[package]
name = \"coordinator-v2\"
version = \"0.1.0\"
edition = \"2024\"
[workspace]
[dependencies]
lifecycle = { path = \"../lifecycle\" }
";
    let lifecycle_toml = "\
[package]
name = \"lifecycle\"
version = \"0.1.0\"
edition = \"2024\"
[dependencies]
leaf = { path = \"../reencode/v5\" }
";
    let v5_toml = "\
[package]
name = \"leaf\"
version = \"0.1.0\"
edition = \"2024\"
[workspace]
";
    let coord_v2_main = "\
#![no_core]
#[path = \"../../coordinator/src/credentials.rs\"]
mod credentials;
pub fn sum() -> u32 {
    let a: u32 = credentials::CRED;
    let _b: u32 = lifecycle::val();
    a
}
";
    let creds_v1 = "pub const CRED: u32 = 10;\n";
    let lifecycle_lib = "#![no_core]\npub fn val() -> u32 { leaf::BASE }\n";
    let v5_lib = "#![no_core]\npub const BASE: u32 = 32;\n";

    let populate = |io: &Io, repo: Checkout| {
        // Multi-package silo repo (NO top-level `Cargo.toml`, disjoint from SimWorld home `/h`).
        write_in(io, repo, "coordinator/src/credentials.rs", creds_v1);
        write_in(io, repo, "coordinator-v2/Cargo.toml", coord_v2_toml);
        write_in(io, repo, "coordinator-v2/src/lib.rs", coord_v2_main);
        write_in(io, repo, "lifecycle/Cargo.toml", lifecycle_toml);
        write_in(io, repo, "lifecycle/src/lib.rs", lifecycle_lib);
        write_in(io, repo, "reencode/v5/Cargo.toml", v5_toml);
        write_in(io, repo, "reencode/v5/src/lib.rs", v5_lib);
    };
    populate(&io, REPO_A);
    populate(&io, REPO_B);

    let check_widened = |io: &Io, repo: Checkout, manifest: &str| -> Checked {
        let _manifest_guard = crate::units::ActiveManifestGuard::enter(
            Some(manifest),
            blaze_own::testing::heap().shared(),
        );
        check_at(io, repo)
    };

    let first = check_widened(&io, REPO_A, "coordinator-v2/Cargo.toml");
    let out = stdout(&io);
    assert!((first.failures, first.errors) == (0, 0), "sibling path deps + #[path] must check cleanly:\n{out}\n{}", first.profile);

    // Repeat with unchanged files hits certificate.
    let repeat = check_widened(&io, REPO_A, "coordinator-v2/Cargo.toml");
    assert!(repeat.stood(), "unchanged sibling path deps + #[path] must hit certificate:\n{}", repeat.profile);

    // Rule 25: identical repo at a different checkout path (`repo_b`) shares store records (0 tasks entered).
    let second_checkout = check_widened(&io, REPO_B, "coordinator-v2/Cargo.toml");
    assert!((second_checkout.failures, second_checkout.errors) == (0, 0), "second checkout must pass:\n{}", second_checkout.profile);
    assert!(
        second_checkout.engine().entered == 0,
        "second checkout must reuse store records (zero machine-path leakage):\n{}\n--- first:\n{}",
        second_checkout.profile,
        first.profile
    );

    // Editing transitive sibling dep `reencode/v5/src/lib.rs` to wrong type invalidates and catches error.
    let seen = stdout(&io).len();
    write_in(&io, REPO_A, "reencode/v5/src/lib.rs", "#![no_core]\npub const BASE: bool = true;\n");
    let broken_dep = check_widened(&io, REPO_A, "coordinator-v2/Cargo.toml");
    let broken_dep_out = &stdout(&io)[seen..];
    assert!(!broken_dep.stood(), "editing transitive sibling dep must invalidate certificate");
    assert!(broken_dep.failures == 0, "type error must not fail tasks:\n{broken_dep_out}");
    assert!(broken_dep.errors > 0, "type mismatch in transitive sibling dep must error:\n{broken_dep_out}");
    write_in(&io, REPO_A, "reencode/v5/src/lib.rs", v5_lib);

    // Editing `#[path = "../../coordinator/src/credentials.rs"]` target invalidates and catches error.
    let seen = stdout(&io).len();
    write_in(&io, REPO_A, "coordinator/src/credentials.rs", "pub const CRED: bool = false;\n");
    let broken_attr = check_widened(&io, REPO_A, "coordinator-v2/Cargo.toml");
    let broken_attr_out = &stdout(&io)[seen..];
    assert!(!broken_attr.stood(), "editing #[path] sibling file must invalidate certificate");
    assert!(broken_attr.failures == 0, "type error must not fail tasks:\n{broken_attr_out}");
    assert!(broken_attr.errors > 0, "type mismatch in #[path] sibling file must error:\n{broken_attr_out}");
    write_in(&io, REPO_A, "coordinator/src/credentials.rs", creds_v1);

    let recovered = check_widened(&io, REPO_A, "coordinator-v2/Cargo.toml");
    assert!((recovered.failures, recovered.errors) == (0, 0), "recovered sibling repo must pass cleanly:\n{}", recovered.profile);

    // Negative security control: escaping `#[path = "../../../../../../etc/passwd"]` is refused cleanly.
    const EVIL: Checkout = Checkout { dir: "sec/evil", shown: "/sec/evil" };
    write_in(&io, EVIL, "Cargo.toml", "[package]\nname = \"evil\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    write_in(&io, EVIL, "src/lib.rs", "#![no_core]\n#[path = \"../../../../../../etc/passwd\"]\nmod passwd;\n");
    let seen = stdout(&io).len();
    let sec = check_at(&io, EVIL);
    let sec_out = &stdout(&io)[seen..];
    assert!(sec.failures > 0 || sec.errors > 0, "escaping #[path] must be refused:\n{sec_out}\n{}", sec.profile);
    assert!(
        sec_out.contains("climbs out of the checkout") || sec.profile.contains("climbs out of the checkout"),
        "refusal must name climbing out of checkout:\n{sec_out}\n{}",
        sec.profile
    );
}
