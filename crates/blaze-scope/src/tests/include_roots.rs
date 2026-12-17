//! Registry dependencies and crates without an environment can include files only within
//! their package. Git dependencies can read the whole checkout. Workspace members can
//! read the whole workspace and climb above its root with relative paths (#1638).
//! Git and workspace reads outside the package are reported at the call. Absolute paths
//! must start under the package's own visible root. The host returns `Included::Outside`
//! for paths that violate these bounds.
//!
//! The rule the paths follow is the pinned library's (core `macros/mod.rs`, `include_str!`):
//! "The file is located relative to the current file (similarly to how modules are found)".

use blaze_expand::seen::SeenRoot;
use blaze_own::Alloc;

use crate::include_place::include_place;
use crate::included::included_file;

/// The tree as the names' texts hold it: the checkout (the workspace root) is `/0`.
const MEMBER: &str = "/0/crates/precompiles";
const CALLING: &str = "/0/crates/precompiles/src/zone_verifier/attestation.rs";
const SIBLING: &str = "../../../nitro-attestation/testdata/aws_attestation_2026_01_03.b64";

fn member() -> Option<SeenRoot<'static>> {
    Some(SeenRoot::member("crates/precompiles").unwrap_or_else(|e| panic!("{e}")))
}

/// The path and whether it left the package; `None` refused.
fn at(package: &str, seen: Option<SeenRoot<'_>>, calling: &str, written: &str) -> Option<(std::string::String, bool)> {
    let place = include_place(package, seen, calling, written, Alloc::global())?;
    // `included_file` is the same answer without the flag (one home, rule 30).
    let same = included_file(package, seen, calling, written, Alloc::global()).map(|path| std::string::String::from(path.as_str()));
    assert_eq!(same.as_deref(), Some(place.path.as_str()));
    Some((std::string::String::from(place.path.as_str()), place.outside_package))
}

/// (a) A member reads a sibling directory outside its package: allowed, named by its path
/// under the workspace root (`/0/crates/nitro-attestation/..`, never a spelling with `..`), and
/// flagged as outside its package; inside its package: read, not flagged. Without the member
/// arm in `include_place` the sibling is `None` (the package bound): tempo's next stop after
/// test-genesis.json.
///
/// Prints nothing; passes as `tests::include_roots::a_member_reads_a_sibling_directory_by_its_workspace_path ... ok`.
#[test]
fn a_member_reads_a_sibling_directory_by_its_workspace_path() {
    assert_eq!(at(MEMBER, member(), CALLING, SIBLING), Some(("/0/crates/nitro-attestation/testdata/aws_attestation_2026_01_03.b64".into(), true)));
    assert_eq!(at(MEMBER, member(), CALLING, "../../tests/assets/x.json"), Some(("/0/crates/precompiles/tests/assets/x.json".into(), false)));
    // `CARGO_MANIFEST_DIR` (D96 (4)): the member's own seen root, absolute, is its package.
    assert_eq!(at(MEMBER, member(), CALLING, "/workspace/crates/precompiles/data/a.bin"), Some(("/0/crates/precompiles/data/a.bin".into(), false)));
    // The workspace's root package (`dir` empty): its package is the workspace root.
    let root = Some(SeenRoot::member("").unwrap_or_else(|e| panic!("{e}")));
    assert_eq!(at("/0", root, "/0/src/lib.rs", "../data/a.json"), Some(("/0/data/a.json".into(), false)));
    // Issue #1638: relative paths climbing above the workspace root resolve canonically under
    // `/0/..` (no machine path) and are flagged as outside the package.
    assert_eq!(at("/0", root, "/0/src/lib.rs", "../../README.md"), Some(("/0/../README.md".into(), true)));
    assert_eq!(at("/0", root, "/0/src/main.rs", "../../../far/code.rs"), Some(("/0/../../far/code.rs".into(), true)));
    // Nested include inside an external included file resolves relative to that file.
    assert_eq!(at("/0", root, "/0/../../far/code.rs", "helper.rs"), Some(("/0/../../far/helper.rs".into(), true)));
    assert_eq!(at("/0", root, "/0/../../far/code.rs", "../other/helper.rs"), Some(("/0/../../other/helper.rs".into(), true)));
    assert_eq!(at(MEMBER, member(), "/0/../../far/code.rs", "helper.rs"), Some(("/0/../../far/helper.rs".into(), true)));
}

/// (b) A registry dependency's include stays inside its package: the same climb out of its package
/// is `None` (refused by the expansion as `Outside`, D60), inside it is read, never flagged.
///
/// Prints nothing; passes as `tests::include_roots::a_dependency_reads_only_inside_its_package ... ok`.
#[test]
fn a_dependency_reads_only_inside_its_package() {
    let dep = "/3/precompiles-1.0.0";
    let calling = "/3/precompiles-1.0.0/src/zone_verifier/attestation.rs";
    assert_eq!(at(dep, Some(SeenRoot::Package), calling, SIBLING), None);
    assert_eq!(at(dep, Some(SeenRoot::Package), calling, "../../data/a.bin"), Some(("/3/precompiles-1.0.0/data/a.bin".into(), false)));
    // A crate with no environment (no package known) is held to its package too.
    assert_eq!(at(dep, None, calling, SIBLING), None);
}

#[test]
fn a_git_sibling_can_reenter_the_package_but_cannot_leave_the_checkout() {
    let git = Some(SeenRoot::git("crates/precompiles").unwrap());
    let sibling = "/0/crates/other/items.rs";
    assert_eq!(at(MEMBER, git, sibling, "nested/file.rs"), Some(("/0/crates/other/nested/file.rs".into(), true)));
    assert_eq!(at(MEMBER, git, sibling, "../precompiles/src/a.rs"), Some(("/0/crates/precompiles/src/a.rs".into(), false)));
    assert_eq!(at(MEMBER, git, sibling, "/repo/crates/precompiles/src/b.rs"), Some(("/0/crates/precompiles/src/b.rs".into(), false)));
    assert_eq!(at(MEMBER, git, sibling, "../../../outside.rs"), None);
    assert_eq!(at(MEMBER, git, "/01/crates/other/items.rs", "nested.rs"), None);
    assert_eq!(at(MEMBER, Some(SeenRoot::Package), "/0/crates/precompiles-extra/items.rs", "nested.rs"), None);
}

/// (c) A member's relative path climbing above the workspace root resolves canonically under
/// `/0/..` (issue #1638), while absolute machine paths (`/etc/..`, another member's
/// `/workspace/..` path) and bare `..` chains with no filename stay `None` (refused by name).
///
/// Prints nothing; passes as `tests::include_roots::a_member_path_leaving_the_workspace_or_absolute_is_refused ... ok`.
#[test]
fn a_member_path_leaving_the_workspace_or_absolute_is_refused() {
    assert_eq!(at(MEMBER, member(), CALLING, "../../../../../outside.txt"), Some(("/0/../outside.txt".into(), true)), "relative climb above workspace root");
    assert_eq!(at(MEMBER, member(), CALLING, "../../../.."), None, "bare parent chain names no file");
    assert_eq!(at(MEMBER, member(), CALLING, "/etc/passwd"), None, "absolute: the machine's");
    assert_eq!(at(MEMBER, member(), CALLING, "/workspace/crates/nitro-attestation/testdata/a.b64"), None, "absolute: another member's");
}
