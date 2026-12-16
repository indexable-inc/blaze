//! Where an include reads, and whether it left its own package (decision D111, amending D60,
//! 2026-11-16; the owner: "sure allow it but give a warning for include str").
//!
//! The rules. The pinned library, core `macros/mod.rs`, `include!`, `include_str!`,
//! `include_bytes!`: "The file is located relative to the current file (similarly to how
//! modules are found)". Rust bounds the path nowhere; blaze bounds it by the tree a crate is
//! built from, so a key is a function of that tree and nothing of the machine (rules 21, 25):
//! - a WORKSPACE MEMBER (it sees `/workspace/<dir>`, D96) may read any file under the workspace
//!   root and climb above it with relative paths (#1638). Tempo's
//!   `crates/precompiles/src/zone_verifier/attestation.rs` reads
//!   `../../../nitro-attestation/testdata/..`. The file is named relative to that root.
//!   A read outside its own package is ALLOWED and REPORTED ([`IncludePlace::outside_package`],
//!   [`LeftPackage`]: a finding at the call, a warning, never an error). A member's proc
//!   macro's read is the same (resolve.rs `Host::run_proc_macro`, from its read list:
//!   [`SeenRoot::left_package`], the path made by [`served_tree`]);
//! - a GIT DEPENDENCY (it sees `/repo/<dir>`, D230) may read any file of its fetched
//!   repository, as Cargo's checkout gives it (`SourceOrigin::GitCheckout`). One outside its
//!   own package is reported as a member's is;
//! - a registry DEPENDENCY (it sees `/package`) reads only inside its own package, as does a
//!   crate whose environment is not known;
//! - a path leaving that bound, or absolute and not under the root the crate sees for its own
//!   package (`concat!(env!("CARGO_MANIFEST_DIR"), "/x")`, D96 (4)), is `None`: the host
//!   answers `Included::Outside` and the expansion refuses it by its path and the rule
//!   (`IncludeFailure::Outside`, "the path leaves the unit's source root: decision D60").

use blaze_expand::seen::SeenRoot;
use blaze_expand::{ReadRoot, SourceOrigin, include_target};
use blaze_own::cap::Vec;
use blaze_own::Alloc;
use blaze_surface::CallShape;

use crate::guarded::{GuardedString, guard};

/// The file an include reads: its path in the reader's path space (the package's or the
/// workspace's tree, as the texts hold it: `/0/crates/x/data.json`), and whether it lies
/// outside the calling crate's own package.
#[derive(Debug)]
pub struct IncludePlace<'a> {
    pub path: GuardedString<'a>,
    pub outside_package: bool,
}

/// A read outside the crate's package by an include or a proc macro,
/// told to the sources (`SourceTexts::left_package`) so the names record
/// files it as a finding at the call (blaze-cli names/include_outside.rs).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LeftPackage<'p> {
    /// The calling file's path (absolute in the reader's path space, `/0/crates/x/src/a.rs`).
    pub from: &'p str,
    /// The byte in the calling file where the (topmost) call's path starts.
    pub at: u32,
    /// The called macro's path AS WRITTEN at the call, never resolved: `include_str` for a
    /// builtin, `macros::sol` or `Abi` for a proc macro. So the finding is printed with no
    /// resolution, and two spellings of one macro (`sol`, `alloy::sol`) give two messages.
    pub call: &'p str,
    /// The call's shape: how the message writes `call` (`call!`, `#[call]`, `#[derive(call)]`).
    pub shape: CallShape,
    /// The file read, as [`IncludePlace::path`].
    pub path: &'p str,
}

/// The folder, in the reader's path space, of the tree a crate whose package folder is
/// `package` (`/0/crates/x/`) is served in when it sees `seen` (D96): a dependency's tree is
/// its package (`/package`), a git dependency's its repository (`/repo`, D230) and a member's
/// the workspace (`/workspace`): its package folder less its dir (`/0`). `None` when the folder does not end in the member's dir (the texts and the
/// environment disagree: nothing is guessed). A path a sandbox records from its tree's root
/// (`crates/y/x.json`) is this folder joined with it: the form [`IncludePlace::path`] has.
pub fn served_tree<'p>(package: &'p str, seen: SeenRoot<'_>) -> Option<&'p str> {
    let package = package.trim_end_matches('/');
    match seen {
        SeenRoot::Package | SeenRoot::Git { dir: "" } | SeenRoot::Member { dir: "" } => Some(package),
        SeenRoot::Git { dir } | SeenRoot::Member { dir } => package.strip_suffix(dir)?.strip_suffix('/'),
    }
}

/// Resolve `written` from `calling` in the reader's path space. An included caller can be
/// anywhere in the served tree, including a sibling of the crate's package.
///
/// For a workspace member (`SeenRoot::Member`), relative paths (and paths under the member's
/// own seen root) may climb above the workspace root (`../../far/code.rs`, issue #1638 / rule 4
/// `superset-of-rust`) and are returned canonically under the workspace tree root
/// (`/0/../../far/code.rs`) with zero machine path in any key or record (rules 21, 25).
/// Absolute machine paths (`/etc/passwd`, another member's `/workspace/...`), paths that name
/// no file beneath the reached folder, and paths leaving a dependency's package or git
/// repository remain `None` (`Included::Outside`). A member whose package folder does not end
/// in its `dir` is `None` too (the texts and the environment disagree: nothing is guessed).
pub fn include_place<'a>(package: &str, seen: Option<SeenRoot<'_>>, calling: &str, written: &str, alloc: Alloc<'a>) -> Option<IncludePlace<'a>> {
    let tree = seen.unwrap_or(SeenRoot::Package);
    let base = served_tree(package, tree)?;
    // Both starting folders are tree-relative. Only an absolute path under the
    // crate's visible manifest directory starts in the package itself.
    let (folder, written) = if written.starts_with('/') {
        (tree.folder(), seen?.under(written)?)
    } else {
        let folder = calling.rsplit_once('/').map_or("", |(dir, _)| dir);
        let relative = if folder == base {
            ""
        } else {
            folder.strip_prefix(base)?.strip_prefix('/')?
        };
        (relative, written)
    };
    let mut path = GuardedString::from_str_in(base, alloc);
    let mut up: usize = 0;
    if let SeenRoot::Member { .. } = tree {
        let mut segments = guard(Vec::new(), alloc);
        for segment in folder.split('/').chain(written.split('/')) {
            match segment {
                "" | "." => {}
                ".." => {
                    if segments.0.pop().is_none() {
                        up = up.checked_add(1)?;
                    }
                }
                name => with alloc = alloc {
                    segments.0.push(name);
                },
            }
        }
        // Must name a file beneath the reached ancestor, never an empty path or bare `..` chain.
        if segments.0.is_empty() {
            return None;
        }
        for _ in 0..up {
            path.push_str("/..");
        }
        for segment in segments.0.iter() {
            path.push('/');
            path.push_str(segment);
        }
    } else {
        // The caller's folder already includes the package components when inside
        // the package. Prepending them again would also misplace sibling callers.
        let origin = if matches!(tree, SeenRoot::Git { .. }) { SourceOrigin::GitCheckout } else { SourceOrigin::Package };
        let Ok(target) = include_target(ReadRoot { origin, package: "" }, folder, written, alloc) else {
            return None;
        };
        for segment in target.iter() {
            path.push('/');
            path.push_str(segment);
        }
    }
    let in_tree = path.strip_prefix(base)?.strip_prefix('/')?;
    let outside_package = up > 0 || tree.left_package(in_tree);
    Some(IncludePlace { path, outside_package })
}
