//! Rule `weak_source_pin`, deny by default: every source a build reads is pinned by a strong
//! digest of its bytes, or it is refused.
//!
//! | source                         | pinned by                                    |
//! |--------------------------------|----------------------------------------------|
//! | the toolchain's `library/`     | its digest in `blaze.lock` (`[blaze]`)        |
//! | a registry package             | its sha256 in `Cargo.lock` (`checksum`)       |
//! | a git package at a commit      | its tree's BLAKE3 in `blaze.lock` (`[git]`)   |
//! | a path inside the workspace    | the workspace itself: what is being built     |
//! | a path outside the workspace   | nothing: refused unless `allow-unpinned-paths` |
//!
//! A git commit id alone does not verify the bytes of the checkout. For both SHA-1 and
//! SHA-256 repositories, a git package is accepted only with its
//! tree's digest recorded ([`require_git`], which the build's load calls before it asks for
//! the checkout), and the tree that was fetched must be that digest ([`verify_git`], which
//! the git fetcher calls before the checkout is used). [`check`] is the same rule over a
//! whole lock, for `blaze audit`.

#![blaze::sans_io]
#![deny(blaze::sans_io_core)]

use alloc::{borrow::ToOwned, string::String, string::ToString};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};
use core::fmt;

use blaze_fetch::{Algo, Digest};

use blaze_manifest::lock::{Checksum, Lock, LockPackage, LockSource as Source};
use crate::pins::{SourcePins, is_commit};
use crate::policy::Settings;
use crate::{UNPINNED_PATH, WEAK_SOURCE_PIN};

/// What to run to record a git source's pin.
pub const PIN_COMMAND: &str = "blaze audit pin";

/// A source refused, naming the package and what to do.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum PinRefused {
    /// No digest of `url` at `commit` in `blaze.lock`.
    Missing { package: String, url: String, commit: String },
    /// The tree fetched is not the digest `blaze.lock` records.
    Mismatch { package: String, url: String, commit: String, recorded: Digest, found: Digest },
    /// The tree has no digest: why ([`crate::tree::TreeRefused`]).
    Tree { package: String, url: String, commit: String, why: String },
    /// `Cargo.lock` names the commit by less than its whole id, or names none.
    NoCommit { package: String, url: String, commit: String },
    /// A registry package without a `checksum` in `Cargo.lock`.
    NoChecksum { package: String, version: String, registry: String },
    /// A path dependency outside the workspace, not allowed unpinned.
    OutsidePath { package: String, path: String },
}

impl PinRefused {
    /// The rule that refused it.
    pub fn rule(&self) -> &'static str {
        match self {
            PinRefused::OutsidePath { .. } => UNPINNED_PATH,
            PinRefused::Missing { .. }
            | PinRefused::Mismatch { .. }
            | PinRefused::Tree { .. }
            | PinRefused::NoCommit { .. }
            | PinRefused::NoChecksum { .. } => WEAK_SOURCE_PIN,
        }
    }

    /// The package it is about.
    pub fn package(&self) -> &str {
        match self {
            PinRefused::Missing { package, .. }
            | PinRefused::Mismatch { package, .. }
            | PinRefused::Tree { package, .. }
            | PinRefused::NoCommit { package, .. }
            | PinRefused::NoChecksum { package, .. }
            | PinRefused::OutsidePath { package, .. } => package,
        }
    }
}

impl fmt::Display for PinRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rule = self.rule();
        match self {
            PinRefused::Missing { package, url, commit } => write!(
                f,
                "`{package}` comes from git `{url}` at {commit}, which `blaze.lock` does not pin: a commit id \
                 alone is no pin (rule `{rule}`); run `{PIN_COMMAND}` to record its tree's BLAKE3, and review \
                 the diff of `blaze.lock`"
            ),
            PinRefused::Mismatch { package, url, commit, recorded, found } => write!(
                f,
                "`{package}` comes from git `{url}` at {commit}, whose tree is {found}, not the {recorded} \
                 `blaze.lock` pins (rule `{rule}`): the repository served another tree under that commit; find \
                 out why before pinning it again with `{PIN_COMMAND}`"
            ),
            PinRefused::Tree { package, url, commit, why } => write!(
                f,
                "`{package}` comes from git `{url}` at {commit}, whose tree is refused (rule `{rule}`): {why}"
            ),
            PinRefused::NoCommit { package, url, commit } => write!(
                f,
                "`{package}` comes from git `{url}` at `{commit}`, which is no whole commit id (rule `{rule}`): \
                 lock it again so `Cargo.lock` names the commit, then run `{PIN_COMMAND}`"
            ),
            PinRefused::NoChecksum { package, version, registry } => write!(
                f,
                "`{package} {version}` comes from `{registry}` without a `checksum` in `Cargo.lock` (rule \
                 `{rule}`): nothing pins its bytes; lock it again with a registry that serves checksums"
            ),
            PinRefused::OutsidePath { package, path } => write!(
                f,
                "`{package}` is a path dependency at `{path}`, outside the workspace, which no digest pins (rule \
                 `{rule}`): move it into the workspace, or name it in `allow-unpinned-paths` of \
                 `[workspace.metadata.blaze.audit]`"
            ),
        }
    }
}

// Public package and pin fields can also be supplied without going through either lock reader.
fn validate_git(package: &str, url: &str, commit: &str) -> Result<(), PinRefused> {
    if !is_commit(commit) {
        return Err(PinRefused::NoCommit { package: package.to_owned(), url: url.to_owned(), commit: commit.to_owned() });
    }
    if !blaze_manifest::lock::is_git_url(url) {
        return Err(PinRefused::Tree {
            package: package.to_owned(),
            url: url.to_owned(),
            commit: commit.to_owned(),
            why: "invalid git repository URL".to_owned(),
        });
    }
    Ok(())
}

/// The digest `blaze.lock` pins `url` at `commit` by, or why `package` is refused: the check
/// the load makes before it asks for a git package's checkout.
pub fn require_git<'a>(pins: &'a SourcePins, package: &str, url: &str, commit: &str) -> Result<&'a Digest, PinRefused> {
    validate_git(package, url, commit)?;
    match pins.git(url, commit) {
        Some(pin) => Ok(&pin.tree),
        None => Err(PinRefused::Missing { package: package.to_owned(), url: url.to_owned(), commit: commit.to_owned() }),
    }
}

/// Whether the tree fetched, `found` (in the recorded digest's algorithm), is the one pinned.
pub fn verify_git(recorded: &Digest, found: &Digest, package: &str, url: &str, commit: &str) -> Result<(), PinRefused> {
    validate_git(package, url, commit)?;
    if crate::ct_eq_digest(recorded, found) {
        return Ok(());
    }
    Err(PinRefused::Mismatch {
        package: package.to_owned(),
        url: url.to_owned(),
        commit: commit.to_owned(),
        recorded: recorded.clone(),
        found: found.clone(),
    })
}

/// The digest of a git tree, where a driver has it: what [`check`] compares a pin against.
pub trait Trees {
    /// The digest in `algo` of `url`'s tree at `commit`, `Ok(None)` when it is not on disk
    /// (so not verified, though the pin is still required), or why it has none.
    fn tree(&mut self, url: &str, commit: &str, algo: Algo) -> Result<Option<Digest>, String>;
}

/// A path dependency outside the workspace, as the driver found it.
#[derive(Clone, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub struct OutsidePath {
    pub package: String,
    pub path: String,
}

/// One source the check passed, and how it was pinned: for the report's account of what was
/// checked.
#[derive(Clone, PartialEq, Eq, Debug, PartialOrd, Ord)]
pub enum Pinned {
    /// A git tree that matched its pin, or whose pin is recorded but whose tree is not on disk.
    Git { package: String, url: String, commit: String, tree: Digest, verified: bool },
    /// An outside path allowed unpinned.
    AllowedPath { package: String, path: String },
}

/// Lock indices follow the input file. Use package identity to order graph edges and driver calls.
pub(crate) fn package_order<'a>(a: &LockPackage<'a>, b: &LockPackage<'a>) -> core::cmp::Ordering {
    a.name.as_str().cmp(b.name.as_str())
        .then_with(|| a.version.cmp(&b.version))
        .then_with(|| a.source_text.as_str().cmp(b.source_text.as_str()))
}

pub(crate) fn ordered_packages<'s, 'a>(lock: &'s Lock<'a>) -> Vec<(usize, &'s LockPackage<'a>)>
using alloc: Alloc<'_> {
    let mut packages = crate::scratch(alloc);
    packages.extend_from_iter(lock.packages.iter().enumerate());
    packages.sort_by(|(_, a), (_, b)| package_order(a, b));
    LinearGuard::dismiss(packages)
}

/// Every source of `lock` and every outside path dependency, checked: the refusals, and the
/// git trees and paths it passed, each sorted.
pub fn check(
    lock: &Lock<'_>,
    outside: &[OutsidePath],
    pins: &SourcePins,
    settings: &Settings,
    trees: &mut dyn Trees,
) -> (Vec<PinRefused>, Vec<Pinned>) using alloc: Alloc<'_> {
    let packages = LinearGuard::new(ordered_packages(lock), |v: Vec<_>| v.drop_with(alloc));
    check_packages(&packages, outside, pins, settings, trees)
}

pub(crate) fn check_packages(
    packages: &[(usize, &LockPackage<'_>)],
    outside: &[OutsidePath],
    pins: &SourcePins,
    settings: &Settings,
    trees: &mut dyn Trees,
) -> (Vec<PinRefused>, Vec<Pinned>) using alloc: Alloc<'_> {
    let mut refused = crate::scratch(alloc);
    let mut passed = crate::scratch(alloc);
    for &(_, package) in packages {
        let name = package.name.as_str();
        match &package.source {
            Source::Path => {}
            Source::Registry { .. } => {
                let strong = match &package.checksum {
                    Checksum::Sha256(it) => blaze_hex::decode_lower_array::<32>(it.as_bytes()).is_ok(),
                    Checksum::Absent => false,
                };
                if !strong {
                    refused.push(PinRefused::NoChecksum {
                        package: name.to_owned(),
                        version: package.version.to_string(),
                        // The registry as `Cargo.lock` names it: its `source`, prefix and all.
                        registry: package.source_text.as_str().to_owned(),
                    });
                }
            }
            Source::Git { url, commit, .. } => {
                let (url, commit) = (&url.as_str().to_owned(), &commit.as_str().to_owned());
                let recorded = match require_git(pins, name, url, commit) {
                    Ok(it) => it,
                    Err(why) => {
                        refused.push(why);
                        continue;
                    }
                };
                let pinned = |verified| Pinned::Git {
                    package: name.to_owned(),
                    url: url.clone(),
                    commit: commit.clone(),
                    tree: recorded.clone(),
                    verified,
                };
                match trees.tree(url, commit, recorded.algo()) {
                    Ok(None) => passed.push(pinned(false)),
                    Ok(Some(found)) => match verify_git(recorded, &found, name, url, commit) {
                        Ok(()) => passed.push(pinned(true)),
                        Err(why) => refused.push(why),
                    },
                    Err(why) => refused.push(PinRefused::Tree {
                        package: name.to_owned(),
                        url: url.clone(),
                        commit: commit.clone(),
                        why,
                    }),
                }
            }
        }
    }
    for path in outside {
        if settings.allows_unpinned_path(&path.package) {
            passed.push(Pinned::AllowedPath { package: path.package.clone(), path: path.path.clone() });
        } else {
            refused.push(PinRefused::OutsidePath { package: path.package.clone(), path: path.path.clone() });
        }
    }
    refused.sort_by(|a, b| (a.package(), a.to_string()).cmp(&(b.package(), b.to_string())));
    refused.dedup_with(drop);
    passed.sort();
    passed.dedup_with(drop);
    (LinearGuard::dismiss(refused), LinearGuard::dismiss(passed))
}
