//! A workspace's `Cargo.toml`s and its `Cargo.lock` read sans-IO, over text on blaze-own, as the
//! pinned nightly's cargo (`packages/pins/data/toolchain`) reads them, so that blaze knows a workspace without
//! running cargo: its packages, targets, dependencies, features and profiles, and the locked
//! graph.
//!
//! [`layout`] is the reader the new `blaze` reads a workspace with:
//!
//! - It starts from a package's directory, anchor-relative: `Layout::new("crates/app", alloc)`.
//! - `pass()` answers `Done(units)` or `Need(needs)`: manifest texts and directory listings by
//!   anchor-relative path. The caller answers each with `manifest(path, text)` or
//!   `listing(dir, entries)`, `None` for none there, and calls `pass()` again.
//! - `units.members`, in cargo's order, each have their `dir`, `name`, `edition`
//!   (`PackageEdition`: syntax, and `std_crate()`, `bstd` for a blaze edition), `lib` and
//!   `bins` with their `root` files, `dependencies` and `features`.
//! - Each dependency's `source` is `Member(index)`, `Path(dir)`, `Registry { req, registry }`
//!   or `Git { url, reference }`.
//! - Every package, target, dependency, feature and edition has a `span`: its manifest and the
//!   byte range of its line, for a finding to be placed on.
//!
//! [`lock`] reads a `Cargo.lock`, [`rustflags`] cargo's `build.rustflags` rule, and [`names`]
//! which package names cargo accepts.
//!
//! The cargo-compatible layer that was here (`Config`, `Workspace`, `metadata`, the profiles,
//! the serde schema), blaze-resolve and blaze-source were deleted on 2026-11-27: no command
//! reached them (`git log --diff-filter=D -- crates/blaze-resolve` finds the commit; the tree
//! before it holds them).

#![feature(allocator_api)]
// The lock reader regression walks the host workspace in test builds.
#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate alloc;

pub mod layout;
pub mod lock;
#[cfg(test)]
mod lock_ban_tests;
pub mod names;
// The root manifest's pinned native inputs and their pin files (native-inputs.md).
#[cfg(feature = "native")]
pub mod native;
// cargo's `build.rustflags` rule: the `--cfg`s a unit's cfg takes.
pub mod rustflags;

// Limit speculative reservations from external lengths. Grow with actual entries after that.
const MAX_INITIAL_CAPACITY: usize = 1024;
