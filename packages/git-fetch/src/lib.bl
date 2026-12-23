//! A commit of a git repository, as Cargo's git dependencies need it, with no `git2`, `gix` or
//! `git` binary: smart HTTP protocol v2's requests and answers (`fetch_request`,
//! `fetched_pack` under feature `fetch`; blaze-fetch carries them over HTTPS), the pack indexed in place and read
//! one object at a time (`Index`: offset and reference deltas, every size and the base cache
//! bounded), and the commit's files handed out (`files`), each name checked so none leaves
//! the checkout.
//!
//! **SHA-1 is git's object id here, never trust** (blaze-sha1, its one home). A git dependency is trusted by
//! the commit its lock file pins, fetched over TLS from its host; blaze's records use BLAKE3
//! and SHA-256.
//!
//! All of it is sans-IO: bytes in, bytes out.

#![no_std]
#![cfg_attr(test, feature(allocator_api))]
// `#![blaze::sans_io]` names blaze's tool; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

mod oid;
#[cfg(feature = "fetch")]
mod pack;
#[cfg(feature = "fetch")]
pub mod pkt;
#[cfg(feature = "fetch")]
mod plant;
#[cfg(feature = "fetch")]
pub mod protocol;
#[cfg(feature = "fetch")]
pub mod store;
#[cfg(feature = "fetch")]
mod tree;

#[cfg(all(test, feature = "fetch"))]
mod tests;

pub use oid::{Kind, Oid};
#[cfg(feature = "fetch")]
pub use oid::oid_of;
#[cfg(feature = "fetch")]
pub use pack::{CacheStats, DeltaWhy, Found, Index, Limits as PackLimits, PackError, PackWhy, PlantedIndex};
#[cfg(feature = "fetch")]
pub use plant::GitFetchPlant;
#[cfg(feature = "fetch")]
pub use pkt::{Lines, Pkt, PktWhy};
#[cfg(feature = "fetch")]
pub use protocol::{check_advertisement, fetch as fetch_request, fetched_pack, find_ref, ls_refs};
#[cfg(feature = "fetch")]
pub use tree::{File, Limits as TreeLimits, Mode, TreeError, TreeWhy, files, walk_with};

/// Release scratch storage with its growth allocator on every exit, including parse errors.
#[cfg(feature = "fetch")]
pub(crate) fn scratch<'a, T>(
    alloc: blaze_own::Alloc<'a>,
) -> blaze_own::LinearGuard<blaze_own::cap::Vec<T>, impl FnOnce(blaze_own::cap::Vec<T>) + 'a> {
    use blaze_own::{DropWith, LinearGuard, cap::Vec};

    LinearGuard::new(Vec::new(), move |values: Vec<T>| values.drop_with(alloc))
}
