//! blaze v2's values stored once by content: [`Consed`], what a value's content is;
//! [`content_of`], its [`ContentId`] (the BLAKE3 of the type's domain, then what
//! [`Consed::hash_content`] feeds); and [`ContentMap`], the single-owner map of values found by
//! that id, in an allocator its caller names. bstd re-exports the four (`bstd::map::{Content,
//! ContentMap, Mismatch, content_of}`).
//!
//! - Two unequal values with one content ID stop the process naming the type
//!   ([`ContentMap::insert`]): they would alias in every table keyed by the id.
//! - A value that comes with an id from outside is stored only when the id is its own
//!   ([`ContentMap::insert_claimed`]).
//! - Determinism: the map's order never reaches an output; what it prints is sorted by id.
//!
//! The shared, sharded interner that was here (`HashCons`, `Interned`, its packs and
//! `hash_std`) was deleted with nothing calling it (D172); the shared tables are blaze-core's
//! `SharedMap` and blaze-ids' interner.
//!
//! A sans-IO core: it reaches no clock, environment or IO, and allocates only in the map's own
//! allocator.

#![no_std]
// `ContentMap` names its allocator; blaze's lints name their tool (inert under rustc).
#![feature(allocator_ext, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
// Below bstd (bstd's `map` re-exports it): core and blaze-own only outside the tests.
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

// The tests' models and printing.
#[cfg(test)]
extern crate std;

mod content_map;

use blaze_ids::{ContentId, Domain, Hasher};

pub use crate::content_map::{ContentMap, Mismatch};

/// A value stored by content: its id is computed from what it feeds.
///
/// [`Consed::hash_content`] must feed everything [`Eq`] compares, and nothing it ignores:
/// equal values feed equal bytes, unequal values different bytes. A part that is itself stored
/// by content is fed by its content ID, never by an index or an address. A value that breaks
/// this is found when its twin is inserted, and the process stops naming its type.
pub trait Consed: Eq + Send + Sync + Sized {
    /// The domain of the type's content IDs, naming it and the version of its content
    /// (`"blaze v2 <what> <n>"`): declared once as a `static`.
    fn domain() -> &'static Domain;
    /// Feeds the value's content to `hasher`, which [`content_of`] made under
    /// [`Consed::domain`].
    fn hash_content(&self, hasher: &mut Hasher);
}

/// The content ID of `value`: what [`ContentMap::insert`] computes once per value it is given.
pub fn content_of<T: Consed>(value: &T) -> ContentId {
    let mut hasher = Hasher::of(T::domain());
    value.hash_content(&mut hasher);
    hasher.finish()
}
