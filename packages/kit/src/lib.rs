//! blaze's specialized collections: the structures a compiler and its runtime need that Rust's
//! std lacks, each blaze's own code (no third-party crate), each in an allocator its caller
//! names, each with its floor stated in its doc (bytes per element, cache lines per operation)
//! and a cost example under `examples/` that prints nanoseconds per operation at three sizes
//! against the std or naive form.
//!
//! | type | what | instead of |
//! |---|---|---|
//! | [`Id`], [`TypedId`], [`NonMax`] | a typed 32-bit id with a 4-byte `Option<TypedId<Tag>>` | `usize` indices into anything |
//! | [`Table`], [`table::Branded`] | a push returns a typed id. Read by id in O(1), with bounds proved once for a branded view | `Vec<T>[usize]`, `la_arena`, `index_vec` |
//! | [`TableSet`], [`TableMap`] | one bit or one slot per id through the largest inserted id, with no hashing | a hash set or map keyed by dense ids |
//! | [`InlineVec`] | `N` values inline, then spilled to the allocator | `smallvec` |
//! | [`UnionFind`] | union by rank, path halving, values per root, snapshots and rollback | `ena` |
//! | [`SparseSet`] | a bit and four bytes per id plus four bytes per dense entry. O(1) insert, remove and lookup. Clear walks members or the smaller bit array | a worklist and a separate vector of marks |
//! | [`IntervalSet`] | sorted disjoint ranges | rustc's `IntervalSet` |
//! | [`ChunkedBitSet`] | one word per 2,048 ids plus a shared block per mixed chunk. A copy duplicates the words and increments each mixed block's count. Lookup reads one or two cache lines | a bit set copied at every block entry |
//! | [`Heap4`] | a 4-ary min-heap in one vector: `blaze_own::Heap4`, re-exported (its one home, rule 30) | `BinaryHeap<Reverse<T>>` |
//! | [`TimerWheel`] | a hierarchical timer wheel, O(1) insert and cancel by a generational handle | a heap of deadlines |
//! | [`codec`], [`Dict`] | zigzag, LEB128 and a delta column on them; a dictionary column builder (bit-packing and Parquet's hybrid live in blaze-parquet) | ad hoc encoders, `IndexSet` interners |
//! | [`StaticSearch`] | a read-only sorted set laid out as an implicit B-tree of 16 keys a node | `binary_search` |
//!
//! # Rules every type here keeps
//!
//! - The allocator is a type parameter with no default and every constructor takes it
//!   (`new_in`, `try_with_capacity_in`); no `Default`, no `FromIterator` (rule 11).
//! - Every allocating method has a `try_` form returning the refusal (an
//!   [`AllocFailure`](blaze_own::AllocFailure), or a [`Refused`](blaze_own::Refused) with the
//!   value handed back) and leaving the value as it was; the plain form panics with it, which
//!   fails one job (rule 20). Held by `every_failure` tests.
//! - Where an index is stored it is a 32-bit [`Id`]; integer conversions go through
//!   `blaze-int`, never a bare `as`.
//! - Each structure has a model-based property test on `blaze_sim::check` against the obvious
//!   slow structure, and a planted bug its oracle catches (`src/tests/`).
//!
//! # Unsafe code
//!
//! [`InlineVec`] manages inline slots and heap storage. [`ChunkedBitSet`] manages counted
//! chunk blocks. These two modules contain the crate's unsafe code. Each block documents
//! the invariant it relies on.
//!
//! # Callers
//!
//! Moved (2026-11-15): blaze-graph's batch order and blaze-protocol's node order (Kahn's ready
//! set) to [`Heap4`]; blaze-parquet's thrift zigzag and
//! varint to [`codec`]; blaze-typeck's toy variable table to [`UnionFind`]. Left for when their
//! crates come back from the parked list (the root manifest's `exclude`): blaze-codegen's
//! `BinaryHeap` (src/driver/support.rs) to [`Heap4`], and blaze-link's `SmallVec`s
//! (symbols.rs, macho.rs, native.rs, target.rs, lib.rs) to [`InlineVec`].

#![no_std]
#![feature(allocator_ext, core_intrinsics)]
// blaze's lints (`blaze::trust`) name their tool; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]
#![blaze::trust(
    unsafe,
    reason = "InlineVec manages inline slots and heap storage, and ChunkedBitSet manages counted chunk blocks"
)]

// Tests compare against std's collections and keep the planted bug in a thread-local.
#[cfg(test)]
extern crate std;

mod id;
pub mod newtype;
mod error;

pub mod chunked;
pub mod codec;
pub mod dict;
pub mod inline_vec;
pub mod interval;
pub mod search;
pub mod sparse;
pub mod table;
pub mod union_find;
pub mod wheel;

// A switch that plants a known bug, for the oracles' controls (rule 53); `false` outside tests.
mod plant;

#[cfg(test)]
mod tests;

pub use chunked::ChunkedBitSet;
pub use dict::Dict;
// The heap's one home is blaze-own (rule 30); the name stays here for blaze-kit's callers.
pub use blaze_own::Heap4;
pub use id::{Id, NonMax, TypedId};
pub use inline_vec::InlineVec;
pub use interval::IntervalSet;
pub use newtype::Newtype;
pub use search::StaticSearch;
pub use sparse::SparseSet;
pub use table::{Table, TableMap, TableSet};
pub use union_find::UnionFind;
pub use wheel::TimerWheel;
