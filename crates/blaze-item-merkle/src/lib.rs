//! Unified item-keyed mmap Merkle store (`BZMN01` item nodes + `BZMT01` module trees).
//!
//! Collapses all five front-end item layers (`Outline`, `ScopeRecord`, `ItemsRecord`,
//! `FrozenHead`, `BodyFacts`, and `BZIR01`) into ONE immutable, 8-byte-aligned, content-addressed
//! item-node Merkle graph with **zero stored allocators** (branded [`blaze_own::UnmanagedVec`] +
//! [`blaze_own::DropWith`] over caller-passed `&BrandedAlloc<'id, A>`):
//!
//! - [`node`]: Zero-copy `BZMN01` immutable item nodes (`encode_item_node`,
//!   `VerifiedItemNode::open`), verified once on open (Rule 74) with domain-separated BLAKE3
//!   digests and strictly sorted, deduplicated outgoing [`MerkleEdge`]s.
//! - [`tree`]: Content-addressed `BZMT01` module trees (`ModuleTreeRecord`,
//!   `VerifiedModuleTree`), `O(1)`/`O(N)` sorted merge-join diff engine (`diff_trees`,
//!   `MerkleDiff`), iterative zero-recursion reverse-edge closure (`TransitiveInvalidation`), and
//!   flat-arena content-addressed pool (`MerkleModuleTree`).
//! - [`plant`]: Typed planted-bug seam (`MerklePlant`) for `blaze-sim` DST negative controls.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators.

#![no_std]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

pub mod node;
pub mod plant;
pub mod tree;

#[cfg(test)]
mod sim_tests;

pub use node::{
    BindingsDigest, BodyDigest, EDGE_WIRE_SIZE, EdgeKind, EdgesIter, EdgesView, ItemKind,
    ItemNodeInput, MerkleEdge, MerkleError, NODE_HEADER_SIZE, NODE_MAGIC, NODE_VERSION,
    NodeDigest, SurfaceDigest, VerifiedItemNode, canonicalize_surface_text, compute_node_digest,
    compute_node_digest_planted, encode_item_node, encode_item_node_in, encode_item_node_planted,
};
pub use plant::MerklePlant;
pub use tree::{
    MerkleDiff, MerkleModuleTree, ModuleTreeRecord, TREE_ENTRY_WIRE_SIZE, TREE_HEADER_SIZE,
    TREE_MAGIC, TREE_VERSION, TransitiveInvalidation, TreeDigest, TreeEntriesIter, TreeEntry,
    VerifiedModuleTree, diff_trees, try_diff_trees,
};
