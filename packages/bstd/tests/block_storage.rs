//! Integration test entry point running `bstd::block`'s TigerBeetle-style storage engine DSTs
//! (`src/block/storage_tests.rs`) directly against the public `bstd::block` API.

pub use bstd::block::*;

#[path = "../src/block/storage_tests.rs"]
mod storage_tests;
