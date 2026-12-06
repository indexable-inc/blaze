//! Integration test entry point running `bstd::net::fast`'s hardware-floor networking ladder
//! unit & DST suite (`src/net/fast_tests.rs`) directly against the public `bstd::net::fast` API.
//!
//! Run with `--features testing --test net_fast` so Stage-0 `cargo +nightly test` exercises
//! all `bstd::net::fast` unit & DST tests without compiling `bstd --lib`'s reflection-only
//! `blaze-text` unit tests.

#![cfg(feature = "testing")]

pub use bstd::hw;
pub use bstd::net::fast::*;

#[path = "../src/net/fast_tests.rs"]
mod fast_tests;
