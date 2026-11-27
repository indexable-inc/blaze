//! What a build says as it goes ([`events`]: its records, the graph's nodes and how they
//! move, read by blaze-graph's plane), and the serde codec for RFC 8949 section 4.2.1's core
//! deterministic CBOR ([`cbor`]) that blaze-launch's wire check and the tests still name.
//!
//! The frames, the [`cbor`]-encoded `Message` and its `SCHEMA`, `send`/`receive` and the
//! records a process wrote for another to follow had no caller and are deleted (D172). The
//! codec is slated for deletion too: blaze-cbor is the one home of deterministic CBOR (rule
//! 30), and [`cbor`] goes once its last callers are on it.

#![forbid(unsafe_code)]
#![feature(allocator_api)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]

mod keyed;

pub mod cbor;
pub mod events;

#[doc(hidden)]
pub use serde as __serde;

#[cfg(test)]
mod tests;

// `blaze_fuzz::largest_allocation` in the tests measures through it.
#[cfg(test)]
#[global_allocator]
static ALLOC: blaze_alloc_count::Counting = blaze_alloc_count::Counting;
