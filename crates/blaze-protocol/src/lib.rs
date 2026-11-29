//! What a build says as it goes ([`events`]: its records, the graph's nodes and how they
//! move, read by blaze-graph's plane), and nothing else.
//!
//! The frames, the encoded `Message` and its `SCHEMA`, `send`/`receive`, the records a
//! process wrote for another to follow, and the serde codec for deterministic CBOR had no
//! caller left and are deleted (D172): blaze-cbor is the one home of deterministic CBOR
//! (rule 30). The crate is the old scheduler layer's vocabulary, and goes with blaze-graph.

#![forbid(unsafe_code)]
#![feature(allocator_api)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]

pub mod events;

#[cfg(test)]
mod tests;
