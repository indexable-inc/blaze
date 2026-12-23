//! Allocation-free byte scanners and native byte vectors.
//!
//! The target's compile-time backend handles full chunks. Indices and masks describe bytes in
//! input order, including for slices that start at unaligned addresses.

pub use blaze_memchr::simd::*;

#[cfg(test)]
mod tests;
