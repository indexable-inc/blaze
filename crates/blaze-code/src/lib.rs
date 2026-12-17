//! Leaf record types, instruction encodings, unwind/EH tables, and data records for blaze
//! (docs/plan/design/run.md, "End state").
//!
//! The unified code record format (`bzcode10`: `Emitted`, `Sealed`, `RecordView`, `seal`,
//! `encode`, `read`, `place`) lives in `blaze-tier::record`.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![forbid(unsafe_code)]

pub mod a64;
pub mod datum;
pub mod eh;
pub mod image;
pub mod place;
pub mod record;
pub mod tls;
pub mod trap;
pub mod unwind;

pub use record::{CodeId, InstanceKey, Read};

/// Output for datum and unwind encoders. Unwind entries patch lengths and
/// addresses in place. Pass a capability vector as `&mut (&mut bytes, alloc)`,
/// using the same allocator that owns its backing block for growth and teardown.
pub trait ByteSink {
    fn bytes_mut(&mut self) -> &mut [u8];
    fn clear(&mut self);
    fn extend_from_slice(&mut self, bytes: &[u8]);

    fn push(&mut self, byte: u8) {
        self.extend_from_slice(&[byte]);
    }
}

impl ByteSink for (&mut blaze_own::cap::Vec<u8>, blaze_own::Alloc<'_>) {
    fn bytes_mut(&mut self) -> &mut [u8] {
        self.0.as_mut_slice()
    }

    fn clear(&mut self) {
        self.0.clear();
    }

    fn extend_from_slice(&mut self, bytes: &[u8]) {
        with alloc = self.1 { self.0.extend_from_slice(bytes) }
    }
}

#[expect(
    blaze::legacy_vec_in_blaze_edition,
    reason = "external callers in blaze-cli, blaze-ladder, and blaze-launcher still pass blaze_own::Vec<u8, A>"
)]
impl<A: core::alloc::Allocator> ByteSink for blaze_own::Vec<u8, A> {
    fn bytes_mut(&mut self) -> &mut [u8] {
        self.as_mut_slice()
    }

    fn clear(&mut self) {
        blaze_own::Vec::clear(self);
    }

    fn extend_from_slice(&mut self, bytes: &[u8]) {
        blaze_own::Vec::extend_from_slice(self, bytes);
    }
}

#[cfg(test)]
mod datum_tests;
#[cfg(test)]
mod eh_tests;
