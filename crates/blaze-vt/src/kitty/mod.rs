//! APC: kitty graphics and the glyph protocol (vt-inventory.md section 9; ghostty's
//! `src/terminal/kitty/graphics_*.zig`, `apc.zig`, `apc/glyph/*`).

pub mod apc;
pub mod command;
pub mod exec;
pub mod glyph;
pub mod image;
pub(crate) mod num;
pub mod storage;
pub mod unicode;

use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};

/// A payload can outlive its parser and move between host requests, images and
/// the image store. Keep its release capability with it across those transfers.
pub struct Payload<'a> {
    storage: LinearGuard<PayloadStorage<'a>, for<'b> fn(PayloadStorage<'b>)>,
}

struct PayloadStorage<'a> {
    bytes: Vec<u8>,
    alloc: Alloc<'a>,
}

impl<'a> Payload<'a> {
    pub fn new(alloc: Alloc<'a>) -> Self {
        fn release(#[blaze::consumes] storage: PayloadStorage<'_>) {
            storage.bytes.drop_with(storage.alloc);
        }
        let release: for<'b> fn(PayloadStorage<'b>) = release;
        Self { storage: LinearGuard::new(PayloadStorage { bytes: Vec::new(), alloc }, release) }
    }

    pub fn as_slice(&self) -> &[u8] {
        self.storage.bytes.as_slice()
    }

    pub fn try_extend_from_slice(&mut self, bytes: &[u8]) -> Result<(), AllocFailure> {
        with alloc = self.storage.alloc { self.storage.bytes.try_extend_from_slice(bytes) }
    }
}

impl core::ops::Deref for Payload<'_> {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl core::fmt::Debug for Payload<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Payload")
            .field("bytes", &self.storage.bytes)
            .field("alloc", &self.storage.alloc)
            .finish()
    }
}

/// A reply's bytes, built in place: the longest kitty or glyph reply fits.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Wire {
    buf: [u8; Wire::CAP],
    len: usize,
}

impl Wire {
    /// The most bytes a reply may have.
    pub const CAP: usize = 256;

    /// An empty reply.
    pub const fn new() -> Wire {
        Wire { buf: [0; Wire::CAP], len: 0 }
    }

    /// Oversized replies stay invalid (empty), even after later appends.
    pub fn put(&mut self, bytes: &[u8]) {
        let end = self.len.saturating_add(bytes.len());
        let Some(dst) = self.buf.get_mut(self.len..end) else {
            self.len = Wire::CAP + 1;
            return;
        };
        dst.copy_from_slice(bytes);
        self.len = end;
    }

    /// Append `n` in decimal.
    pub fn put_decimal(&mut self, mut n: u64) {
        let mut digits = [0u8; 20];
        let mut start = digits.len();
        for (at, digit) in digits.iter_mut().enumerate().rev() {
            let [units, ..] = (n % 10).to_le_bytes();
            *digit = b'0' + units;
            start = at;
            n /= 10;
            if n == 0 {
                break;
            }
        }
        if let Some(encoded) = digits.get(start..) {
            self.put(encoded);
        }
    }

    pub fn as_bytes(&self) -> &[u8] {
        self.buf.get(..self.len).unwrap_or_default()
    }

    pub fn is_empty(&self) -> bool {
        self.as_bytes().is_empty()
    }
}

impl Default for Wire {
    fn default() -> Wire {
        Wire::new()
    }
}

impl core::fmt::Debug for Wire {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "Wire(\"{}\")", self.as_bytes().escape_ascii())
    }
}

#[cfg(test)]
#[test]
fn oversized_reply_never_emits_a_partial_frame() {
    let mut wire = Wire::new();
    wire.put(&[b'x'; Wire::CAP]);
    assert_eq!(wire.as_bytes().len(), Wire::CAP);
    wire.put(b"!");
    assert!(wire.is_empty());
    wire.put(b"tail");
    assert!(wire.as_bytes().is_empty());
}
