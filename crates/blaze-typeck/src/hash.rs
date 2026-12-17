//! The content hash of a world's answer, which a read list keeps (typeck.md, "`World`").
//!
//! 64-bit FNV-1a (blaze-hash's `fnv`, its one home) behind a named domain. It becomes
//! blaze-ids' `ContentId` (BLAKE3, 256 bits) once that crate is at zero third-party crates; until
//! then a collision makes a stale read look fresh with probability about `2^-64` per read.

use blaze_hash::Fnv1a64;

/// A stable, seedless hasher: equal inputs give equal hashes on every machine and in every
/// process (rule 25). No state of the machine reaches it.
#[derive(Clone, Copy, Debug)]
pub struct StableHasher {
    state: Fnv1a64,
}

impl StableHasher {
    /// A hasher in a named domain, so two kinds of value never hash alike by construction.
    pub const fn new(domain: &str) -> StableHasher {
        StableHasher { state: Fnv1a64::new().str(domain).byte(0xff) }
    }

    /// The hash of the bytes so far, after `bytes`.
    pub const fn bytes(self, bytes: &[u8]) -> StableHasher {
        StableHasher { state: self.state.bytes(bytes) }
    }

    /// One byte.
    pub const fn byte(self, b: u8) -> StableHasher {
        StableHasher { state: self.state.byte(b) }
    }

    /// A `u32`, little-endian.
    pub fn u32(&mut self, v: u32) {
        *self = self.bytes(&v.to_le_bytes());
    }

    /// A `u64`, little-endian.
    pub fn u64(&mut self, v: u64) {
        *self = self.bytes(&v.to_le_bytes());
    }

    /// A `u128`, little-endian.
    pub fn u128(&mut self, v: u128) {
        *self = self.bytes(&v.to_le_bytes());
    }

    /// A tag byte, separating variants of an enum.
    pub fn tag(&mut self, v: u8) {
        *self = self.byte(v);
    }

    /// The hash.
    pub const fn finish(self) -> u64 {
        self.state.get()
    }
}

/// A value whose content a read list may hash. Implemented by every answer of `World`, so the
/// recorder hashes what the driver was told, negative answers included.
pub trait ContentHash {
    /// Feeds this value's content, and nothing of where it lives, to `h`.
    fn hash_into(&self, h: &mut StableHasher);
}

impl<T: ContentHash> ContentHash for Option<T> {
    fn hash_into(&self, h: &mut StableHasher) {
        match self {
            None => h.tag(0),
            Some(v) => {
                h.tag(1);
                v.hash_into(h);
            }
        }
    }
}

impl<T: ContentHash> ContentHash for [T] {
    fn hash_into(&self, h: &mut StableHasher) {
        h.u64(blaze_own::blaze_int::Cast::<usize, u64>::widen(self.len()));
        for v in self {
            v.hash_into(h);
        }
    }
}

impl ContentHash for u32 {
    fn hash_into(&self, h: &mut StableHasher) {
        h.u32(*self);
    }
}

impl ContentHash for u64 {
    fn hash_into(&self, h: &mut StableHasher) {
        h.u64(*self);
    }
}

impl ContentHash for bool {
    fn hash_into(&self, h: &mut StableHasher) {
        h.tag(u8::from(*self));
    }
}
