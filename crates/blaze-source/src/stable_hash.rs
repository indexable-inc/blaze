//! The hasher cargo names a source's directories with: `rustc-stable-hash` 0.1.2's
//! `StableSipHasher128` (cargo's `util::hex::short_hash` and a source's `stable_hash`), here so
//! the names are cargo's to the byte with no third-party crate (docs/v2/plan/third-party.md).
//!
//! It is SipHash-1-3 with SipHash's 128-bit finish under the key (0, 0), over the bytes a
//! value's [`Hash`](core::hash::Hash) writes, each integer at a fixed width, little-endian:
//! `usize` as a `u64`, `isize` as one byte when below `0xff` and otherwise `0xff` then its eight
//! bytes sign-extended, `str` as its bytes then `0xff`. [`Hasher::finish`] folds the two halves
//! as the crate does, `low * 3 + high`.
//!
//! The bytes are taken one at a time: the names it makes are of a few dozen bytes, once per
//! source.

use core::hash::Hasher;

/// cargo's stable hasher (see the module).
#[derive(Clone, Debug)]
pub struct StableSip128 {
    v0: u64,
    v1: u64,
    v2: u64,
    v3: u64,
    /// The bytes since the last whole word, the first in the low byte.
    tail: u64,
    /// How many bytes `tail` holds, below eight.
    in_tail: u32,
    /// Every byte written, of which SipHash's finish takes the low eight bits.
    length: u64,
}

impl Default for StableSip128 {
    fn default() -> StableSip128 {
        StableSip128::new()
    }
}

impl StableSip128 {
    /// No bytes yet, under the key (0, 0), as `StableSipHasher128::new`.
    pub const fn new() -> StableSip128 {
        StableSip128 {
            v0: 0x736f_6d65_7073_6575,
            // The 128-bit variant's `0xee`.
            v1: 0x646f_7261_6e64_6f6d ^ 0xee,
            v2: 0x6c79_6765_6e65_7261,
            v3: 0x7465_6462_7974_6573,
            tail: 0,
            in_tail: 0,
            length: 0,
        }
    }

    fn bytes(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.tail |= u64::from(byte) << (8 * self.in_tail);
            self.in_tail += 1;
            self.length = self.length.wrapping_add(1);
            if self.in_tail == 8 {
                let word = self.tail;
                self.word(word);
                self.tail = 0;
                self.in_tail = 0;
            }
        }
    }

    /// One message word: a compression round between two xors.
    fn word(&mut self, word: u64) {
        self.v3 ^= word;
        self.round();
        self.v0 ^= word;
    }

    fn round(&mut self) {
        self.v0 = self.v0.wrapping_add(self.v1);
        self.v2 = self.v2.wrapping_add(self.v3);
        self.v1 = self.v1.rotate_left(13);
        self.v1 ^= self.v0;
        self.v3 = self.v3.rotate_left(16);
        self.v3 ^= self.v2;
        self.v0 = self.v0.rotate_left(32);

        self.v2 = self.v2.wrapping_add(self.v1);
        self.v0 = self.v0.wrapping_add(self.v3);
        self.v1 = self.v1.rotate_left(17);
        self.v1 ^= self.v2;
        self.v3 = self.v3.rotate_left(21);
        self.v3 ^= self.v0;
        self.v2 = self.v2.rotate_left(32);
    }

    /// The 128-bit hash of what was written, low half first, as `SipHasher128::finish128`.
    pub fn finish128(&self) -> [u64; 2] {
        let mut state = self.clone();
        let last = ((self.length & 0xff) << 56) | self.tail;
        state.word(last);
        state.v2 ^= 0xee;
        state.round();
        state.round();
        state.round();
        let low = state.v0 ^ state.v1 ^ state.v2 ^ state.v3;
        state.v1 ^= 0xdd;
        state.round();
        state.round();
        state.round();
        let high = state.v0 ^ state.v1 ^ state.v2 ^ state.v3;
        [low, high]
    }
}

impl Hasher for StableSip128 {
    /// The two halves folded as `rustc-stable-hash` folds them: `low * 3 + high`.
    fn finish(&self) -> u64 {
        let [low, high] = self.finish128();
        low.wrapping_mul(3).wrapping_add(high)
    }

    fn write(&mut self, bytes: &[u8]) {
        self.bytes(bytes);
    }

    fn write_u8(&mut self, i: u8) {
        self.bytes(&[i]);
    }

    fn write_u16(&mut self, i: u16) {
        self.bytes(&i.to_le_bytes());
    }

    fn write_u32(&mut self, i: u32) {
        self.bytes(&i.to_le_bytes());
    }

    fn write_u64(&mut self, i: u64) {
        self.bytes(&i.to_le_bytes());
    }

    fn write_u128(&mut self, i: u128) {
        self.bytes(&i.to_le_bytes());
    }

    fn write_usize(&mut self, i: usize) {
        self.bytes(&(i as u64).to_le_bytes());
    }

    fn write_i8(&mut self, i: i8) {
        self.bytes(&[i as u8]);
    }

    fn write_i16(&mut self, i: i16) {
        self.bytes(&i.to_le_bytes());
    }

    fn write_i32(&mut self, i: i32) {
        self.bytes(&i.to_le_bytes());
    }

    fn write_i64(&mut self, i: i64) {
        self.bytes(&i.to_le_bytes());
    }

    fn write_i128(&mut self, i: i128) {
        self.bytes(&i.to_le_bytes());
    }

    fn write_isize(&mut self, i: isize) {
        let value = i as i64 as u64;
        if value < 0xff {
            self.bytes(&[value as u8]);
        } else {
            self.bytes(&[0xff]);
            self.bytes(&value.to_le_bytes());
        }
    }
}

#[cfg(test)]
mod tests {
    use core::hash::{Hash, Hasher};

    use super::StableSip128;

    fn of<T: Hash + ?Sized>(value: &T) -> u64 {
        let mut hasher = StableSip128::new();
        value.hash(&mut hasher);
        hasher.finish()
    }

    /// A word split across writes hashes as the word written at once: the tail carries over.
    #[test]
    fn writes_are_one_byte_stream() {
        let mut whole = StableSip128::new();
        whole.write(b"0123456789abcdefXYZ");
        let mut parts = StableSip128::new();
        parts.write(b"012");
        parts.write(b"3456789a");
        parts.write(b"");
        parts.write(b"bcdefXYZ");
        assert_eq!(whole.finish128(), parts.finish128());
        assert_eq!(of("ab"), {
            let mut by_hand = StableSip128::new();
            by_hand.write(b"ab");
            by_hand.write_u8(0xff);
            by_hand.finish()
        });
        assert_eq!(of(&7usize), of(&7u64));
        assert_ne!(of(&3isize), of(&3i64));
    }
}
