//! FNV-1a (Fowler, Noll, Vo; draft-eastlake-fnv), the one home of it: a seedless, stable hash of
//! bytes that a `const fn` can compute, for a fingerprint that must be equal on every machine
//! and in every process (rule 25) where a table's [`FixedState`](crate::FixedState) is not
//! reachable (a `const` item, a build script, a name in a file path).
//!
//! It is not a hasher for tables (each byte is a dependent multiply, and it is weak on short
//! keys: [`FixedState`](crate::FixedState) is the table hasher) and it is no content id
//! (64 bits collide where content ids must not: blaze-ids' `ContentId`).
//!
//! - One shot: [`fnv1a_64`], [`fnv1a_32`].
//! - In parts, `const`: [`Fnv1a64::new`] then [`Fnv1a64::bytes`], [`Fnv1a64::u64_le`], ... and
//!   [`Fnv1a64::get`]; [`Fnv1a64::from_state`] continues a chain from a hash already made.
//! - As a [`core::hash::Hasher`] and a [`core::fmt::Write`]: every integer is written
//!   little-endian at its own width (`usize` and `isize` as 64 bits), so the hash of a value is
//!   the same on every target, which `Hasher`'s defaults (native order, native `usize`) are not.

#![blaze::sans_io]

use core::fmt;
use core::hash::Hasher;

/// FNV-1a's 64-bit offset basis: the hash of no bytes.
pub const FNV64_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
/// FNV's 64-bit prime, 2^40 + 2^8 + 0xb3.
pub const FNV64_PRIME: u64 = 0x0000_0100_0000_01b3;
/// FNV-1a's 32-bit offset basis: the hash of no bytes.
pub const FNV32_OFFSET: u32 = 0x811c_9dc5;
/// FNV's 32-bit prime, 2^24 + 2^8 + 0x93.
pub const FNV32_PRIME: u32 = 0x0100_0193;

/// The 64-bit FNV-1a of `bytes`.
#[must_use]
pub const fn fnv1a_64(bytes: &[u8]) -> u64 {
    Fnv1a64::new().bytes(bytes).get()
}

/// The 32-bit FNV-1a of `bytes`.
#[must_use]
pub const fn fnv1a_32(bytes: &[u8]) -> u32 {
    let mut hash = FNV32_OFFSET;
    let mut at = 0;
    while at < bytes.len() {
        hash ^= bytes[at] as u32;
        hash = hash.wrapping_mul(FNV32_PRIME);
        at += 1;
    }
    hash
}

/// A 64-bit FNV-1a of bytes given in parts: the same as [`fnv1a_64`] of them joined. A value,
/// not a place: each step returns the next state, so a `const fn` can chain it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fnv1a64 {
    state: u64,
}

impl Fnv1a64 {
    /// The hash of no bytes (the offset basis).
    #[expect(clippy::new_without_default, reason = "a hash's start is named, not defaulted")]
    #[must_use]
    pub const fn new() -> Fnv1a64 {
        Fnv1a64 { state: FNV64_OFFSET }
    }

    /// The hash continued from `state`, a hash this type made before (a chain kept as a `u64`).
    #[must_use]
    pub const fn from_state(state: u64) -> Fnv1a64 {
        Fnv1a64 { state }
    }

    /// After one byte.
    #[must_use]
    pub const fn byte(self, byte: u8) -> Fnv1a64 {
        Fnv1a64 { state: (self.state ^ byte as u64).wrapping_mul(FNV64_PRIME) }
    }

    /// After `bytes`.
    #[must_use]
    pub const fn bytes(self, bytes: &[u8]) -> Fnv1a64 {
        let mut state = self.state;
        let mut at = 0;
        while at < bytes.len() {
            state = (state ^ bytes[at] as u64).wrapping_mul(FNV64_PRIME);
            at += 1;
        }
        Fnv1a64 { state }
    }

    /// After the UTF-8 bytes of `text` (no length, no terminator: `"ab"` then `"c"` hashes as
    /// `"abc"`; a caller joining fields writes a separator byte).
    #[must_use]
    pub const fn str(self, text: &str) -> Fnv1a64 {
        self.bytes(text.as_bytes())
    }

    /// After `value`'s two bytes, little-endian.
    #[must_use]
    pub const fn u16_le(self, value: u16) -> Fnv1a64 {
        self.bytes(&value.to_le_bytes())
    }

    /// After `value`'s four bytes, little-endian.
    #[must_use]
    pub const fn u32_le(self, value: u32) -> Fnv1a64 {
        self.bytes(&value.to_le_bytes())
    }

    /// After `value`'s eight bytes, little-endian.
    #[must_use]
    pub const fn u64_le(self, value: u64) -> Fnv1a64 {
        self.bytes(&value.to_le_bytes())
    }

    /// After `value`'s sixteen bytes, little-endian.
    #[must_use]
    pub const fn u128_le(self, value: u128) -> Fnv1a64 {
        self.bytes(&value.to_le_bytes())
    }

    /// The hash of everything given so far.
    #[must_use]
    pub const fn get(self) -> u64 {
        self.state
    }
}

/// Every integer little-endian at its own width, `usize` and `isize` as 64 bits.
impl Hasher for Fnv1a64 {
    fn finish(&self) -> u64 {
        self.state
    }

    fn write(&mut self, bytes: &[u8]) {
        *self = self.bytes(bytes);
    }

    fn write_u8(&mut self, value: u8) {
        *self = self.byte(value);
    }

    fn write_u16(&mut self, value: u16) {
        *self = self.u16_le(value);
    }

    fn write_u32(&mut self, value: u32) {
        *self = self.u32_le(value);
    }

    fn write_u64(&mut self, value: u64) {
        *self = self.u64_le(value);
    }

    fn write_u128(&mut self, value: u128) {
        *self = self.u128_le(value);
    }

    fn write_usize(&mut self, value: usize) {
        // `usize` is at most 64 bits on every target blaze builds for (blaze-int's doc).
        *self = self.u64_le(value as u64);
    }

    fn write_i8(&mut self, value: i8) {
        self.write_u8(value.cast_unsigned());
    }

    fn write_i16(&mut self, value: i16) {
        self.write_u16(value.cast_unsigned());
    }

    fn write_i32(&mut self, value: i32) {
        self.write_u32(value.cast_unsigned());
    }

    fn write_i64(&mut self, value: i64) {
        self.write_u64(value.cast_unsigned());
    }

    fn write_i128(&mut self, value: i128) {
        self.write_u128(value.cast_unsigned());
    }

    fn write_isize(&mut self, value: isize) {
        // As `write_usize`: sign-extended to 64 bits, then its bits.
        self.write_i64(value as i64);
    }
}

/// Text written with `write!` is hashed as its UTF-8 bytes, with nothing allocated.
impl fmt::Write for Fnv1a64 {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        *self = self.str(text);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use core::fmt::Write as _;
    use core::hash::Hasher as _;

    use super::*;

    /// The vectors of draft-eastlake-fnv's test suite (section 7, "FNV1a" rows) and of Noll's
    /// `test_fnv.c`.
    #[test]
    fn known_hashes() {
        let cases64: [(&[u8], u64); 5] = [
            (b"", 0xcbf2_9ce4_8422_2325),
            (b"a", 0xaf63_dc4c_8601_ec8c),
            (b"foobar", 0x8594_4171_f739_67e8),
            (b"\0", 0xaf63_bd4c_8601_b7df),
            (b"chongo was here!\n", 0x4681_0940_eff5_f915),
        ];
        for (input, want) in cases64 {
            assert_eq!(fnv1a_64(input), want, "{input:?}");
        }
        let cases32: [(&[u8], u32); 4] = [
            (b"", 0x811c_9dc5),
            (b"a", 0xe40c_292c),
            (b"foobar", 0xbf9c_f968),
            (b"\0", 0x050c_5d1f),
        ];
        for (input, want) in cases32 {
            assert_eq!(fnv1a_32(input), want, "{input:?}");
        }
    }

    /// A `const` item can hold a hash, and a constant folds the same as at run time.
    #[test]
    fn const_hashes_equal_run_time_ones() {
        const FOOBAR: u64 = fnv1a_64(b"foobar");
        const PARTS: u64 = Fnv1a64::new().str("foo").bytes(b"ba").byte(b'r').get();
        assert_eq!(FOOBAR, 0x8594_4171_f739_67e8);
        assert_eq!(PARTS, FOOBAR);
    }

    #[test]
    fn parts_hash_as_the_whole() {
        let whole = fnv1a_64(b"chongo was here!\n");
        for cut in 0..=17 {
            let (head, tail) = b"chongo was here!\n".split_at(cut);
            let chained = Fnv1a64::from_state(fnv1a_64(head)).bytes(tail).get();
            assert_eq!(chained, whole, "cut at {cut}");
        }
    }

    /// Integers are little-endian at their width on every target, through every door.
    #[test]
    fn integers_are_little_endian() {
        let value = 0x0102_0304_0506_0708_u64;
        let want = fnv1a_64(&[8, 7, 6, 5, 4, 3, 2, 1]);
        assert_eq!(Fnv1a64::new().u64_le(value).get(), want);
        let mut hasher = Fnv1a64::new();
        hasher.write_u64(value);
        assert_eq!(hasher.finish(), want);
        let mut hasher = Fnv1a64::new();
        hasher.write_usize(0x0506_0708);
        assert_eq!(hasher.finish(), fnv1a_64(&[8, 7, 6, 5, 0, 0, 0, 0]));
        let mut hasher = Fnv1a64::new();
        hasher.write_i32(-1);
        assert_eq!(hasher.finish(), fnv1a_64(&[0xff; 4]));
    }

    #[test]
    fn formatted_text_hashes_as_its_bytes() {
        let mut hasher = Fnv1a64::new();
        write!(hasher, "{}{}", "foo", 42).unwrap();
        assert_eq!(hasher.get(), fnv1a_64(b"foo42"));
    }
}
