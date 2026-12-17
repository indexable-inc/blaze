//! SipHash-1-3 (Aumasson and Bernstein, 2012; the variant std's maps use) of a byte string
//! under a 128-bit key: the hash for a table whose keys an attacker may pick (identifiers,
//! literals, a stored tree's text), where a fixed hash lets them pick many keys with one hash
//! and turn every insert into a walk of one chain (HashDoS).
//!
//! The other hashers of this crate have fixed seeds so that a run is reproducible, and every
//! step of a multiply-rotate hash such as `blaze_phf::name_hash` inverts, so full 64-bit
//! collisions of it cost a few thousand tries each. SipHash is a keyed PRF: without the key a
//! hash says nothing about another's, and a key drawn at random ([`SipKey::random`]) is never
//! shown. Where a table is persisted its key must be a pure function of its content (AGENTS.md
//! rule 25): derive it from the values with BLAKE3, so the keys can't be picked before the key
//! is known.
//!
//! The algorithm is fixed here, never std's (whose `DefaultHasher` may change), so a key and
//! bytes give the same hash in every build: an image's index may be laid out by it. Pinned by
//! std's own SipHash (2-4, and 1-3 behind `hashmap_internals`) and the reference vectors in
//! this crate's tests.
//!
//! A value that is not a byte string (a type's kind, a path of names, a debugger's type) is
//! keyed through its `Hash` by [`SipHasher`] ([`SipKey::hash_one`], or a table's
//! `BuildHasher`): the same SipHash-1-3 of the bytes its `Hash` writes, one after another,
//! integers little-endian at a fixed width. A table in a `static` takes its key from a
//! [`LazyKey`], drawn the first time it is used.
//!
//! Cost: one round of four adds, rotates and xors for every 8 bytes, then 4 rounds: about
//! 15 ns for a 16-byte name, where foldhash's fixed hasher takes 3.

use core::hash::{BuildHasher, Hash, Hasher};

use blaze_swiss::sync::Once;

/// [`LazyKey::get_or`]: a lazy key filled from a key its caller drew.
mod drawn;

// SAFETY: libc declares getentropy(void *, size_t) returning int under the C ABI.
// The caller supplies writable storage for at most 256 bytes.
#[cfg(not(windows))]
unsafe extern "C" {
    fn getentropy(buf: *mut u8, len: usize) -> i32;
}

// SAFETY: bcryptprimitives.dll exports ProcessPrng(PBYTE, SIZE_T) returning
// a 32-bit BOOL with the Windows system calling convention.
#[cfg(windows)]
#[link(name = "bcryptprimitives", kind = "raw-dylib")]
unsafe extern "system" {
    fn ProcessPrng(pbdata: *mut u8, cbdata: usize) -> i32;
}

/// A SipHash key: what [`SipKey::hash`] is keyed by.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SipKey {
    k0: u64,
    k1: u64,
}

impl SipKey {
    pub const fn new(k0: u64, k1: u64) -> SipKey {
        SipKey { k0, k1 }
    }

    /// A key from the operating system's randomness, unknown outside this process: for a
    /// table nothing persists the layout of. Sixteen bytes of libc's `getentropy` (the
    /// kernel's `getrandom` on Linux, `getentropy` on macOS, `random_get` on WASI), drawn
    /// afresh for each key, so no two calls give related keys. A refusal is a panic naming it
    /// (rule no-fallback): there is no weaker source to fall back to.
    ///
    /// Ambient (rule 75, nothing-ambient): it reads the operating system from inside a library
    /// call, so no simulation repeats a table keyed by it. The capability form is bstd's
    /// `Io::sip_key` (one `Effect::Random` through the world's driver), its key handed to the
    /// table's maker. Deleted by batch P4-random once its callers take a key from their maker.
    ///
    /// Deprecated: take the key from bstd's `Io::sip_key` and hand it to [`SipKey::new`] (or
    /// [`LazyKey::get_or`]). Callers: intern/src/table.rs:48, and through [`LazyKey::get`]
    /// intern/src/intern.rs:62 and intern/src/intern_slice.rs:60.
    pub fn random() -> SipKey {
        let mut bytes = [0_u8; 16];
        #[cfg(not(windows))]
        {
            // SAFETY: `bytes` is 16 writable bytes, within `getentropy`'s limit of 256, and it
            // writes no more than `len`.
            let refused = unsafe { getentropy(bytes.as_mut_ptr(), bytes.len()) };
            assert!(refused == 0, "getentropy refused 16 bytes for a SipHash key ({refused})");
        }
        #[cfg(windows)]
        {
            // SAFETY: `bytes` is 16 writable bytes; `ProcessPrng` writes at most `cbdata` bytes
            // and retains no pointer past the call.
            let ok = unsafe { ProcessPrng(bytes.as_mut_ptr(), bytes.len()) };
            assert!(ok != 0, "ProcessPrng refused 16 bytes for a SipHash key ({ok})");
        }
        let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = bytes;
        SipKey::new(
            u64::from_le_bytes([a, b, c, d, e, f, g, h]),
            u64::from_le_bytes([i, j, k, l, m, n, o, p]),
        )
    }

    /// The key's two words, for a format that stores it.
    pub const fn words(self) -> [u64; 2] {
        [self.k0, self.k1]
    }

    /// SipHash-1-3 of `bytes` under this key.
    #[inline]
    pub fn hash(self, bytes: &[u8]) -> u64 {
        sip::<1, 3>(self, bytes)
    }

    /// A [`SipHasher`] under this key, with nothing written.
    #[inline]
    pub fn hasher(self) -> SipHasher {
        SipHasher { v: init(self), tail: 0, ntail: 0, length: 0 }
    }

    /// SipHash-1-3 under this key of the bytes `value`'s `Hash` writes.
    #[inline]
    pub fn hash_one<T: Hash + ?Sized>(self, value: &T) -> u64 {
        let mut hasher = self.hasher();
        value.hash(&mut hasher);
        hasher.finish()
    }
}

/// A table keyed by a [`SipKey`] hashes each value with its [`SipHasher`].
impl BuildHasher for SipKey {
    type Hasher = SipHasher;

    #[inline]
    fn build_hasher(&self) -> SipHasher {
        self.hasher()
    }
}

/// A table's [`SipKey`], drawn by [`SipKey::random`] the first time it is asked for, then the
/// same for the table's life: what a table that lives in a `static`, made by a `const fn`
/// before any code runs, is keyed by. Asking is one acquire load once the key is drawn.
#[derive(Default)]
pub struct LazyKey(Once<SipKey>);

impl LazyKey {
    pub const fn new() -> LazyKey {
        LazyKey(Once::new())
    }

    /// The key, drawn now if this is the first ask.
    ///
    /// Ambient: draws by [`SipKey::random`] inside the ask. The capability form is
    /// [`LazyKey::get_or`] with the caller's draw. Deleted by batch P4-lazy once its callers
    /// have moved.
    #[inline]
    pub fn get(&self) -> SipKey {
        self.get_or(SipKey::random)
    }
}

/// SipHash-1-3, under one key, of every byte written to it so far: [`SipKey::hash`] of the
/// bytes of every `write` one after another, each integer written as its little-endian bytes
/// at its own width (`usize` and `isize` as 64 bits, so a hash is the same on every target).
/// [`Hasher::finish`] reads without consuming, so one pass over a path can hash each of its
/// prefixes.
#[derive(Clone, Debug)]
pub struct SipHasher {
    v: [u64; 4],
    /// The bytes written since the last full word, little-endian in the low `ntail` bytes.
    tail: u64,
    ntail: usize,
    /// Every byte written; its low byte goes into the last word.
    length: usize,
}

impl SipHasher {
    /// Writes the low `size` bytes (1 to 8) of `word`, whose other bytes are 0.
    #[inline(always)]
    fn short_write(&mut self, word: u64, size: usize) {
        debug_assert!((1..=8).contains(&size) && (size == 8 || word >> (8 * size) == 0));
        self.length = self.length.wrapping_add(size);
        self.tail |= word << (8 * self.ntail);
        let needed = 8 - self.ntail;
        if size < needed {
            self.ntail += size;
            return;
        }
        compress::<1>(&mut self.v, self.tail);
        self.ntail = size - needed;
        self.tail = if needed < 8 { word >> (8 * needed) } else { 0 };
    }
}

impl Hasher for SipHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        self.length = self.length.wrapping_add(bytes.len());
        let mut rest = bytes;
        if self.ntail != 0 {
            let fill = (8 - self.ntail).min(rest.len());
            let (prefix, suffix) = rest.split_at(fill);
            self.tail |= load(prefix) << (8 * self.ntail);
            if self.ntail + fill < 8 {
                self.ntail += fill;
                return;
            }
            compress::<1>(&mut self.v, self.tail);
            rest = suffix;
        }
        while let Some((chunk, tail)) = crate::fold::take_block::<8>(rest) {
            compress::<1>(&mut self.v, u64::from_le_bytes(chunk));
            rest = tail;
        }
        self.tail = load(rest);
        self.ntail = rest.len();
    }

    #[inline]
    fn finish(&self) -> u64 {
        finish::<1, 3>(self.v, (crate::word64(self.length) << 56) | self.tail)
    }

    #[inline]
    fn write_u8(&mut self, it: u8) {
        self.short_write(u64::from(it), 1);
    }

    #[inline]
    fn write_u16(&mut self, it: u16) {
        self.short_write(u64::from(it), 2);
    }

    #[inline]
    fn write_u32(&mut self, it: u32) {
        self.short_write(u64::from(it), 4);
    }

    #[inline]
    fn write_u64(&mut self, it: u64) {
        self.short_write(it, 8);
    }

    #[inline]
    fn write_u128(&mut self, it: u128) {
        let (lo, hi) = crate::fold::halves(it);
        self.short_write(lo, 8);
        self.short_write(hi, 8);
    }

    #[inline]
    fn write_usize(&mut self, it: usize) {
        self.short_write(crate::word64(it), 8);
    }

    #[inline]
    fn write_i8(&mut self, it: i8) {
        self.write_u8(u8::from_ne_bytes(it.to_ne_bytes()));
    }

    #[inline]
    fn write_i16(&mut self, it: i16) {
        self.write_u16(u16::from_ne_bytes(it.to_ne_bytes()));
    }

    #[inline]
    fn write_i32(&mut self, it: i32) {
        self.write_u32(u32::from_ne_bytes(it.to_ne_bytes()));
    }

    #[inline]
    fn write_i64(&mut self, it: i64) {
        self.write_u64(u64::from_ne_bytes(it.to_ne_bytes()));
    }

    #[inline]
    fn write_i128(&mut self, it: i128) {
        self.write_u128(u128::from_ne_bytes(it.to_ne_bytes()));
    }

    #[inline]
    fn write_isize(&mut self, it: isize) {
        #[cfg(target_pointer_width = "64")]
        self.write_i64(i64::from_ne_bytes(it.to_ne_bytes()));
        #[cfg(target_pointer_width = "32")]
        self.write_i64(i64::from(i32::from_ne_bytes(it.to_ne_bytes())));
    }
}

/// Up to 8 bytes as the low bytes of a little-endian word.
#[inline(always)]
fn load(bytes: &[u8]) -> u64 {
    debug_assert!(bytes.len() <= 8);
    let mut word = [0; 8];
    for (slot, byte) in word.iter_mut().zip(bytes) {
        *slot = *byte;
    }
    u64::from_le_bytes(word)
}

#[inline(always)]
fn round(v: &mut [u64; 4]) {
    let [a, b, c, d] = v;
    *a = a.wrapping_add(*b);
    *b = b.rotate_left(13) ^ *a;
    *a = a.rotate_left(32);
    *c = c.wrapping_add(*d);
    *d = d.rotate_left(16) ^ *c;
    *a = a.wrapping_add(*d);
    *d = d.rotate_left(21) ^ *a;
    *c = c.wrapping_add(*b);
    *b = b.rotate_left(17) ^ *c;
    *c = c.rotate_left(32);
}

/// The state SipHash starts from under `key`.
#[inline(always)]
fn init(key: SipKey) -> [u64; 4] {
    [
        key.k0 ^ 0x736f_6d65_7073_6575,
        key.k1 ^ 0x646f_7261_6e64_6f6d,
        key.k0 ^ 0x6c79_6765_6e65_7261,
        key.k1 ^ 0x7465_6462_7974_6573,
    ]
}

/// Takes in one word: `C` rounds.
#[inline(always)]
fn compress<const C: usize>(v: &mut [u64; 4], m: u64) {
    let [.., last] = v;
    *last ^= m;
    (0..C).for_each(|_| round(v));
    let [first, ..] = v;
    *first ^= m;
}

/// Takes in the last word (the bytes left, little-endian, and the length's low byte on top)
/// with `C` rounds, then `D` rounds.
#[inline(always)]
fn finish<const C: usize, const D: usize>(mut v: [u64; 4], last: u64) -> u64 {
    compress::<C>(&mut v, last);
    let [_, _, third, _] = &mut v;
    *third ^= 0xff;
    (0..D).for_each(|_| round(&mut v));
    let [a, b, c, d] = v;
    a ^ b ^ c ^ d
}

/// SipHash-`C`-`D`: `C` rounds a word, `D` to finish.
#[inline]
pub(crate) fn sip<const C: usize, const D: usize>(key: SipKey, bytes: &[u8]) -> u64 {
    let mut v = init(key);
    let mut rest = bytes;
    while let Some((chunk, tail)) = crate::fold::take_block::<8>(rest) {
        compress::<C>(&mut v, u64::from_le_bytes(chunk));
        rest = tail;
    }
    finish::<C, D>(v, (crate::word64(bytes.len()) << 56) | load(rest))
}
