//! SHA-1 (FIPS 180-4) and HMAC-SHA-1 (RFC 2104), portable. **A name, never trust.** SHA-1 is
//! broken for collisions (SHAttered, 2017): it is here because formats blaze speaks name things
//! by it, and for nothing else:
//!
//! - git's object ids and a pack's trailer (blaze-git-fetch, blaze-git, bgit): an id names an
//!   object the way git does and checks a pack was not corrupted in transit. What makes a
//!   fetched git dependency trusted is the commit id the lock file pins, fetched over TLS from
//!   the named host;
//! - RFC 6455's `Sec-WebSocket-Accept` (bstd's `ws`, blaze-launch-rt's viewer);
//! - RFC 4226 HOTP and RFC 6238 TOTP's default HMAC (bstd's `otp`), where HMAC-SHA-1 is still
//!   sound (HMAC does not rest on collision resistance).
//!
//! blaze's own records are keyed by BLAKE3 and SHA-256 (blaze-hash's `Blake3`, blaze-sha256).
//!
//! The shape is blaze-sha256's: [`digest`] in one shot, [`Sha1`] in parts (at most one block
//! held inline, never allocating), [`HmacSha1`] and [`hmac`]. The compression is the 16-word
//! rolling schedule (FIPS 180-4 section 6.1.3), moved from blaze-git-fetch's copy, the fastest
//! of the four the tree had.

#![no_std]
#![forbid(unsafe_code)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core, blaze::std_use, blaze::implicit_allocator, blaze::process_static)]

// The tests' growable buffers and `format!`.
#[cfg(test)]
extern crate std;

/// The bytes of a SHA-1 digest.
pub const DIGEST_LEN: usize = 20;

/// The bytes of a SHA-1 block, which HMAC pads its key to.
pub const BLOCK_LEN: usize = 64;

const INITIAL: [u32; 5] = [0x6745_2301, 0xefcd_ab89, 0x98ba_dcfe, 0x1032_5476, 0xc3d2_e1f0];

fn wipe<T: Copy + Default, const N: usize>(buffer: &mut [T; N]) {
    buffer.fill(T::default());
    core::hint::black_box(&*buffer);
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// The SHA-1 of `bytes`. Whole blocks are compressed in place, never copied.
#[must_use]
pub fn digest(bytes: &[u8]) -> [u8; DIGEST_LEN] {
    let mut hasher = Sha1::new();
    hasher.update(bytes);
    hasher.finish()
}

/// A SHA-1 of bytes given in parts: the same as [`digest`] of them joined. Holds at most one
/// block, inline: it never allocates.
#[derive(Clone)]
pub struct Sha1 {
    state: [u32; 5],
    pending: [u8; BLOCK_LEN],
    pending_len: usize,
    len: u64,
}

impl Default for Sha1 {
    fn default() -> Sha1 {
        Sha1::new()
    }
}

impl Sha1 {
    fn clear(&mut self) {
        wipe(&mut self.state);
        wipe(&mut self.pending);
        self.pending_len = 0;
        self.len = 0;
        core::hint::black_box(&*self);
    }

    #[must_use]
    pub const fn new() -> Sha1 {
        Sha1 { state: INITIAL, pending: [0; BLOCK_LEN], pending_len: 0, len: 0 }
    }

    /// Panics before changing the state if the total bit count would exceed `u64::MAX`.
    pub fn update(&mut self, mut bytes: &[u8]) -> &mut Sha1 {
        let added = bytes.len() as u64;
        assert!(added <= u64::MAX / 8 - self.len, "SHA-1 message too long");
        self.len += added;
        if self.pending_len > 0 {
            let take = (BLOCK_LEN - self.pending_len).min(bytes.len());
            self.pending[self.pending_len..self.pending_len + take].copy_from_slice(&bytes[..take]);
            self.pending_len += take;
            bytes = &bytes[take..];
            if self.pending_len < BLOCK_LEN {
                return self;
            }
            compress(&mut self.state, &self.pending);
            self.pending_len = 0;
        }
        let blocks = bytes.chunks_exact(BLOCK_LEN);
        let rest = blocks.remainder();
        for block in blocks {
            compress(&mut self.state, block);
        }
        self.pending[..rest.len()].copy_from_slice(rest);
        self.pending_len = rest.len();
        self
    }

    /// The digest of everything given so far; the value may take more after it.
    #[must_use]
    pub fn finish(&self) -> [u8; DIGEST_LEN] {
        let mut state = self.state;
        // The rest, the bit 1, zeros and the length in bits, in one or two blocks.
        let rest = &self.pending[..self.pending_len];
        let mut tail = [0u8; 2 * BLOCK_LEN];
        tail[..rest.len()].copy_from_slice(rest);
        tail[rest.len()] = 0x80;
        let len = if rest.len() < BLOCK_LEN - 8 { BLOCK_LEN } else { 2 * BLOCK_LEN };
        tail[len - 8..len].copy_from_slice(&(self.len * 8).to_be_bytes());
        for block in tail[..len].chunks_exact(BLOCK_LEN) {
            compress(&mut state, block);
        }
        let mut out = [0u8; DIGEST_LEN];
        for (word, at) in state.iter().zip(out.chunks_exact_mut(4)) {
            at.copy_from_slice(&word.to_be_bytes());
        }
        wipe(&mut state);
        wipe(&mut tail);
        out
    }
}

/// HMAC-SHA-1 (RFC 2104) of a message given in parts. A key longer than SHA-1's block (64
/// bytes) is hashed first, a shorter one padded with zeros.
///
/// Best-effort erasure uses `black_box` and `compiler_fence` on owned state and
/// temporary pads. Compiler copies and registers may retain secrets.
/// The caller retains responsibility for the original key.
#[derive(Clone)]
pub struct HmacSha1 {
    inner: Sha1,
    outer: Sha1,
}

impl Drop for HmacSha1 {
    fn drop(&mut self) {
        self.inner.clear();
        self.outer.clear();
    }
}

impl HmacSha1 {
    #[must_use]
    pub fn new(key: &[u8]) -> HmacSha1 {
        let mut block = [0u8; BLOCK_LEN];
        if key.len() > BLOCK_LEN {
            let mut long_key = Sha1::new();
            let mut reduced = long_key.update(key).finish();
            long_key.clear();
            block[..DIGEST_LEN].copy_from_slice(&reduced);
            wipe(&mut reduced);
        } else {
            block[..key.len()].copy_from_slice(key);
        }
        for byte in &mut block {
            *byte ^= 0x36;
        }
        let mut inner = Sha1::new();
        inner.update(&block);
        // Convert the inner pad to the outer pad in the same buffer.
        for byte in &mut block {
            *byte ^= 0x36 ^ 0x5c;
        }
        let mut outer = Sha1::new();
        outer.update(&block);
        wipe(&mut block);
        HmacSha1 { inner, outer }
    }

    pub fn update(&mut self, bytes: &[u8]) -> &mut HmacSha1 {
        self.inner.update(bytes);
        self
    }

    /// The tag of everything given so far; the value may take more after it.
    #[must_use]
    pub fn finish(&self) -> [u8; DIGEST_LEN] {
        let mut outer = self.outer.clone(); // clone: 100 bytes of hasher state, so `finish` borrows
        let mut inner_tag = self.inner.finish();
        outer.update(&inner_tag);
        wipe(&mut inner_tag);
        let tag = outer.finish();
        outer.clear();
        tag
    }
}

/// The HMAC-SHA-1 of `message` under `key`.
#[must_use]
pub fn hmac(key: &[u8], message: &[u8]) -> [u8; DIGEST_LEN] {
    let mut mac = HmacSha1::new(key);
    mac.update(message);
    mac.finish()
}

/// One 64-byte block into `state`, the message schedule kept as 16 words rolled in place.
#[inline]
fn compress(state: &mut [u32; 5], block: &[u8]) {
    let mut w = [0u32; 16];
    for (slot, chunk) in w.iter_mut().zip(block.chunks_exact(4)) {
        *slot = u32::from_be_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
    }

    let [mut a, mut b, mut c, mut d, mut e] = *state;

    macro_rules! expand {
        ($i:expr) => {{
            let x = w[($i + 13) & 15] ^ w[($i + 8) & 15] ^ w[($i + 2) & 15] ^ w[$i & 15];
            let v = x.rotate_left(1);
            w[$i & 15] = v;
            v
        }};
    }

    macro_rules! step {
        ($f:expr, $k:expr, $wi:expr) => {{
            let t = a.rotate_left(5).wrapping_add($f).wrapping_add(e).wrapping_add($k).wrapping_add($wi);
            e = d;
            d = c;
            c = b.rotate_left(30);
            b = a;
            a = t;
        }};
    }

    // Rounds 0..20: Ch(b, c, d) = (b & c) | (!b & d), written d ^ (b & (c ^ d)).
    for i in 0..16 {
        step!(d ^ (b & (c ^ d)), 0x5a82_7999, w[i]);
    }
    for i in 16..20 {
        let wi = expand!(i);
        step!(d ^ (b & (c ^ d)), 0x5a82_7999, wi);
    }
    // Rounds 20..40: Parity.
    for i in 20..40 {
        let wi = expand!(i);
        step!(b ^ c ^ d, 0x6ed9_eba1, wi);
    }
    // Rounds 40..60: Maj(b, c, d), written (b & c) | (d & (b | c)).
    for i in 40..60 {
        let wi = expand!(i);
        step!((b & c) | (d & (b | c)), 0x8f1b_bcdc, wi);
    }
    // Rounds 60..80: Parity.
    for i in 60..80 {
        let wi = expand!(i);
        step!(b ^ c ^ d, 0xca62_c1d6, wi);
    }

    state[0] = state[0].wrapping_add(a);
    state[1] = state[1].wrapping_add(b);
    state[2] = state[2].wrapping_add(c);
    state[3] = state[3].wrapping_add(d);
    state[4] = state[4].wrapping_add(e);
    wipe(&mut w);
}

#[cfg(test)]
mod tests;
