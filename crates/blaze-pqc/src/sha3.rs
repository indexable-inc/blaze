//! FIPS 202 SHA-3 and SHAKE extensible-output functions over Keccak-f\[1600\].
//!
//! Pure `#![no_std]`, zero `unsafe`, zero heap allocation, zero panicking indexing, and zero
//! integer narrowing casts. Sponges and readers wipe their owned lanes on `Drop`.

use crate::ct::zeroize_u64;

/// Output length in bytes of SHA3-256 (256 bits).
pub const SHA3_256_LEN: usize = 32;

/// Output length in bytes of SHA3-512 (512 bits).
pub const SHA3_512_LEN: usize = 64;

const RATE_SHA3_256: usize = 136;
const RATE_SHA3_512: usize = 72;
const RATE_SHAKE128: usize = 168;
const RATE_SHAKE256: usize = 136;

const DS_SHA3: u8 = 0x06;
const DS_SHAKE: u8 = 0x1f;

/// FIPS 202 §3.2.5 round constants for Keccak-f\[1600\] (24 rounds).
const RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

/// Keccak-f\[1600\] permutation (FIPS 202 §3.3, 24 rounds), fully unrolled over 25 register lanes
/// with zero slice indexing or helper calls in the hot loop.
fn keccak_f1600(a: &mut [u64; 25]) {
    let [
        mut a0, mut a1, mut a2, mut a3, mut a4,
        mut a5, mut a6, mut a7, mut a8, mut a9,
        mut a10, mut a11, mut a12, mut a13, mut a14,
        mut a15, mut a16, mut a17, mut a18, mut a19,
        mut a20, mut a21, mut a22, mut a23, mut a24,
    ] = *a;

    for &rc in &RC {
        // Theta
        let c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
        let c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
        let c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
        let c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
        let c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;

        let d0 = c4 ^ c1.rotate_left(1);
        let d1 = c0 ^ c2.rotate_left(1);
        let d2 = c1 ^ c3.rotate_left(1);
        let d3 = c2 ^ c4.rotate_left(1);
        let d4 = c3 ^ c0.rotate_left(1);

        a0 ^= d0; a5 ^= d0; a10 ^= d0; a15 ^= d0; a20 ^= d0;
        a1 ^= d1; a6 ^= d1; a11 ^= d1; a16 ^= d1; a21 ^= d1;
        a2 ^= d2; a7 ^= d2; a12 ^= d2; a17 ^= d2; a22 ^= d2;
        a3 ^= d3; a8 ^= d3; a13 ^= d3; a18 ^= d3; a23 ^= d3;
        a4 ^= d4; a9 ^= d4; a14 ^= d4; a19 ^= d4; a24 ^= d4;

        // Rho + Pi (fully unrolled)
        let b0 = a0;
        let b10 = a1.rotate_left(1);
        let b20 = a2.rotate_left(62);
        let b5 = a3.rotate_left(28);
        let b15 = a4.rotate_left(27);
        let b16 = a5.rotate_left(36);
        let b1 = a6.rotate_left(44);
        let b11 = a7.rotate_left(6);
        let b21 = a8.rotate_left(55);
        let b6 = a9.rotate_left(20);
        let b7 = a10.rotate_left(3);
        let b17 = a11.rotate_left(10);
        let b2 = a12.rotate_left(43);
        let b12 = a13.rotate_left(25);
        let b22 = a14.rotate_left(39);
        let b23 = a15.rotate_left(41);
        let b8 = a16.rotate_left(45);
        let b18 = a17.rotate_left(15);
        let b3 = a18.rotate_left(21);
        let b13 = a19.rotate_left(8);
        let b14 = a20.rotate_left(18);
        let b24 = a21.rotate_left(2);
        let b9 = a22.rotate_left(61);
        let b19 = a23.rotate_left(56);
        let b4 = a24.rotate_left(14);

        // Chi + Iota
        a0 = b0 ^ ((!b1) & b2) ^ rc;
        a1 = b1 ^ ((!b2) & b3);
        a2 = b2 ^ ((!b3) & b4);
        a3 = b3 ^ ((!b4) & b0);
        a4 = b4 ^ ((!b0) & b1);

        a5 = b5 ^ ((!b6) & b7);
        a6 = b6 ^ ((!b7) & b8);
        a7 = b7 ^ ((!b8) & b9);
        a8 = b8 ^ ((!b9) & b5);
        a9 = b9 ^ ((!b5) & b6);

        a10 = b10 ^ ((!b11) & b12);
        a11 = b11 ^ ((!b12) & b13);
        a12 = b12 ^ ((!b13) & b14);
        a13 = b13 ^ ((!b14) & b10);
        a14 = b14 ^ ((!b10) & b11);

        a15 = b15 ^ ((!b16) & b17);
        a16 = b16 ^ ((!b17) & b18);
        a17 = b17 ^ ((!b18) & b19);
        a18 = b18 ^ ((!b19) & b15);
        a19 = b19 ^ ((!b15) & b16);

        a20 = b20 ^ ((!b21) & b22);
        a21 = b21 ^ ((!b22) & b23);
        a22 = b22 ^ ((!b23) & b24);
        a23 = b23 ^ ((!b24) & b20);
        a24 = b24 ^ ((!b20) & b21);
    }

    *a = [
        a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
        a20, a21, a22, a23, a24,
    ];
}

#[inline]
fn xor_byte_into_state(state: &mut [u64; 25], pos: usize, byte: u8) {
    let lane_idx = pos >> 3;
    let bit_shift = (pos & 7) << 3;
    if let Some(lane) = state.get_mut(lane_idx) {
        *lane ^= u64::from(byte) << bit_shift;
    }
}

#[derive(Clone, Default)]
struct Sponge<const RATE: usize> {
    state: [u64; 25],
    pos: usize,
}

impl<const RATE: usize> Drop for Sponge<RATE> {
    fn drop(&mut self) {
        zeroize_u64(&mut self.state);
    }
}

impl<const RATE: usize> Sponge<RATE> {
    const fn new() -> Self {
        Self { state: [0u64; 25], pos: 0 }
    }

    fn absorb(&mut self, mut data: &[u8]) {
        // Complete partial block if any.
        if self.pos > 0 {
            let need = RATE - self.pos;
            let take = need.min(data.len());
            let (head, tail) = data.split_at(take);
            for &b in head {
                xor_byte_into_state(&mut self.state, self.pos, b);
                self.pos += 1;
            }
            data = tail;
            if self.pos == RATE {
                keccak_f1600(&mut self.state);
                self.pos = 0;
            }
        }

        // Absorb full rate-sized blocks lane-by-lane.
        let mut blocks = data.chunks_exact(RATE);
        for block in &mut blocks {
            for (lane, chunk) in self.state.iter_mut().zip(block.chunks_exact(8)) {
                let bytes: [u8; 8] = chunk.try_into().unwrap_or([0u8; 8]);
                *lane ^= u64::from_le_bytes(bytes);
            }
            keccak_f1600(&mut self.state);
        }

        // Absorb trailing partial bytes.
        for &b in blocks.remainder() {
            xor_byte_into_state(&mut self.state, self.pos, b);
            self.pos += 1;
        }
    }

    fn finalize_into_reader(mut self, domain_sep: u8) -> XofReader {
        xor_byte_into_state(&mut self.state, self.pos, domain_sep);
        xor_byte_into_state(&mut self.state, RATE - 1, 0x80);
        keccak_f1600(&mut self.state);
        XofReader { state: self.state, rate: RATE, pos: 0 }
    }
}

/// Streaming reader for the arbitrary-length output of [`Shake128`] or [`Shake256`].
#[derive(Clone)]
pub struct XofReader {
    state: [u64; 25],
    rate: usize,
    pos: usize,
}

impl Drop for XofReader {
    fn drop(&mut self) {
        zeroize_u64(&mut self.state);
    }
}

impl XofReader {
    /// Squeeze `out.len()` bytes from the XOF into `out`.
    pub fn read(&mut self, mut out: &mut [u8]) {
        // Drain unaligned prefix bytes until aligned to block boundary or empty.
        if self.pos > 0 && !out.is_empty() {
            let take = self.rate.saturating_sub(self.pos).min(out.len());
            let (prefix, rest) = core::mem::take(&mut out).split_at_mut(take);
            for dst in prefix.iter_mut() {
                let lane = self.state.get(self.pos >> 3).copied().unwrap_or(0);
                let bytes = lane.to_le_bytes();
                *dst = bytes.get(self.pos & 7).copied().unwrap_or(0);
                self.pos += 1;
            }
            if self.pos == self.rate {
                keccak_f1600(&mut self.state);
                self.pos = 0;
            }
            out = rest;
        }

        // Squeeze full rate-sized blocks directly from lanes, then remaining tail bytes (< rate).
        let mut chunks = out.chunks_exact_mut(self.rate);
        for block in &mut chunks {
            for (lane, chunk) in self.state.iter().zip(block.chunks_exact_mut(8)) {
                chunk.copy_from_slice(&lane.to_le_bytes());
            }
            keccak_f1600(&mut self.state);
        }

        for dst in chunks.into_remainder().iter_mut() {
            let lane = self.state.get(self.pos >> 3).copied().unwrap_or(0);
            let bytes = lane.to_le_bytes();
            *dst = bytes.get(self.pos & 7).copied().unwrap_or(0);
            self.pos += 1;
        }
    }
}

/// Streaming SHA3-256 (rate 136 bytes).
#[derive(Clone, Default)]
pub struct Sha3_256 {
    sponge: Sponge<RATE_SHA3_256>,
}

impl Sha3_256 {
    /// Create a fresh state.
    #[must_use]
    pub const fn new() -> Self {
        Self { sponge: Sponge::new() }
    }

    /// Absorb `data` into the state.
    pub fn update(&mut self, data: &[u8]) {
        self.sponge.absorb(data);
    }

    /// Finalize and return the fixed-length SHA3 digest.
    #[must_use]
    pub fn finalize(self) -> [u8; SHA3_256_LEN] {
        let mut out = [0u8; SHA3_256_LEN];
        self.sponge.finalize_into_reader(DS_SHA3).read(&mut out);
        out
    }
}

/// One-shot FIPS 202 SHA3 digest of `data`.
#[must_use]
pub fn sha3_256(data: &[u8]) -> [u8; SHA3_256_LEN] {
    let mut h = Sha3_256::new();
    h.update(data);
    h.finalize()
}

/// Streaming SHA3-512 (rate 72 bytes).
#[derive(Clone, Default)]
pub struct Sha3_512 {
    sponge: Sponge<RATE_SHA3_512>,
}

impl Sha3_512 {
    /// Create a fresh state.
    #[must_use]
    pub const fn new() -> Self {
        Self { sponge: Sponge::new() }
    }

    /// Absorb `data` into the state.
    pub fn update(&mut self, data: &[u8]) {
        self.sponge.absorb(data);
    }

    /// Finalize and return the fixed-length SHA3 digest.
    #[must_use]
    pub fn finalize(self) -> [u8; SHA3_512_LEN] {
        let mut out = [0u8; SHA3_512_LEN];
        self.sponge.finalize_into_reader(DS_SHA3).read(&mut out);
        out
    }
}

/// One-shot FIPS 202 SHA3 digest of `data`.
#[must_use]
pub fn sha3_512(data: &[u8]) -> [u8; SHA3_512_LEN] {
    let mut h = Sha3_512::new();
    h.update(data);
    h.finalize()
}

/// Streaming SHAKE128 (rate 168 bytes).
#[derive(Clone, Default)]
pub struct Shake128 {
    sponge: Sponge<RATE_SHAKE128>,
}

impl Shake128 {
    /// Create a fresh state.
    #[must_use]
    pub const fn new() -> Self {
        Self { sponge: Sponge::new() }
    }

    /// Absorb `data` into the state.
    pub fn update(&mut self, data: &[u8]) {
        self.sponge.absorb(data);
    }

    /// Finalize absorption and return a streaming [`XofReader`].
    #[must_use]
    pub fn finalize_xof(self) -> XofReader {
        self.sponge.finalize_into_reader(DS_SHAKE)
    }
}

/// One-shot FIPS 202 SHAKE squeezing `out.len()` bytes into `out`.
pub fn shake128(data: &[u8], out: &mut [u8]) {
    let mut x = Shake128::new();
    x.update(data);
    x.finalize_xof().read(out);
}

/// Streaming SHAKE256 (rate 136 bytes).
#[derive(Clone, Default)]
pub struct Shake256 {
    sponge: Sponge<RATE_SHAKE256>,
}

impl Shake256 {
    /// Create a fresh state.
    #[must_use]
    pub const fn new() -> Self {
        Self { sponge: Sponge::new() }
    }

    /// Absorb `data` into the state.
    pub fn update(&mut self, data: &[u8]) {
        self.sponge.absorb(data);
    }

    /// Finalize absorption and return a streaming [`XofReader`].
    #[must_use]
    pub fn finalize_xof(self) -> XofReader {
        self.sponge.finalize_into_reader(DS_SHAKE)
    }
}

/// One-shot FIPS 202 SHAKE squeezing `out.len()` bytes into `out`.
pub fn shake256(data: &[u8], out: &mut [u8]) {
    let mut x = Shake256::new();
    x.update(data);
    x.finalize_xof().read(out);
}

/// Squeeze SHAKE256 over the concatenated parts, without inserting separators.
pub(crate) fn shake256_parts<const N: usize>(parts: &[&[u8]]) -> [u8; N] {
    let mut xof = Shake256::new();
    for &part in parts {
        xof.update(part);
    }
    let mut out = [0u8; N];
    xof.finalize_xof().read(&mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::{
        Sha3_256, Sha3_512, Shake128, Shake256, XofReader, sha3_256, sha3_512, shake128, shake256,
    };
    use crate::decode_hex;

    #[test]
    fn absorbing_and_squeezing_states_require_drop() {
        use core::mem::needs_drop;

        assert!(needs_drop::<Sha3_256>());
        assert!(needs_drop::<Sha3_512>());
        assert!(needs_drop::<Shake128>());
        assert!(needs_drop::<Shake256>());
        assert!(needs_drop::<XofReader>());
    }

    #[test]
    fn fips202_sha3_256_kats() {
        // Empty string
        assert_eq!(
            sha3_256(b""),
            decode_hex::<32>(
                b"a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"
            )
        );
        // "abc"
        assert_eq!(
            sha3_256(b"abc"),
            decode_hex::<32>(
                b"3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"
            )
        );
        // Multi-block (200 x 'A', > 136-byte rate)
        let multi = [b'A'; 200];
        let expected = decode_hex::<32>(
            b"bc580b4295f7e83e85f5ec16fd04e69adae484a7e0ae9108e7b6b2bef6a25998",
        );
        assert_eq!(sha3_256(&multi), expected);

        // Chunked streaming matches one-shot across every boundary.
        let mut h = Sha3_256::new();
        h.update(&multi[..17]);
        h.update(&multi[17..136]);
        h.update(&multi[136..137]);
        h.update(&multi[137..]);
        assert_eq!(h.finalize(), expected);
    }

    #[test]
    fn fips202_sha3_512_kats() {
        assert_eq!(
            sha3_512(b""),
            decode_hex::<64>(
                b"a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6\
                  15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26"
            )
        );
        assert_eq!(
            sha3_512(b"abc"),
            decode_hex::<64>(
                b"b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e\
                  10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0"
            )
        );
        let multi = [b'A'; 200];
        let expected = decode_hex::<64>(
            b"2f1a4e749b55d1e233e69bdb494d00f5a261158aad4b559d65e994dbb1d40fb0\
              a7ac374a1f06e04bc2bd69e0eb1033ac8b6534415ee73b207006f75e492d7bcd",
        );
        assert_eq!(sha3_512(&multi), expected);

        let mut h = Sha3_512::new();
        for chunk in multi.chunks(13) {
            h.update(chunk);
        }
        assert_eq!(h.finalize(), expected);
    }

    #[test]
    fn fips202_shake128_and_shake256_kats() {
        let mut out32 = [0u8; 32];
        shake128(b"", &mut out32);
        assert_eq!(
            out32,
            decode_hex::<32>(
                b"7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26"
            )
        );
        shake128(b"abc", &mut out32);
        assert_eq!(
            out32,
            decode_hex::<32>(
                b"5881092dd818bf5cf8a3ddb793fbcba74097d5c526a6d35f97b83351940f2cc8"
            )
        );
        let multi = [b'A'; 200];
        shake128(&multi, &mut out32);
        assert_eq!(
            out32,
            decode_hex::<32>(
                b"bad8fcc64b876648dbb40365070e621e3d0d4fbf600c538243d1eefec5dbe800"
            )
        );

        let mut out64 = [0u8; 64];
        shake256(b"", &mut out64);
        assert_eq!(
            out64,
            decode_hex::<64>(
                b"46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd\
                  75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be"
            )
        );
        shake256(b"abc", &mut out64);
        assert_eq!(
            out64,
            decode_hex::<64>(
                b"483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739\
                  d5a15bef186a5386c75744c0527e1faa9f8726e462a12a4feb06bd8801e751e4"
            )
        );
        shake256(&multi, &mut out64);
        let expected_shake256_multi = decode_hex::<64>(
            b"2437f0973b903132989b148bffe1a7c98a6dd37194b3345d4b08fb0521124501\
              c568fd10c928f3151eefa337269ce10ef0720c2be7022dea430b33bf1bff6d8f",
        );
        assert_eq!(out64, expected_shake256_multi);

        // Multi-block XOF squeeze (400 bytes) in tiny reads must match one-shot read.
        let mut oneshot = [0u8; 400];
        shake128(&multi, &mut oneshot);
        let mut x = Shake128::new();
        x.update(&multi[..53]);
        x.update(&multi[53..]);
        let mut reader = x.finalize_xof();
        let mut streamed = [0u8; 400];
        for chunk in streamed.chunks_mut(19) {
            reader.read(chunk);
        }
        assert_eq!(oneshot, streamed);
    }
}
