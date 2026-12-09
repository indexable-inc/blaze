//! OS CSPRNG (`blaze-sys`) and local PRNGs (`ChaCha12` + `Pcg32`) for `quinn-proto`.
//!
//! Replaces the external `rand` and `rand_pcg` crates so `quinn-proto` has zero
//! transitive dependency on `getrandom` or `libc`.

use std::{fmt, ops::Range};

/// Fill `dst` with cryptographically secure random bytes from the OS via `blaze-sys`.
#[inline]
pub(crate) fn fill_os_random(dst: &mut [u8]) {
    blaze_sys::fill_os_random(dst).expect("failed to read OS randomness via blaze-sys");
}

/// Draw a single cryptographically random `u64` from the OS via `blaze-sys`.
#[inline]
pub(crate) fn os_random_u64() -> u64 {
    let mut bytes = [0u8; 8];
    fill_os_random(&mut bytes);
    u64::from_le_bytes(bytes)
}

/// Minimal internal PRNG trait used across `quinn-proto` (and test `StepRng`).
pub(crate) trait Rng {
    fn next_u32(&mut self) -> u32;
    fn next_u64(&mut self) -> u64;
    fn fill_bytes(&mut self, dst: &mut [u8]);

    #[inline]
    fn next_u8(&mut self) -> u8 {
        self.next_u32() as u8
    }

    #[inline]
    fn next_u128(&mut self) -> u128 {
        let lo = u128::from(self.next_u64());
        let hi = u128::from(self.next_u64());
        lo | (hi << 64)
    }

    #[inline]
    fn next_bool(&mut self) -> bool {
        (self.next_u32() & 1) != 0
    }

    #[inline]
    fn gen_ratio(&mut self, numerator: u32, denominator: u32) -> bool {
        assert!(denominator != 0 && numerator <= denominator);
        if numerator == denominator {
            return true;
        }
        self.gen_range_u64(0..u64::from(denominator)) < u64::from(numerator)
    }

    #[cfg(test)]
    #[inline]
    fn gen_bool(&mut self, p: f64) -> bool {
        assert!((0.0..=1.0).contains(&p));
        if p == 1.0 {
            return true;
        }
        let scale = 1.0 / ((1u64 << 53) as f64);
        let sample = ((self.next_u64() >> 11) as f64) * scale;
        sample < p
    }

    #[inline]
    fn gen_range_u8(&mut self, range: Range<u8>) -> u8 {
        self.gen_range_u64(u64::from(range.start)..u64::from(range.end)) as u8
    }

    #[inline]
    fn gen_range_usize(&mut self, range: Range<usize>) -> usize {
        self.gen_range_u64(range.start as u64..range.end as u64) as usize
    }

    #[inline]
    fn gen_range_u64(&mut self, range: Range<u64>) -> u64 {
        assert!(range.start < range.end, "empty range");
        let span = range.end - range.start;
        if span == 1 {
            return range.start;
        }
        // `rem = 2^64 mod span`; discarding the top `rem` values leaves an exact multiple
        // of `span` starting at `0`, avoiding both modulo bias and slow starts on low-valued
        // deterministic test RNGs.
        let rem = span.wrapping_neg() % span;
        if rem == 0 {
            return range.start + (self.next_u64() % span);
        }
        let max_valid = u64::MAX - rem;
        loop {
            let x = self.next_u64();
            if x <= max_valid {
                return range.start + (x % span);
            }
        }
    }

    #[cfg(test)]
    #[inline]
    fn gen_range_f32(&mut self, range: Range<f32>) -> f32 {
        assert!(range.start < range.end, "empty range");
        let span = f64::from(range.end) - f64::from(range.start);
        loop {
            let unit = ((self.next_u32() >> 8) as f64) * (1.0 / ((1u32 << 24) as f64));
            let sample = (f64::from(range.start) + unit * span) as f32;
            if sample < range.end {
                return sample;
            }
        }
    }

    /// Fisher-Yates in-place shuffle.
    #[inline]
    fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = self.gen_range_usize(0..i + 1);
            slice.swap(i, j);
        }
    }
}

/// Cryptographically strong local PRNG (ChaCha12, matching `rand::rngs::StdRng`).
#[derive(Clone)]
pub(crate) struct LocalRng {
    key: [u32; 8],
    counter: u64,
    buf: [u32; 16],
    pos: usize,
}

impl fmt::Debug for LocalRng {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("LocalRng { .. }")
    }
}

impl LocalRng {
    /// Seed deterministically from a 32-byte key.
    pub(crate) fn from_seed(seed: [u8; 32]) -> Self {
        let mut key = [0u32; 8];
        for (slot, chunk) in key.iter_mut().zip(seed.chunks_exact(4)) {
            *slot = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        }
        Self {
            key,
            counter: 0,
            buf: [0u32; 16],
            pos: 16,
        }
    }

    /// Seed from the OS CSPRNG via `blaze-sys`.
    pub(crate) fn from_os() -> Self {
        let mut seed = [0u8; 32];
        fill_os_random(&mut seed);
        Self::from_seed(seed)
    }

    #[inline]
    fn quarter_round(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
        s[a] = s[a].wrapping_add(s[b]);
        s[d] = (s[d] ^ s[a]).rotate_left(16);
        s[c] = s[c].wrapping_add(s[d]);
        s[b] = (s[b] ^ s[c]).rotate_left(12);
        s[a] = s[a].wrapping_add(s[b]);
        s[d] = (s[d] ^ s[a]).rotate_left(8);
        s[c] = s[c].wrapping_add(s[d]);
        s[b] = (s[b] ^ s[c]).rotate_left(7);
    }

    fn refill(&mut self) {
        let initial: [u32; 16] = [
            0x6170_7865,
            0x3320_646e,
            0x7962_2d32,
            0x6b20_6574,
            self.key[0],
            self.key[1],
            self.key[2],
            self.key[3],
            self.key[4],
            self.key[5],
            self.key[6],
            self.key[7],
            self.counter as u32,
            (self.counter >> 32) as u32,
            0,
            0,
        ];
        self.counter = self.counter.wrapping_add(1);

        let mut x = initial;
        // 6 double-rounds = ChaCha12
        for _ in 0..6 {
            Self::quarter_round(&mut x, 0, 4, 8, 12);
            Self::quarter_round(&mut x, 1, 5, 9, 13);
            Self::quarter_round(&mut x, 2, 6, 10, 14);
            Self::quarter_round(&mut x, 3, 7, 11, 15);
            Self::quarter_round(&mut x, 0, 5, 10, 15);
            Self::quarter_round(&mut x, 1, 6, 11, 12);
            Self::quarter_round(&mut x, 2, 7, 8, 13);
            Self::quarter_round(&mut x, 3, 4, 9, 14);
        }
        for i in 0..16 {
            self.buf[i] = x[i].wrapping_add(initial[i]);
        }
        self.pos = 0;
    }
}

impl Rng for LocalRng {
    #[inline]
    fn next_u32(&mut self) -> u32 {
        if self.pos >= 16 {
            self.refill();
        }
        let word = self.buf[self.pos];
        self.pos += 1;
        word
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        let lo = u64::from(self.next_u32());
        let hi = u64::from(self.next_u32());
        lo | (hi << 32)
    }

    fn fill_bytes(&mut self, mut dst: &mut [u8]) {
        while dst.len() >= 4 {
            let (head, tail) = dst.split_at_mut(4);
            head.copy_from_slice(&self.next_u32().to_le_bytes());
            dst = tail;
        }
        if !dst.is_empty() {
            let bytes = self.next_u32().to_le_bytes();
            dst.copy_from_slice(&bytes[..dst.len()]);
        }
    }
}

/// Fast non-cryptographic PCG-XSH-RR-32 PRNG (replaces `rand_pcg::Pcg32`).
#[derive(Debug, Clone)]
pub(crate) struct Pcg32 {
    state: u64,
    inc: u64,
}

impl Pcg32 {
    const MUL: u64 = 6_364_136_223_846_793_005;

    pub(crate) fn new(state: u64, stream: u64) -> Self {
        let inc = (stream << 1) | 1;
        let mut rng = Self { state: 0, inc };
        rng.step();
        rng.state = rng.state.wrapping_add(state);
        rng.step();
        rng
    }

    pub(crate) fn from_seed(seed: [u8; 16]) -> Self {
        let state = u64::from_le_bytes([
            seed[0], seed[1], seed[2], seed[3], seed[4], seed[5], seed[6], seed[7],
        ]);
        // Match `rand_pcg::Pcg32::from_seed`: second 64-bit word is `increment | 1`.
        let inc = u64::from_le_bytes([
            seed[8], seed[9], seed[10], seed[11], seed[12], seed[13], seed[14], seed[15],
        ]) | 1;
        let mut rng = Self { state: 0, inc };
        rng.step();
        rng.state = rng.state.wrapping_add(state);
        rng.step();
        rng
    }

    pub(crate) fn from_os() -> Self {
        let mut seed = [0u8; 16];
        fill_os_random(&mut seed);
        Self::from_seed(seed)
    }

    #[inline]
    fn step(&mut self) {
        self.state = self.state.wrapping_mul(Self::MUL).wrapping_add(self.inc);
    }
}

impl Rng for Pcg32 {
    #[inline]
    fn next_u32(&mut self) -> u32 {
        let old = self.state;
        self.step();
        let xorshifted = (((old >> 18) ^ old) >> 27) as u32;
        let rot = (old >> 59) as u32;
        xorshifted.rotate_right(rot)
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        let lo = u64::from(self.next_u32());
        let hi = u64::from(self.next_u32());
        lo | (hi << 32)
    }

    fn fill_bytes(&mut self, mut dst: &mut [u8]) {
        while dst.len() >= 4 {
            let (head, tail) = dst.split_at_mut(4);
            head.copy_from_slice(&self.next_u32().to_le_bytes());
            dst = tail;
        }
        if !dst.is_empty() {
            let bytes = self.next_u32().to_le_bytes();
            dst.copy_from_slice(&bytes[..dst.len()]);
        }
    }
}
