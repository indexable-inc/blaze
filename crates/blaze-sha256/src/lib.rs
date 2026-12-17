//! SHA-256 (FIPS 180-4), with the processor's SHA-256 instructions where it has them (SHA-NI on
//! x86-64, the ARMv8 SHA-256 instructions on aarch64) and a portable compression where it has
//! neither. Every path computes the same function, checked against each other in the tests:
//! which one runs is dispatch, not a fallback.
//!
//! What hashes with it: the pages a Mach-O code signature covers (tens of megabytes of a large
//! debug build, on every link and splice), and two build scripts (`blaze-engine`'s hash of the
//! workspace's sources, `blaze-cargo`'s name of the sandbox library). It has no dependencies so
//! that those build scripts take it without `sha2`, whose `cpufeatures` needs `libc` on Apple's
//! aarch64 and a build dependency is built for the machine that builds.
//!
//! Which compression runs is decided as the crate compiles, by the target's features: the
//! instructions where the build enables them for every CPU it runs on (`target_feature =
//! "sha2"` with NEON on little-endian aarch64, which Apple's targets enable; `sha`, `ssse3`
//! and `sse4.1` with SSE2 on x86-64),
//! the portable one elsewhere. Nothing is detected at run time: D170 puts CPU feature detection
//! in blaze-sys, which has no such call yet, and this crate is a `no_std` core. Until it has
//! one, a build for a generic aarch64 Linux or x86-64 target hashes with the portable code
//! (wave-1124-sansio, W1 group a's report says what that costs).

#![no_std]
#![deny(unsafe_code)]
#![cfg_attr(
    any(
        miri,
        not(any(
            all(target_arch = "aarch64", target_endian = "little", target_feature = "neon", any(test, target_feature = "sha2")),
            all(
                target_arch = "x86_64", target_feature = "sse2",
                any(test, all(target_feature = "sha", target_feature = "ssse3", target_feature = "sse4.1"))
            )
        ))
    ),
    forbid(unsafe_code)
)]
// `#![blaze::trust]` below names blaze's tool; inert under rustc.
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core, blaze::std_use, blaze::implicit_allocator, blaze::process_static)]
#![blaze::trust(
    unsafe,
    reason = "the processor's SHA-256 instructions (ARMv8 SHA-256, x86-64 SHA-NI) are `unsafe` intrinsics: each compression runs only where the build enables the feature for every CPU it runs on (or, in the tests, after std detected it), over loads and stores of whole 16-byte blocks in bounds"
)]

// The tests' growable buffers, `format!`, run-time feature detection and counting allocator.
#[cfg(test)]
extern crate std;

/// Whether the build enables the ARMv8 SHA-256 instructions for every CPU it runs on.
const AARCH64_SHA2: bool = cfg!(all(
    not(miri),
    target_arch = "aarch64",
    target_endian = "little",
    target_feature = "neon",
    target_feature = "sha2"
));

/// Whether the build enables SHA-NI, SSSE3 and SSE4.1 for every CPU it runs on.
const X86_SHA_NI: bool = cfg!(all(
    not(miri),
    target_arch = "x86_64",
    target_feature = "sse2",
    target_feature = "sha",
    target_feature = "ssse3",
    target_feature = "sse4.1"
));

const INITIAL: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

fn wipe<T: Copy + Default, const N: usize>(buffer: &mut [T; N]) {
    buffer.fill(T::default());
    core::hint::black_box(&*buffer);
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// The SHA-256 of `bytes`. Whole blocks are compressed in place, never copied.
pub fn digest(bytes: &[u8]) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    hasher.finish()
}

/// Whether this build hashes with the processor's SHA-256 instructions, so that pages hash on
/// one thread about as fast as memory feeds them (a few GB/s) and splitting them over threads
/// gains little. Decided as the crate compiles (the crate's doc says why).
pub fn fast() -> bool {
    AARCH64_SHA2 || X86_SHA_NI
}

/// A SHA-256 of bytes given in parts: the same as [`digest`] of them joined. Holds at most one
/// block, inline: it never allocates.
#[derive(Clone)]
pub struct Sha256 {
    state: [u32; 8],
    pending: [u8; 64],
    pending_len: usize,
    len: u64,
}

impl Default for Sha256 {
    fn default() -> Sha256 {
        Sha256::new()
    }
}

impl Sha256 {
    fn clear(&mut self) {
        wipe(&mut self.state);
        wipe(&mut self.pending);
        self.pending_len = 0;
        self.len = 0;
        core::hint::black_box(&*self);
    }

    pub const fn new() -> Sha256 {
        Sha256 { state: INITIAL, pending: [0; 64], pending_len: 0, len: 0 }
    }

    /// Processes every byte. At or above 2^64 bits (outside FIPS), the padding
    /// encodes the bit count modulo 2^64.
    pub fn update(&mut self, mut bytes: &[u8]) -> &mut Sha256 {
        // Every supported usize fits. Only the cumulative byte count wraps.
        self.len = self.len.wrapping_add(u64::try_from(bytes.len()).unwrap_or(0));
        if self.pending_len > 0 {
            let room = self.pending.len().saturating_sub(self.pending_len);
            let (input, rest) = bytes.split_at(room.min(bytes.len()));
            for (dst, src) in self.pending.iter_mut().skip(self.pending_len).zip(input) {
                *dst = *src;
            }
            self.pending_len += input.len();
            bytes = rest;
            if self.pending_len < 64 {
                return self;
            }
            compress(&mut self.state, &self.pending);
            self.pending_len = 0;
        }
        let rest = bytes.chunks_exact(64).remainder();
        compress(&mut self.state, bytes);
        for (dst, src) in self.pending.iter_mut().zip(rest) {
            *dst = *src;
        }
        self.pending_len = rest.len();
        self
    }

    pub fn finish(&self) -> [u8; 32] {
        let mut state = self.state;
        // The rest, the bit 1, zeros and the length in bits, in one or two blocks.
        let mut tail = [0u8; 64];
        let prefix = self.pending.iter().take(self.pending_len).copied();
        for (dst, byte) in tail.iter_mut().zip(prefix.chain(core::iter::once(0x80))) {
            *dst = byte;
        }
        if self.pending_len >= 56 {
            compress(&mut state, &tail);
            tail.fill(0);
        }
        for (dst, byte) in tail.iter_mut().skip(56).zip(self.len.wrapping_mul(8).to_be_bytes()) {
            *dst = byte;
        }
        compress(&mut state, &tail);
        let mut out = [0u8; 32];
        for (word, at) in state.iter().zip(out.chunks_exact_mut(4)) {
            at.copy_from_slice(&word.to_be_bytes());
        }
        wipe(&mut state);
        wipe(&mut tail);
        out
    }
}

/// `state` after the whole 64-byte blocks of `blocks`.
#[cfg_attr(
    all(
        not(miri),
        any(
            all(target_arch = "aarch64", target_endian = "little", target_feature = "neon", any(test, target_feature = "sha2")),
            all(
                target_arch = "x86_64", target_feature = "sse2",
                any(test, all(target_feature = "sha", target_feature = "ssse3", target_feature = "sse4.1"))
            )
        )
    ),
    expect(unsafe_code, reason = "calls the SHA intrinsics only when the target guarantees their features")
)]
fn compress(state: &mut [u32; 8], blocks: &[u8]) {
    if blocks.len() < 64 {
        return;
    }
    #[cfg(all(
        not(miri), target_arch = "aarch64", target_endian = "little",
        target_feature = "neon", any(test, target_feature = "sha2")
    ))]
    if AARCH64_SHA2 {
        // SAFETY: AARCH64_SHA2 requires both NEON and SHA-256 across the target.
        return unsafe { aarch64::compress(state, blocks) };
    }
    #[cfg(all(
        not(miri), target_arch = "x86_64", target_feature = "sse2",
        any(test, all(target_feature = "sha", target_feature = "ssse3", target_feature = "sse4.1"))
    ))]
    if X86_SHA_NI {
        // SAFETY: X86_SHA_NI requires SHA-NI, SSE2, SSSE3 (which implies SSE3) and SSE4.1.
        return unsafe { x86::compress(state, blocks) };
    }
    portable(state, blocks);
}

fn portable(state: &mut [u32; 8], blocks: &[u8]) {
    for block in blocks.chunks_exact(64) {
        let mut w = [0u32; 64];
        for (word, bytes) in w.iter_mut().zip(block.chunks_exact(4)) {
            if let [a, b, c, d] = bytes {
                *word = u32::from_be_bytes([*a, *b, *c, *d]);
            }
        }
        // Advance a 17-word window, writing the last word from the previous 16.
        let mut schedule: &mut [u32] = &mut w;
        while let Some((first, tail)) = schedule.split_first_mut() {
            let [x, _, _, _, _, _, _, _, y, _, _, _, _, z, _, next, ..] = tail else {
                break;
            };
            let s0 = x.rotate_right(7) ^ x.rotate_right(18) ^ (*x >> 3);
            let s1 = z.rotate_right(17) ^ z.rotate_right(19) ^ (*z >> 10);
            *next = first.wrapping_add(s0).wrapping_add(*y).wrapping_add(s1);
            schedule = tail;
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
        for (&k, &word) in K.iter().zip(&w) {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let choice = (e & f) ^ (!e & g);
            let t1 = h.wrapping_add(s1).wrapping_add(choice).wrapping_add(k).wrapping_add(word);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let majority = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(majority);
            (h, g, f, e, d, c, b, a) = (g, f, e, d.wrapping_add(t1), c, b, a, t1.wrapping_add(t2));
        }
        for (word, add) in state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
            *word = word.wrapping_add(add);
        }
        wipe(&mut w);
    }
}

// Both hardware paths commit state only after the last block. If a lane cannot
// be formed, the portable compressor can process the original input in full.
#[cfg(all(
    not(miri),
    any(
        all(target_arch = "aarch64", target_endian = "little", target_feature = "neon", any(test, target_feature = "sha2")),
        all(
            target_arch = "x86_64", target_feature = "sse2",
            any(test, all(target_feature = "sha", target_feature = "ssse3", target_feature = "sse4.1"))
        )
    )
))]
#[inline(always)]
fn block_lanes(block: &[u8]) -> Option<[&[u8; 16]; 4]> {
    let mut lanes = block.chunks_exact(16).map(<&[u8; 16]>::try_from);
    let (Ok(a), Ok(b), Ok(c), Ok(d)) = (lanes.next()?, lanes.next()?, lanes.next()?, lanes.next()?) else {
        return None;
    };
    Some([a, b, c, d])
}

// Built where the build enables the instructions, and in the tests, which run it where std
// detects them.
// The schedule reverses bytes in each little-endian word before the SHA rounds.
#[cfg(all(
    not(miri), target_arch = "aarch64", target_endian = "little",
    target_feature = "neon", any(test, target_feature = "sha2")
))]
#[expect(unsafe_code, reason = "NEON loads and stores use exact slice widths on a SHA-256 capable CPU")]
mod aarch64 {
    use core::arch::aarch64::{
        uint8x16_t, uint32x4_t, vaddq_u32, vld1q_u8, vld1q_u32, vreinterpretq_u32_u8, vrev32q_u8,
        vsha256h2q_u32, vsha256hq_u32, vsha256su0q_u32, vsha256su1q_u32, vst1q_u32,
    };

    use super::K;

    /// The four words at the start of `words`, as one vector.
    #[inline(always)]
    fn words(words: &[u32; 4]) -> uint32x4_t {
        // SAFETY: the module requires NEON. The array supplies four initialized, aligned u32s.
        unsafe { vld1q_u32(words.as_ptr()) }
    }

    #[inline(always)]
    fn bytes(bytes: &[u8; 16]) -> uint8x16_t {
        // SAFETY: the module requires NEON. The array supplies 16 readable bytes at any alignment.
        unsafe { vld1q_u8(bytes.as_ptr()) }
    }

    #[inline(always)]
    fn store(out: &mut [u32; 4], value: uint32x4_t) {
        // SAFETY: the module requires NEON. The array exclusively borrows four writable u32s.
        unsafe { vst1q_u32(out.as_mut_ptr(), value) }
    }

    #[inline]
    #[target_feature(enable = "sha2")]
    fn round4<const OFFSET: usize>(abcd: &mut uint32x4_t, efgh: &mut uint32x4_t, w: uint32x4_t) {
        // Check each unrolled group against the constant table at compile time.
        let constants = const { [K[OFFSET], K[OFFSET + 1], K[OFFSET + 2], K[OFFSET + 3]] };
        let mixed = vaddq_u32(w, words(&constants));
        let was = *abcd;
        *abcd = vsha256hq_u32(*abcd, *efgh, mixed);
        *efgh = vsha256h2q_u32(*efgh, was, mixed);
    }

    #[inline]
    #[target_feature(enable = "sha2")]
    fn step4<const OFFSET: usize>(
        abcd: &mut uint32x4_t,
        efgh: &mut uint32x4_t,
        dst: &mut uint32x4_t,
        a: uint32x4_t,
        b: uint32x4_t,
        c: uint32x4_t,
    ) {
        let early = vsha256su0q_u32(*dst, a);
        *dst = vsha256su1q_u32(early, b, c);
        round4::<OFFSET>(abcd, efgh, *dst);
    }

    /// # Safety
    ///
    /// The processor has the SHA-256 instructions.
    #[target_feature(enable = "sha2")]
    pub(super) unsafe fn compress(state: &mut [u32; 8], blocks: &[u8]) {
        let (lo, hi) = state.split_at_mut(4);
        let (Ok(lo), Ok(hi)) = (<&mut [u32; 4]>::try_from(lo), <&mut [u32; 4]>::try_from(hi)) else {
            return super::portable(state, blocks);
        };
        let mut abcd = words(lo);
        let mut efgh = words(hi);
        for block in blocks.chunks_exact(64) {
            let Some([a, b, c, d]) = super::block_lanes(block) else {
                return super::portable(state, blocks);
            };
            let (abcd_was, efgh_was) = (abcd, efgh);
            // Keep all four message-schedule vectors in SSA NEON registers (`v0..v31`) with
            // unrolled round groups so the 64-round block loop never spills the schedule to stack.
            let mut w0 = vreinterpretq_u32_u8(vrev32q_u8(bytes(a)));
            let mut w1 = vreinterpretq_u32_u8(vrev32q_u8(bytes(b)));
            let mut w2 = vreinterpretq_u32_u8(vrev32q_u8(bytes(c)));
            let mut w3 = vreinterpretq_u32_u8(vrev32q_u8(bytes(d)));

            // Rounds 0..16
            round4::<0>(&mut abcd, &mut efgh, w0);
            round4::<4>(&mut abcd, &mut efgh, w1);
            round4::<8>(&mut abcd, &mut efgh, w2);
            round4::<12>(&mut abcd, &mut efgh, w3);
            // Rounds 16..32
            step4::<16>(&mut abcd, &mut efgh, &mut w0, w1, w2, w3);
            step4::<20>(&mut abcd, &mut efgh, &mut w1, w2, w3, w0);
            step4::<24>(&mut abcd, &mut efgh, &mut w2, w3, w0, w1);
            step4::<28>(&mut abcd, &mut efgh, &mut w3, w0, w1, w2);
            // Rounds 32..48
            step4::<32>(&mut abcd, &mut efgh, &mut w0, w1, w2, w3);
            step4::<36>(&mut abcd, &mut efgh, &mut w1, w2, w3, w0);
            step4::<40>(&mut abcd, &mut efgh, &mut w2, w3, w0, w1);
            step4::<44>(&mut abcd, &mut efgh, &mut w3, w0, w1, w2);
            // Rounds 48..64
            step4::<48>(&mut abcd, &mut efgh, &mut w0, w1, w2, w3);
            step4::<52>(&mut abcd, &mut efgh, &mut w1, w2, w3, w0);
            step4::<56>(&mut abcd, &mut efgh, &mut w2, w3, w0, w1);
            step4::<60>(&mut abcd, &mut efgh, &mut w3, w0, w1, w2);

            abcd = vaddq_u32(abcd, abcd_was);
            efgh = vaddq_u32(efgh, efgh_was);
        }
        store(lo, abcd);
        store(hi, efgh);
    }
}

// Built where the build enables the instructions, and in the tests, which run it where std
// detects them.
#[cfg(all(
    not(miri),
    target_arch = "x86_64",
    target_feature = "sse2",
    any(test, all(target_feature = "sha", target_feature = "ssse3", target_feature = "sse4.1"))
))]
#[expect(unsafe_code, reason = "SSE2 loads and stores use exact slice widths on a SHA-NI capable CPU")]
mod x86 {
    use core::arch::x86_64::{
        __m128i, _mm_add_epi32, _mm_alignr_epi8, _mm_blend_epi16, _mm_loadu_si128, _mm_set_epi64x,
        _mm_sha256msg1_epu32, _mm_sha256msg2_epu32, _mm_sha256rnds2_epu32, _mm_shuffle_epi8,
        _mm_shuffle_epi32, _mm_storeu_si128,
    };

    use super::K;

    /// Detect the SHA-NI backend's features for direct calls in tests. SSE2 is required at build time.
    #[cfg(test)]
    pub(super) fn detected() -> bool {
        std::arch::is_x86_feature_detected!("sha")
            && std::arch::is_x86_feature_detected!("sse3")
            && std::arch::is_x86_feature_detected!("ssse3")
            && std::arch::is_x86_feature_detected!("sse4.1")
    }

    #[inline(always)]
    fn load(bytes: &[u8; 16]) -> __m128i {
        // SAFETY: the module requires SSE2. The array supplies 16 readable bytes at any alignment.
        unsafe { _mm_loadu_si128(bytes.as_ptr().cast()) }
    }

    #[inline(always)]
    fn words(words: &[u32; 4]) -> __m128i {
        // SAFETY: the module requires SSE2. Four initialized u32s occupy 16 bytes without
        // padding, and loadu does not require vector alignment.
        unsafe { _mm_loadu_si128(words.as_ptr().cast()) }
    }

    #[inline(always)]
    fn store(out: &mut [u32; 4], value: __m128i) {
        // SAFETY: the module requires SSE2. The array exclusively borrows 16 writable bytes.
        // Every bit pattern is valid for u32, and storeu does not require vector alignment.
        unsafe { _mm_storeu_si128(out.as_mut_ptr().cast(), value) }
    }

    /// Intel's SHA extensions: the state as ABEF and CDGH, two rounds per `sha256rnds2`.
    ///
    /// # Safety
    ///
    /// The processor has SHA-NI, SSE2, SSE3, SSSE3 and SSE4.1.
    #[target_feature(enable = "sha,sse2,ssse3,sse4.1")]
    pub(super) unsafe fn compress(state: &mut [u32; 8], blocks: &[u8]) {
        let (lo, hi) = state.split_at_mut(4);
        let (Ok(lo), Ok(hi)) = (<&mut [u32; 4]>::try_from(lo), <&mut [u32; 4]>::try_from(hi)) else {
            return super::portable(state, blocks);
        };
        let swap = _mm_set_epi64x(0x0c0d_0e0f_0809_0a0b, 0x0405_0607_0001_0203);
        let dcba = _mm_shuffle_epi32(words(lo), 0xb1);
        let efgh = _mm_shuffle_epi32(words(hi), 0x1b);
        let mut abef = _mm_alignr_epi8(dcba, efgh, 8);
        let mut cdgh = _mm_blend_epi16(efgh, dcba, 0xf0);
        for block in blocks.chunks_exact(64) {
            let Some([a, b, c, d]) = super::block_lanes(block) else {
                return super::portable(state, blocks);
            };
            let (abef_was, cdgh_was) = (abef, cdgh);
            let mut words: [__m128i; 4] = [
                _mm_shuffle_epi8(load(a), swap),
                _mm_shuffle_epi8(load(b), swap),
                _mm_shuffle_epi8(load(c), swap),
                _mm_shuffle_epi8(load(d), swap),
            ];
            for (group, constants) in K.chunks_exact(4).enumerate() {
                let Ok(constants) = <&[u32; 4]>::try_from(constants) else {
                    return super::portable(state, blocks);
                };
                if group >= 4 {
                    let early = _mm_add_epi32(
                        _mm_sha256msg1_epu32(words[0], words[1]),
                        _mm_alignr_epi8(words[3], words[2], 4),
                    );
                    words[0] = _mm_sha256msg2_epu32(early, words[3]);
                }
                let mixed = _mm_add_epi32(words[0], self::words(constants));
                words.rotate_left(1);
                cdgh = _mm_sha256rnds2_epu32(cdgh, abef, mixed);
                abef = _mm_sha256rnds2_epu32(abef, cdgh, _mm_shuffle_epi32(mixed, 0x0e));
            }
            abef = _mm_add_epi32(abef, abef_was);
            cdgh = _mm_add_epi32(cdgh, cdgh_was);
            words = [_mm_set_epi64x(0, 0); 4];
            core::hint::black_box(&words);
            core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
        }
        let feba = _mm_shuffle_epi32(abef, 0x1b);
        let dchg = _mm_shuffle_epi32(cdgh, 0xb1);
        store(lo, _mm_blend_epi16(feba, dchg, 0xf0));
        store(hi, _mm_alignr_epi8(dchg, feba, 8));
    }
}

/// HMAC-SHA-256 (RFC 2104 over this SHA-256; the vectors are RFC 4231's): what signs a
/// request to an S3 bucket (SigV4's chain of keyed digests). A key longer than SHA-256's block
/// (64 bytes) is hashed first, a shorter one padded with zeros, as RFC 2104 says.
///
/// Best-effort erasure uses `black_box` and `compiler_fence` on owned state and
/// temporary pads. Compiler copies and registers may retain secrets.
/// The caller retains responsibility for the original key.
#[derive(Clone)]
pub struct HmacSha256 {
    inner: Sha256,
    outer: Sha256,
}

impl Drop for HmacSha256 {
    fn drop(&mut self) {
        self.inner.clear();
        self.outer.clear();
    }
}

impl HmacSha256 {
    pub fn new(key: &[u8]) -> HmacSha256 {
        let mut block = [0u8; 64];
        if key.len() > 64 {
            let mut long_key = Sha256::new();
            let mut reduced = long_key.update(key).finish();
            long_key.clear();
            for (dst, src) in block.iter_mut().zip(&reduced) {
                *dst = *src;
            }
            wipe(&mut reduced);
        } else {
            for (dst, src) in block.iter_mut().zip(key) {
                *dst = *src;
            }
        }
        for byte in &mut block {
            *byte ^= 0x36;
        }
        let mut inner = Sha256::new();
        inner.update(&block);
        // Convert the inner pad to the outer pad in the same buffer.
        for byte in &mut block {
            *byte ^= 0x36 ^ 0x5c;
        }
        let mut outer = Sha256::new();
        outer.update(&block);
        wipe(&mut block);
        HmacSha256 { inner, outer }
    }

    pub fn update(&mut self, bytes: &[u8]) -> &mut HmacSha256 {
        self.inner.update(bytes);
        self
    }

    /// The tag of everything given so far; the value may take more after it.
    pub fn finish(&self) -> [u8; 32] {
        let mut outer = self.outer.clone(); // clone: 104 bytes of hasher state, so `finish` borrows
        let mut inner_tag = self.inner.finish();
        outer.update(&inner_tag);
        wipe(&mut inner_tag);
        let tag = outer.finish();
        outer.clear();
        tag
    }
}

/// The HMAC-SHA-256 of `message` under `key`.
pub fn hmac(key: &[u8], message: &[u8]) -> [u8; 32] {
    let mut mac = HmacSha256::new(key);
    mac.update(message);
    mac.finish()
}

#[cfg(test)]
mod tests;
