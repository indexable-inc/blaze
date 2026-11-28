//! Where two byte strings first differ: the one byte comparison of blaze's checks
//! (docs/v2/plan/design/bottom.md section 13). The store check ([`crate::compare`]) names with it the
//! first byte a recomputed value differs at, and the invalidation oracle (`blaze-v2-proof`, its
//! `bytes` module) compares whole outputs and traces with it, across cores for long files.
//!
//! 64 bytes at a time with AVX-512BW, 32 with AVX2, 16 with SSE2 or NEON, four vectors per loop
//! and one flag test per four. The path is chosen at run time by CPU feature; every path gives
//! the same answer as [`Simd::Scalar`], so the choice is dispatch, never a different result.
//!
//! A short tail is compared by one last vector that overlaps the bytes already found equal, so
//! no path drops to a byte loop except on inputs shorter than one vector.
//!
//! Unsafe is the vector loads: a load reads the bytes at a pointer the loop bound keeps in both
//! slices; the offsets themselves are safe `wrapping_add`s. The safe version, `==` over fixed
//! pieces (libc's `bcmp`) and then `scalar` in the piece that differs, reads that piece twice
//! and pays a call and a byte loop per difference: one pass more over up to a piece, and on
//! short outputs, most of what the checks compare, the call and the byte loop are the whole
//! cost. `scalar` is the reference every path is tested against (`tests.rs`).
//!
//! Nothing is read from the machine here (rule 75): the CPU's features arrive as a [`Paths`],
//! made once by the driver from what `blaze_sys::CpuFeatures::detect` found at its entry
//! ([`Paths::detected`], whose `unsafe` is that promise), or from what the build enables for
//! every CPU it runs on ([`Paths::built`], safe). No static caches an answer.

#![allow(unsafe_code)]

use blaze_sys::CpuFeatures;

/// A way to compare, in the order [`Paths::fastest`] prefers them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Simd {
    Avx512,
    Avx2,
    Sse2,
    Neon,
    Scalar,
}

impl Simd {
    /// Every path, fastest first; [`Simd::Scalar`], which runs everywhere, last.
    pub const PREFERRED: [Simd; 5] = [Simd::Avx512, Simd::Avx2, Simd::Sse2, Simd::Neon, Simd::Scalar];
}

/// The paths this CPU runs: the proof a vector path is taken under. Made only from features
/// detection found ([`Paths::detected`]) or the build enables ([`Paths::built`]), so a vector
/// path never runs on a value a caller made up.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Paths(CpuFeatures);

impl Paths {
    /// The paths of the features the build enables for every CPU it runs on (`-C
    /// target-feature`): SSE2 on x86-64 and NEON on aarch64 at least. Needs no detection.
    pub const fn built() -> Paths {
        Paths(CpuFeatures::built())
    }

    /// The paths of `cpu`.
    ///
    /// # Safety
    ///
    /// `cpu` holds no feature the CPU this process runs on lacks: what
    /// `blaze_sys::CpuFeatures::detect` returned on it, or fewer. A vector path of a feature
    /// the CPU lacks executes an instruction it does not have.
    pub const unsafe fn detected(cpu: CpuFeatures) -> Paths {
        Paths(cpu)
    }

    /// Whether `simd` runs on this CPU: [`Simd::Scalar`] always, a vector path when its
    /// architecture is this one and its features are held.
    pub const fn runs(self, simd: Simd) -> bool {
        match simd {
            Simd::Scalar => true,
            Simd::Avx512 => {
                cfg!(target_arch = "x86_64") && self.0.contains(CpuFeatures::AVX512F.with(CpuFeatures::AVX512BW))
            }
            Simd::Avx2 => cfg!(target_arch = "x86_64") && self.0.contains(CpuFeatures::AVX2),
            // SSE2 is in x86-64's baseline: every x86-64 CPU has it.
            Simd::Sse2 => cfg!(target_arch = "x86_64"),
            Simd::Neon => cfg!(target_arch = "aarch64") && self.0.contains(CpuFeatures::NEON),
        }
    }

    /// The paths this CPU runs, fastest first; [`Simd::Scalar`] is always last.
    pub fn available(self) -> impl Iterator<Item = Simd> {
        Simd::PREFERRED.into_iter().filter(move |&simd| self.runs(simd))
    }

    /// The first of [`Paths::available`].
    pub const fn fastest(self) -> Simd {
        let mut at = 0;
        // Bounded: the last of `PREFERRED`, `Scalar`, always runs.
        while !self.runs(Simd::PREFERRED[at]) {
            at += 1;
        }
        Simd::PREFERRED[at]
    }
}

/// The first offset at which `a` and `b` differ, or where the shorter ends; `None` when they
/// are equal. By [`Paths::fastest`] of `paths`.
pub fn first_difference(paths: Paths, a: &[u8], b: &[u8]) -> Option<usize> {
    first_difference_with(paths, paths.fastest(), a, b)
}

/// [`first_difference`] by `path`, which must be one of `paths`' (a panic naming both
/// otherwise).
pub fn first_difference_with(paths: Paths, path: Simd, a: &[u8], b: &[u8]) -> Option<usize> {
    assert!(paths.runs(path), "the path {path:?} does not run on this CPU ({paths:?})");
    let n = a.len().min(b.len());
    let longer = a.len() != b.len();
    let (a, b) = (&a[..n], &b[..n]);
    let found = match path {
        Simd::Scalar => scalar(a, b, 0),
        #[cfg(target_arch = "x86_64")]
        Simd::Avx512 => {
            // SAFETY: `paths` runs AVX-512 (asserted above), so the CPU has AVX-512F and
            // AVX-512BW (`Paths`' contract).
            unsafe { avx512(a, b) }
        }
        #[cfg(target_arch = "x86_64")]
        Simd::Avx2 => {
            // SAFETY: `paths` runs AVX2 (asserted above), so the CPU has it.
            unsafe { avx2(a, b) }
        }
        #[cfg(target_arch = "x86_64")]
        Simd::Sse2 => {
            // SAFETY: an x86-64 CPU has SSE2 (its baseline).
            unsafe { sse2(a, b) }
        }
        #[cfg(target_arch = "aarch64")]
        Simd::Neon => {
            // SAFETY: `paths` runs NEON (asserted above), so the CPU has it.
            unsafe { neon(a, b) }
        }
        #[allow(unreachable_patterns)]
        other => panic!("{other:?} is not a path of this architecture"),
    };
    found.or(longer.then_some(n))
}

/// The reference every vector path is tested against.
fn scalar(a: &[u8], b: &[u8], from: usize) -> Option<usize> {
    (from..a.len()).find(|&i| a[i] != b[i])
}

// Each vector path below takes `a` and `b` of one length `n`. It compares four vectors per
// iteration while `4 * W` bytes remain, then one per iteration, then the last `W` bytes of
// the input (overlapping bytes already found equal, so the first difference in it is the
// first of all); inputs shorter than `W` go to `scalar`, or a masked load on AVX-512.

/// # Safety
///
/// The CPU has AVX-512BW, which `first_difference_with` asserts, and `b` is at least as long as
/// `a`: every read is below `a.len()` in both.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512bw")]
unsafe fn avx512(a: &[u8], b: &[u8]) -> Option<usize> {
    use core::arch::x86_64::{
        __m512i, _mm512_cmpneq_epi8_mask, _mm512_loadu_si512, _mm512_maskz_loadu_epi8,
    };
    let (n, pa, pb) = (a.len(), a.as_ptr(), b.as_ptr());
    /// # Safety
    ///
    /// The CPU has AVX-512BW, and `pa` and `pb` each point at 64 readable bytes.
    #[inline]
    #[target_feature(enable = "avx512bw")]
    unsafe fn differ(pa: *const u8, pb: *const u8) -> u64 {
        // SAFETY: the caller has 64 readable bytes at `pa`; the load is unaligned.
        let x = unsafe { _mm512_loadu_si512(pa.cast::<__m512i>()) };
        // SAFETY: as above, at `pb`.
        let y = unsafe { _mm512_loadu_si512(pb.cast::<__m512i>()) };
        _mm512_cmpneq_epi8_mask(x, y)
    }
    if n < 64 {
        let keep = (1u64 << n) - 1;
        // SAFETY: the masked load touches only the lanes of `keep`, the first `n` bytes of `a`,
        // and reads zero in the others.
        let x = unsafe { _mm512_maskz_loadu_epi8(keep, pa.cast()) };
        // SAFETY: as above, for `b`, as long as `a`.
        let y = unsafe { _mm512_maskz_loadu_epi8(keep, pb.cast()) };
        let differ = _mm512_cmpneq_epi8_mask(x, y);
        return (differ != 0).then(|| differ.trailing_zeros() as usize);
    }
    let mut at = 0;
    while at + 256 <= n {
        // `at + 256 <= n`, the length of both slices, so `at` is inside both.
        let (a0, b0) = (pa.wrapping_add(at), pb.wrapping_add(at));
        // SAFETY: the 64 bytes from each end at or before `at + 256 <= n`.
        let m0 = unsafe { differ(a0, b0) };
        let (a1, b1) = (pa.wrapping_add(at + 64), pb.wrapping_add(at + 64));
        // SAFETY: as above.
        let m1 = unsafe { differ(a1, b1) };
        let (a2, b2) = (pa.wrapping_add(at + 128), pb.wrapping_add(at + 128));
        // SAFETY: as above.
        let m2 = unsafe { differ(a2, b2) };
        let (a3, b3) = (pa.wrapping_add(at + 192), pb.wrapping_add(at + 192));
        // SAFETY: as above.
        let m3 = unsafe { differ(a3, b3) };
        let m = [m0, m1, m2, m3];
        if m[0] | m[1] | m[2] | m[3] != 0 {
            let k = m.iter().position(|&w| w != 0).expect("one of the four differs");
            return Some(at + 64 * k + m[k].trailing_zeros() as usize);
        }
        at += 256;
    }
    while at + 64 <= n {
        // `at + 64 <= n`, so `at` is inside both slices.
        let (a0, b0) = (pa.wrapping_add(at), pb.wrapping_add(at));
        // SAFETY: the 64 bytes from each end at or before `n`.
        let m = unsafe { differ(a0, b0) };
        if m != 0 {
            return Some(at + m.trailing_zeros() as usize);
        }
        at += 64;
    }
    if at < n {
        let last = n - 64;
        // `n >= 64`, so `last + 64 == n` and `last` is inside both slices.
        let (a0, b0) = (pa.wrapping_add(last), pb.wrapping_add(last));
        // SAFETY: the 64 bytes from each end at `n`.
        let m = unsafe { differ(a0, b0) };
        if m != 0 {
            return Some(last + m.trailing_zeros() as usize);
        }
    }
    None
}

/// # Safety
///
/// The CPU has AVX2, which `first_difference_with` asserts, and `b` is at least as long as
/// `a`: every read is below `a.len()` in both.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn avx2(a: &[u8], b: &[u8]) -> Option<usize> {
    use core::arch::x86_64::{__m256i, _mm256_cmpeq_epi8, _mm256_loadu_si256, _mm256_movemask_epi8};
    let (n, pa, pb) = (a.len(), a.as_ptr(), b.as_ptr());
    /// A bit per byte, set where the bytes are equal.
    ///
    /// # Safety
    ///
    /// The CPU has AVX2, and `pa` and `pb` each point at 32 readable bytes.
    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn same(pa: *const u8, pb: *const u8) -> u32 {
        // SAFETY: the caller has 32 readable bytes at `pa`; the load is unaligned.
        let x = unsafe { _mm256_loadu_si256(pa.cast::<__m256i>()) };
        // SAFETY: as above, at `pb`.
        let y = unsafe { _mm256_loadu_si256(pb.cast::<__m256i>()) };
        _mm256_movemask_epi8(_mm256_cmpeq_epi8(x, y)) as u32
    }
    if n < 32 {
        return scalar(a, b, 0);
    }
    let mut at = 0;
    while at + 128 <= n {
        // `at + 128 <= n`, the length of both slices, so `at` is inside both.
        let (a0, b0) = (pa.wrapping_add(at), pb.wrapping_add(at));
        // SAFETY: the 32 bytes from each end at or before `at + 128 <= n`.
        let m0 = unsafe { same(a0, b0) };
        let (a1, b1) = (pa.wrapping_add(at + 32), pb.wrapping_add(at + 32));
        // SAFETY: as above.
        let m1 = unsafe { same(a1, b1) };
        let (a2, b2) = (pa.wrapping_add(at + 64), pb.wrapping_add(at + 64));
        // SAFETY: as above.
        let m2 = unsafe { same(a2, b2) };
        let (a3, b3) = (pa.wrapping_add(at + 96), pb.wrapping_add(at + 96));
        // SAFETY: as above.
        let m3 = unsafe { same(a3, b3) };
        let m = [m0, m1, m2, m3];
        if m[0] & m[1] & m[2] & m[3] != u32::MAX {
            let all = u128::from(m[0])
                | (u128::from(m[1]) << 32)
                | (u128::from(m[2]) << 64)
                | (u128::from(m[3]) << 96);
            return Some(at + (!all).trailing_zeros() as usize);
        }
        at += 128;
    }
    while at + 32 <= n {
        // `at + 32 <= n`, so `at` is inside both slices.
        let (a0, b0) = (pa.wrapping_add(at), pb.wrapping_add(at));
        // SAFETY: the 32 bytes from each end at or before `n`.
        let m = unsafe { same(a0, b0) };
        if m != u32::MAX {
            return Some(at + (!m).trailing_zeros() as usize);
        }
        at += 32;
    }
    if at < n {
        let last = n - 32;
        // `n >= 32`, so `last + 32 == n` and `last` is inside both slices.
        let (a0, b0) = (pa.wrapping_add(last), pb.wrapping_add(last));
        // SAFETY: the 32 bytes from each end at `n`.
        let m = unsafe { same(a0, b0) };
        if m != u32::MAX {
            return Some(last + (!m).trailing_zeros() as usize);
        }
    }
    None
}

/// # Safety
///
/// The CPU has SSE2, which `first_difference_with` asserts, and `b` is at least as long as
/// `a`: every read is below `a.len()` in both.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "sse2")]
unsafe fn sse2(a: &[u8], b: &[u8]) -> Option<usize> {
    use core::arch::x86_64::{__m128i, _mm_cmpeq_epi8, _mm_loadu_si128, _mm_movemask_epi8};
    let (n, pa, pb) = (a.len(), a.as_ptr(), b.as_ptr());
    /// A bit per byte in the low 16, set where the bytes are equal.
    ///
    /// # Safety
    ///
    /// The CPU has SSE2, and `pa` and `pb` each point at 16 readable bytes.
    #[inline]
    #[target_feature(enable = "sse2")]
    unsafe fn same(pa: *const u8, pb: *const u8) -> u16 {
        // SAFETY: the caller has 16 readable bytes at `pa`; the load is unaligned.
        let x = unsafe { _mm_loadu_si128(pa.cast::<__m128i>()) };
        // SAFETY: as above, at `pb`.
        let y = unsafe { _mm_loadu_si128(pb.cast::<__m128i>()) };
        _mm_movemask_epi8(_mm_cmpeq_epi8(x, y)) as u16
    }
    if n < 16 {
        return scalar(a, b, 0);
    }
    let mut at = 0;
    while at + 64 <= n {
        // `at + 64 <= n`, the length of both slices, so `at` is inside both.
        let (a0, b0) = (pa.wrapping_add(at), pb.wrapping_add(at));
        // SAFETY: the 16 bytes from each end at or before `at + 64 <= n`.
        let m0 = unsafe { same(a0, b0) };
        let (a1, b1) = (pa.wrapping_add(at + 16), pb.wrapping_add(at + 16));
        // SAFETY: as above.
        let m1 = unsafe { same(a1, b1) };
        let (a2, b2) = (pa.wrapping_add(at + 32), pb.wrapping_add(at + 32));
        // SAFETY: as above.
        let m2 = unsafe { same(a2, b2) };
        let (a3, b3) = (pa.wrapping_add(at + 48), pb.wrapping_add(at + 48));
        // SAFETY: as above.
        let m3 = unsafe { same(a3, b3) };
        let m = [m0, m1, m2, m3];
        if m[0] & m[1] & m[2] & m[3] != u16::MAX {
            let all = u64::from(m[0])
                | (u64::from(m[1]) << 16)
                | (u64::from(m[2]) << 32)
                | (u64::from(m[3]) << 48);
            return Some(at + (!all).trailing_zeros() as usize);
        }
        at += 64;
    }
    while at + 16 <= n {
        // `at + 16 <= n`, so `at` is inside both slices.
        let (a0, b0) = (pa.wrapping_add(at), pb.wrapping_add(at));
        // SAFETY: the 16 bytes from each end at or before `n`.
        let m = unsafe { same(a0, b0) };
        if m != u16::MAX {
            return Some(at + (!m).trailing_zeros() as usize);
        }
        at += 16;
    }
    if at < n {
        let last = n - 16;
        // `n >= 16`, so `last + 16 == n` and `last` is inside both slices.
        let (a0, b0) = (pa.wrapping_add(last), pb.wrapping_add(last));
        // SAFETY: the 16 bytes from each end at `n`.
        let m = unsafe { same(a0, b0) };
        if m != u16::MAX {
            return Some(last + (!m).trailing_zeros() as usize);
        }
    }
    None
}

/// # Safety
///
/// The CPU has NEON, which `first_difference_with` asserts, and `b` is at least as long as
/// `a`: every read is below `a.len()` in both.
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "neon")]
unsafe fn neon(a: &[u8], b: &[u8]) -> Option<usize> {
    use core::arch::aarch64::{
        uint8x16_t, vandq_u8, vceqq_u8, vget_lane_u64, vld1q_u8, vreinterpret_u64_u8,
        vreinterpretq_u16_u8, vshrn_n_u16,
    };
    let (n, pa, pb) = (a.len(), a.as_ptr(), b.as_ptr());
    /// # Safety
    ///
    /// The CPU has NEON, and `pa` and `pb` each point at 16 readable bytes.
    #[inline]
    #[target_feature(enable = "neon")]
    unsafe fn eq(pa: *const u8, pb: *const u8) -> uint8x16_t {
        // SAFETY: the caller has 16 readable bytes at `pa`; `vld1q_u8` has no alignment
        // requirement.
        let x = unsafe { vld1q_u8(pa) };
        // SAFETY: as above, at `pb`.
        let y = unsafe { vld1q_u8(pb) };
        vceqq_u8(x, y)
    }
    /// Four bits per byte (shift right and narrow), all set where the bytes are equal: the
    /// movemask NEON lacks, one instruction.
    #[inline]
    #[target_feature(enable = "neon")]
    fn same(eq: uint8x16_t) -> u64 {
        vget_lane_u64::<0>(vreinterpret_u64_u8(vshrn_n_u16::<4>(vreinterpretq_u16_u8(eq))))
    }
    if n < 16 {
        return scalar(a, b, 0);
    }
    let mut at = 0;
    while at + 64 <= n {
        // `at + 64 <= n`, the length of both slices, so `at` is inside both.
        let (a0, b0) = (pa.wrapping_add(at), pb.wrapping_add(at));
        // SAFETY: the 16 bytes from each end at or before `at + 64 <= n`.
        let e0 = unsafe { eq(a0, b0) };
        let (a1, b1) = (pa.wrapping_add(at + 16), pb.wrapping_add(at + 16));
        // SAFETY: as above.
        let e1 = unsafe { eq(a1, b1) };
        let (a2, b2) = (pa.wrapping_add(at + 32), pb.wrapping_add(at + 32));
        // SAFETY: as above.
        let e2 = unsafe { eq(a2, b2) };
        let (a3, b3) = (pa.wrapping_add(at + 48), pb.wrapping_add(at + 48));
        // SAFETY: as above.
        let e3 = unsafe { eq(a3, b3) };
        let e = [e0, e1, e2, e3];
        if same(vandq_u8(vandq_u8(e[0], e[1]), vandq_u8(e[2], e[3]))) != u64::MAX {
            for (k, &e) in e.iter().enumerate() {
                let m = same(e);
                if m != u64::MAX {
                    return Some(at + 16 * k + (!m).trailing_zeros() as usize / 4);
                }
            }
            unreachable!("one of the four vectors differs");
        }
        at += 64;
    }
    while at + 16 <= n {
        // `at + 16 <= n`, so `at` is inside both slices.
        let (a0, b0) = (pa.wrapping_add(at), pb.wrapping_add(at));
        // SAFETY: the 16 bytes from each end at or before `n`.
        let m = same(unsafe { eq(a0, b0) });
        if m != u64::MAX {
            return Some(at + (!m).trailing_zeros() as usize / 4);
        }
        at += 16;
    }
    if at < n {
        let last = n - 16;
        // `n >= 16`, so `last + 16 == n` and `last` is inside both slices.
        let (a0, b0) = (pa.wrapping_add(last), pb.wrapping_add(last));
        // SAFETY: the 16 bytes from each end at `n`.
        let m = same(unsafe { eq(a0, b0) });
        if m != u64::MAX {
            return Some(last + (!m).trailing_zeros() as usize / 4);
        }
    }
    None
}
