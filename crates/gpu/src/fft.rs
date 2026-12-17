//! Pure-Rust `#![no_std]` 128-point Radix-2 Cooley-Tukey FFT helpers & CPU oracle.
//!
//! Designed to pair directly with 128-thread on-chip `threadgroup` SRAM compute kernels
//! (`#[gpu::kernel(threads = (128, 1), ir)]` + [`crate::workgroup_shared`] +
//! [`crate::workgroup_barrier`]):
//! - [`bit_reverse_7`]: `#[gpu::helper]` 7-bit reversal for `N = 128` (callable on CPU and
//!   emitted to MSL/WGSL via `gpu::fft::bit_reverse_7::IR`).
//! - [`fft128_radix2_cpu`]: exact in-place 7-stage Radix-2 Cooley-Tukey DIT FFT matching the
//!   128-thread GPU butterfly formula bit-for-bit.
//! - [`dft128_reference_cpu`]: exact $O(N^2)$ DFT reference oracle for differential verification.

#![forbid(unsafe_code)]

use crate as gpu;
use crate::math::{cos, sin, to_f32};

/// Transform length for the 128-point Radix-2 FFT (`2^7`).
pub const FFT128_N: usize = 128;

/// Number of Radix-2 Cooley-Tukey butterfly stages for `N = 128` (`log2(128) = 7`).
pub const FFT128_STAGES: u32 = 7;

/// Exact 7-bit reversal for `N = 128` Radix-2 Cooley-Tukey FFT (`x in 0..128`).
///
/// Annotated with `#[gpu::helper]` so both CPU code and GPU shader modules
/// (`gpu::fft::bit_reverse_7::IR`) share the exact same implementation.
#[gpu::helper]
pub fn bit_reverse_7(x: u32) -> u32 {
    let b0: u32 = (x & 1u32) << 6u32;
    let b1: u32 = (x & 2u32) << 4u32;
    let b2: u32 = (x & 4u32) << 2u32;
    let b3: u32 = x & 8u32;
    let b4: u32 = (x & 16u32) >> 2u32;
    let b5: u32 = (x & 32u32) >> 4u32;
    let b6: u32 = (x & 64u32) >> 6u32;
    b0 | b1 | b2 | b3 | b4 | b5 | b6
}

/// Unnormalized in-place 7-stage Radix-2 Cooley-Tukey DIT 128-point FFT on CPU (`#![no_std]`).
///
/// Computes $X[n] = \sum_{k=0}^{127} x[k] \, e^{\pm i \frac{2\pi}{128} k n}$ where `+` is used
/// when `inverse == true` (matching Tessendorf ocean IFFT) and `-` when `inverse == false`.
/// Matches the 128-thread on-chip `threadgroup` SRAM GPU butterfly formula bit-for-bit.
///
/// Round-trip identity: `fft128_radix2_cpu(..., false)` followed by
/// `fft128_radix2_cpu(..., true)` recovers `128.0 * x`.
pub fn fft128_radix2_cpu(re: &mut [f32; 128], im: &mut [f32; 128], inverse: bool) {
    // Stage 0: 7-bit bit-reversal permutation.
    for i in 0..128u8 {
        let j = bit_reverse_7(u32::from(i));
        if u32::from(i) < j {
            let Ok(j) = usize::try_from(j) else { return };
            for values in [&mut *re, &mut *im] {
                let Some((before, [right, ..])) = values.split_at_mut_checked(j) else { return };
                let Some(left) = before.get_mut(usize::from(i)) else { return };
                core::mem::swap(left, right);
            }
        }
    }

    // Each stage partitions the transform into disjoint pairs of half-blocks.
    let sign: f32 = if inverse { 1.0 } else { -1.0 };
    for stage in 0..FFT128_STAGES {
        let half = 1usize << stage;
        let step = half * 2;
        let half_f = to_f32(1u32 << stage);
        for (real, imag) in re.chunks_exact_mut(step).zip(im.chunks_exact_mut(step)) {
            let Some((re_lo, re_hi)) = real.split_at_mut_checked(half) else { return };
            let Some((im_lo, im_hi)) = imag.split_at_mut_checked(half) else { return };
            let even = re_lo.iter_mut().zip(im_lo);
            let odd = re_hi.iter_mut().zip(im_hi);
            for (j, ((u_re, u_im), (v_re, v_im))) in (0u32..).zip(even.zip(odd)) {
                let ang = sign * core::f32::consts::PI * (to_f32(j) / half_f);
                let c = cos(ang);
                let s = sin(ang);
                let t_re = *v_re * c - *v_im * s;
                let t_im = *v_re * s + *v_im * c;
                *v_re = *u_re - t_re;
                *v_im = *u_im - t_im;
                *u_re += t_re;
                *u_im += t_im;
            }
        }
    }
}

/// Exact $O(N^2)$ 128-point DFT reference oracle (`#![no_std]`, zero heap allocation).
///
/// Uses the same unnormalized sign convention as [`fft128_radix2_cpu`]:
/// $X[n] = \sum_{k=0}^{127} x[k] \, e^{\pm i \frac{2\pi}{128} k n}$ (`+` when `inverse == true`,
/// `-` when `inverse == false`).
pub fn dft128_reference_cpu(
    re: &[f32; 128],
    im: &[f32; 128],
    inverse: bool,
) -> ([f32; 128], [f32; 128]) {
    let mut out_re = [0.0f32; 128];
    let mut out_im = [0.0f32; 128];
    let sign: f32 = if inverse { 1.0 } else { -1.0 };
    let step_ang: f32 = sign * (core::f32::consts::TAU / 128.0);

    for (n, (dst_re, dst_im)) in (0u32..).zip(out_re.iter_mut().zip(&mut out_im)) {
        let mut sum_re = 0.0f32;
        let mut sum_im = 0.0f32;
        for (k, (&x_re, &x_im)) in (0u32..).zip(re.iter().zip(im)) {
            // Exact modular reduction mod 128 eliminates range-reduction drift for large `n * k`.
            let m = (n * k) & 127u32;
            let ang = step_ang * to_f32(m);
            let c = cos(ang);
            let s = sin(ang);
            sum_re += x_re * c - x_im * s;
            sum_im += x_re * s + x_im * c;
        }
        *dst_re = sum_re;
        *dst_im = sum_im;
    }
    (out_re, out_im)
}
