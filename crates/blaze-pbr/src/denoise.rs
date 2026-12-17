//! Deterministic Edge-Preserving G-Buffer À-Trous Wavelet Denoiser (`blaze-pbr`).
//!
//! Designed for physically-based path-traced and GI-rendered linear HDR framebuffers:
//! removes Monte Carlo shadow, GI, and rough-reflection variance while strictly preserving
//! sharp geometric silhouettes (`depth`), crease/normal-map edges (`normal`), high-frequency
//! CC0 texture detail (`albedo`), and bright HDR emissive light sources (`emissive_preserve`).
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, deterministic IEEE math,
//! explicit scratch allocator — reusable by any game engine, CAD previewer, or Flecs renderer.

#![blaze::sans_io]

use blaze_math::{exp, pow};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap};
#[cfg(test)]
use blaze_own::Vec;

use crate::bloom::frame_size;
use crate::tonemap::radiance;

/// Per-pixel G-buffer guidance data accompanying a linear HDR radiance buffer.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct GBufferPixel {
    /// Linear base surface albedo (or environment sky colour on misses) used to preserve
    /// crisp high-frequency texture edges (wood seams, mortar joints, rivets, mullions).
    pub albedo: [f32; 3],
    /// Unit world-space shading normal (`[0, 0, 0]` for background sky pixels).
    pub normal: [f32; 3],
    /// Linear ray hit distance in metres (`f64::INFINITY` for background sky).
    pub depth: f64,
    /// `0.0` = matte/diffuse, `1.0` = glass/mirror/emissive (reduces filter blur so mirror
    /// reflections and bright lamps stay razor crisp).
    pub preserve: f32,
}

impl GBufferPixel {
    pub const SKY: GBufferPixel = GBufferPixel {
        albedo: [0.0; 3],
        normal: [0.0; 3],
        depth: f64::INFINITY,
        preserve: 1.0,
    };

    // Invalid guides are barriers, just like sky. Keep headroom for relative
    // depth division and for the dot product of two unit normals in f32.
    fn guides_filter(&self) -> bool {
        (0.0..=f64::from(f32::MAX)).contains(&self.depth)
            && self.preserve.is_finite()
            && self.normal.iter().all(|v| v.abs() <= 2.0)
            && self.albedo.iter().all(|v| v.is_finite())
    }
}

/// Configuration for [`denoise_atrous`].
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct DenoiseOpts {
    /// Number of À-Trous wavelet iterations (`0` disables; `3` covers 15×15 effective support).
    pub passes: u8,
    /// Relative depth edge sensitivity (smaller = stricter silhouette preservation).
    pub sigma_depth: f64,
    /// Normal dot-product sharpness exponent (`32.0..=128.0`; higher = crisper bevels/normal maps).
    pub normal_power: f64,
    /// Linear albedo edge sensitivity (smaller = preserves finer texture detail like wood grain & rivets).
    pub sigma_albedo: f64,
    /// Luminance variance edge sensitivity (prevents blurring across crisp shadow boundaries).
    pub sigma_luma: f64,
    /// Suppress isolated 1-pixel Monte Carlo firefly spikes via 3×3 neighborhood clamping before filtering.
    pub firefly_clamp: bool,
}

impl DenoiseOpts {
    pub const DEFAULT: DenoiseOpts = DenoiseOpts {
        passes: 4,
        sigma_depth: 0.035,
        normal_power: 48.0,
        sigma_albedo: 0.055,
        sigma_luma: 0.95,
        firefly_clamp: true,
    };
}

const B3_KERNEL: [f64; 5] = [1.0 / 16.0, 4.0 / 16.0, 6.0 / 16.0, 4.0 / 16.0, 1.0 / 16.0];

#[inline]
fn luma([r, g, b]: [f64; 3]) -> f64 {
    0.2126 * r + 0.7152 * g + 0.0722 * b
}

/// Run a deterministic multi-pass Edge-Preserving À-Trous Wavelet Denoiser over linear HDR
/// radiance `hdr` (`width × height`) guided by `gbuf`, writing the denoised HDR result into
/// `hdr` in place (using `scratch` for ping-pong buffers). A frame size mismatch
/// reports `CapacityOverflow` before any mutation. Invalid guides exclude their
/// pixels from the wavelet filter, and nonfinite radiance contributes no light.
pub fn denoise_atrous(
    hdr: &mut [[f64; 3]],
    gbuf: &[GBufferPixel],
    width: u32,
    height: u32,
    opts: DenoiseOpts,
    scratch: Alloc<'_>,
) -> Result<(), AllocFailure> {
    let (w, h, n) = frame_size(width, height, hdr.len())?;
    if hdr.len() != n || gbuf.len() != n {
        return Err(AllocFailure::CapacityOverflow {
            what: "denoise HDR and G-buffer lengths must both equal width × height",
            len: n,
            additional: hdr.len().abs_diff(n).max(gbuf.len().abs_diff(n)),
        });
    }
    if opts.passes == 0 {
        return Ok(());
    }
    if w < 3 || h < 3 {
        for pixel in hdr.iter_mut() {
            *pixel = pixel.map(radiance);
        }
        return Ok(());
    }

    let mut tmp = LinearGuard::new(
        with alloc = scratch { cap::Vec::<[f64; 3]>::try_with_capacity(n) }?,
        move |v| v.drop_with(scratch),
    );
    for pixel in hdr.iter_mut() {
        *pixel = pixel.map(radiance);
        with alloc = scratch { tmp.try_push(*pixel) }.map_err(|r| r.why)?;
    }

    let short = || AllocFailure::CapacityOverflow {
        what: "incomplete denoise row",
        len: n,
        additional: w,
    };

    // Pass 0: Optional conservative 3×3 neighborhood firefly suppressor (only clamps isolated
    // non-emissive specular spikes > 4x the local 3×3 average!).
    if opts.firefly_clamp {
        for y in 1..(h - 1) {
            let row_above = hdr.get((y - 1) * w..y * w).ok_or_else(short)?;
            let row_mid = hdr.get(y * w..(y + 1) * w).ok_or_else(short)?;
            let row_below = hdr.get((y + 1) * w..(y + 2) * w).ok_or_else(short)?;
            let inner = y * w + 1..(y + 1) * w - 1;
            let gbuf_inner = gbuf.get(inner.clone()).ok_or_else(short)?;
            let tmp_inner = tmp.get_mut(inner).ok_or_else(short)?;
            for (((out_px, &gp), above), (mid, below)) in core::iter::zip(
                core::iter::zip(core::iter::zip(tmp_inner.iter_mut(), gbuf_inner.iter()), row_above.windows(3)),
                core::iter::zip(row_mid.windows(3), row_below.windows(3)),
            ) {
                if gp.preserve > 0.75 || !gp.guides_filter() {
                    continue;
                }
                if let (&[a0, a1, a2], &[m0, cp, m2], &[b0, b1, b2]) = (above, mid, below) {
                    let lp = luma(cp);
                    if lp < 0.8 {
                        continue;
                    }
                    let (sum_l, max_nb) =
                        [a0, a1, a2, m0, m2, b0, b1, b2].into_iter().fold((0.0f64, 0.0f64), |(sum_l, max_nb), nb| {
                            let nl = luma(nb);
                            (sum_l + nl, max_nb.max(nl))
                        });
                    let avg_l = sum_l * 0.125;
                    let cap = (avg_l * 3.5).max(max_nb * 1.35).max(1.2);
                    if lp > cap {
                        let s = cap / lp;
                        *out_px = cp.map(|c| c * s);
                    }
                }
            }
        }
        hdr.copy_from_slice(&tmp);
    }

    let max_sigma = f64::from(f32::MAX);
    let sigma_a = opts.sigma_albedo.max(1e-3).min(max_sigma);
    let sigma_d = opts.sigma_depth.max(1e-4).min(max_sigma);
    let sigma_l = opts.sigma_luma.max(1e-4).min(max_sigma);
    let normal_power = opts.normal_power.max(0.0).min(max_sigma);
    let inv_2sig_a = 1.0 / (2.0 * sigma_a * sigma_a);
    let inv_sig_d = 1.0 / sigma_d;
    let [_, _, center, _, _] = B3_KERNEL;
    let center_w = center * center;

    // Multi-scale À-Trous passes: two `step = 1` passes suppress 1-pixel Nyquist Monte Carlo
    // grain cleanly before dyadic widening (`2, 4, 8`) smooths wide soft shadow & GI penumbras.
    const STRIDES: [isize; 5] = [1, 1, 2, 4, 8];
    for (pass, step) in (0..opts.passes).zip(STRIDES) {
        // Slightly tighten luminance sensitivity on wider passes so contact shadows stay crisp.
        let sig_l = sigma_l * (1.0 - 0.12 * f64::from(pass)).max(0.20);
        let inv_sig_l = 1.0 / sig_l;
        let hdr_ro: &[[f64; 3]] = &*hdr;

        for (y, ((out_row, g_row), hdr_row)) in core::iter::zip(
            core::iter::zip(tmp.chunks_exact_mut(w), gbuf.chunks_exact(w)),
            hdr_ro.chunks_exact(w),
        )
        .enumerate()
        {
            let mut q_rows = [(g_row, hdr_row, 0.0, 0isize); 5];
            for (slot, (wy, ky)) in core::iter::zip(&mut q_rows, core::iter::zip(B3_KERNEL, -2isize..=2)) {
                let qy = y.saturating_add_signed(ky * step).min(h - 1);
                let row = qy * w..(qy + 1) * w;
                *slot = (gbuf.get(row.clone()).ok_or_else(short)?, hdr_ro.get(row).ok_or_else(short)?, wy, ky);
            }

            for (x, ((out_px, &gp), &cp)) in
                core::iter::zip(core::iter::zip(out_row.iter_mut(), g_row.iter()), hdr_row.iter()).enumerate()
            {
                // Never blur background sky or mirror/emissive surfaces!
                if !gp.guides_filter() || gp.preserve >= 0.92 {
                    *out_px = cp;
                    continue;
                }

                let lp = luma(cp);
                let luma_scale = lp.max(0.25);
                let dp = gp.depth.max(1e-3);
                let [nx, ny, nz] = gp.normal;
                let [ar, ag, ab] = gp.albedo;
                let preserve_scale = (1.0 - f64::from(gp.preserve)).clamp(0.0, 1.0);

                let (acc, w_sum) = q_rows.iter().fold(
                    (cp.map(|c| c * center_w), center_w),
                    |(acc, w_sum), &(gq_row, cq_row, wy, ky)| {
                        core::iter::zip(B3_KERNEL, -2isize..=2).fold((acc, w_sum), |(acc, w_sum), (wx, kx)| {
                            if kx == 0 && ky == 0 {
                                return (acc, w_sum);
                            }
                            let qx = x.saturating_add_signed(kx * step).min(w - 1);
                            let (gq, cq) = match gq_row.get(qx).zip(cq_row.get(qx)) {
                                Some((&guide, &colour)) => (guide, colour),
                                None => return (acc, w_sum),
                            };
                            if !gq.guides_filter() {
                                return (acc, w_sum);
                            }

                            // 1. Depth edge stopping (relative depth jump across silhouettes & balusters).
                            let rel_d = (gp.depth - gq.depth).abs() / dp;
                            if rel_d > sigma_d * 5.0 {
                                return (acc, w_sum);
                            }
                            let wd = exp(-rel_d * inv_sig_d);

                            // 2. Normal edge stopping (preserves bevels, 90° corners, and normal maps).
                            let [qx, qy, qz] = gq.normal;
                            let ndot = f64::from(nx * qx + ny * qy + nz * qz).clamp(0.0, 1.0);
                            if ndot < 0.72 {
                                return (acc, w_sum);
                            }
                            let wn = pow(ndot, normal_power);

                            // 3. Albedo edge stopping (preserves sharp wood grain, mortar, panel seams & rivets!).
                            let [qr, qg, qb] = gq.albedo;
                            let da0 = f64::from(ar) - f64::from(qr);
                            let da1 = f64::from(ag) - f64::from(qg);
                            let da2 = f64::from(ab) - f64::from(qb);
                            let da2_sum = da0 * da0 + da1 * da1 + da2 * da2;
                            let wa = exp(-da2_sum * inv_2sig_a);

                            // 4. Relative luminance stopping (preserves sharp direct sun shadow edges!).
                            let dl = (lp - luma(cq)).abs() / luma_scale;
                            let wl = exp(-dl * inv_sig_l);

                            let k_w = wy * wx;
                            let w_tot = k_w * wd * wn * wa * wl * preserve_scale;
                            let [r, g, b] = acc;
                            let [cr, cg, cb] = cq;
                            ([r + cr * w_tot, g + cg * w_tot, b + cb * w_tot], w_sum + w_tot)
                        })
                    },
                );

                let inv_w = 1.0 / w_sum;
                *out_px = acc.map(|c| c * inv_w);
            }
        }
        hdr.copy_from_slice(&tmp);
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::heap;

    use super::*;

    #[test]
    fn firefly_clamp_suppresses_isolated_spike_and_preserves_sky() {
        let h = heap().alloc();
        let w = 5u32;
        let ht = 5u32;
        let n = (w * ht) as usize;
        let mut hdr = Vec::from_elem_in([0.2, 0.2, 0.2], n, h);
        let mut gbuf = Vec::from_elem_in(
            GBufferPixel { albedo: [0.5; 3], normal: [0.0, 0.0, 1.0], depth: 2.0, preserve: 0.0 },
            n,
            h,
        );
        // Isolated firefly at center (2, 2) and sky pixel at (0, 0).
        hdr[12] = [20.0, 20.0, 20.0];
        hdr[0] = [5.0, 6.0, 7.0];
        gbuf[0] = GBufferPixel::SKY;

        denoise_atrous(
            &mut hdr,
            &gbuf,
            w,
            ht,
            DenoiseOpts { passes: 1, firefly_clamp: true, ..DenoiseOpts::DEFAULT },
            h,
        )
        .unwrap();

        assert!(hdr[12][0] < 2.0, "isolated firefly must be clamped: {:?}", hdr[12]);
        assert_eq!(hdr[0], [5.0, 6.0, 7.0], "sky pixel must remain untouched");
    }
}
