//! GPU intrinsics: fragment-quad derivatives, `discard`, and 2D texture sampling/loading.
//!
//! On the device, the backend lowers each function by its path. On the host:
//! - [`Texture2d::sample`], [`Texture2d::sample_level`] and [`Texture2d::load`] execute real
//!   RGBA32F mip-chain filtering (`Nearest`, bilinear/trilinear `Linear`, `ClampToEdge`, `Repeat`,
//!   `MirroredRepeat`) against slice-backed textures with zero heap allocations.
//! - A standalone [`dpdx`], [`dpdy`] or [`fwidth`] call has only one host value, so it
//!   models a uniform quad. Use [`crate::cpu::QuadCtx`] for varying lane values.
//!   Return [`discard()`] from a CPU fragment callback to drop the current lane.

#![forbid(unsafe_code)]

use crate::cpu::{FragOutcome, QuadDeriv};
use crate::entry::{AddressMode, Filter, Sampler, Texture2d};
use crate::math::{floor, fract, lerp};
use crate::vec::{IVec2, Vec2, Vec4};

/// How fast `v` changes across the quad, in x (screen-space derivative `dfdx`).
#[inline(never)]
pub fn dpdx<T: QuadDeriv>(v: T) -> T {
    v.sub_deriv(v)
}

/// How fast `v` changes across the quad, in y (screen-space derivative `dfdy`).
#[inline(never)]
pub fn dpdy<T: QuadDeriv>(v: T) -> T {
    v.sub_deriv(v)
}

/// `abs(dpdx(v)) + abs(dpdy(v))` (screen-space filter width).
#[inline(never)]
pub fn fwidth<T: QuadDeriv>(v: T) -> T {
    let delta = v.sub_deriv(v).abs_deriv();
    delta.add_deriv(delta)
}

/// Drop this fragment (`discard_fragment()` in MSL, `discard` in WGSL).
#[inline(never)]
#[must_use = "return the discard outcome from the CPU fragment callback"]
pub fn discard() -> FragOutcome {
    FragOutcome::Discard
}

#[inline]
fn wrap_uv(u: f32, mode: AddressMode) -> f32 {
    match mode {
        AddressMode::ClampToEdge => u.clamp(0.0, 1.0),
        AddressMode::Repeat => fract(u),
        AddressMode::MirroredRepeat => {
            let t = fract(u * 0.5) * 2.0;
            if t > 1.0 { 2.0 - t } else { t }
        }
    }
}

#[inline]
fn wrap_texel(idx: i64, size: u32, mode: AddressMode) -> usize {
    let n = i64::from(size);
    match mode {
        AddressMode::ClampToEdge => idx.clamp(0, n - 1) as usize,
        AddressMode::Repeat => idx.rem_euclid(n) as usize,
        AddressMode::MirroredRepeat => {
            let period = 2 * n;
            let m = idx.rem_euclid(period);
            if m < n { m as usize } else { (period - 1 - m) as usize }
        }
    }
}

fn sample_mip(tex: &Texture2d, smp: &Sampler, uv: Vec2, level: u32) -> Vec4 {
    let (w, h, data) = tex.mip_slice(level);
    if w == 0 || h == 0 {
        return Vec4::splat(0.0);
    }
    let stride = w as usize;
    // Reduce before scaling: even a finite repeated coordinate can overflow
    // in texel space, losing both the wrap phase and the interpolation weight.
    let u = wrap_uv(uv.x, smp.address_u);
    let v = wrap_uv(uv.y, smp.address_v);
    match smp.filter {
        Filter::Nearest => {
            let ix = (floor(u * (w as f32)) as u32).min(w - 1) as usize;
            let iy = (floor(v * (h as f32)) as u32).min(h - 1) as usize;
            Texture2d::texel(data, stride, ix, iy)
        }
        Filter::Linear => {
            let x = u * (w as f32) - 0.5;
            let y = v * (h as f32) - 0.5;
            let x0_f = floor(x);
            let y0_f = floor(y);
            let fx = (x - x0_f).clamp(0.0, 1.0);
            let fy = (y - y0_f).clamp(0.0, 1.0);
            let ix0 = x0_f as i64;
            let iy0 = y0_f as i64;

            let x0 = wrap_texel(ix0, w, smp.address_u);
            let x1 = wrap_texel(ix0.saturating_add(1), w, smp.address_u);
            let y0 = wrap_texel(iy0, h, smp.address_v);
            let y1 = wrap_texel(iy0.saturating_add(1), h, smp.address_v);

            let c00 = Texture2d::texel(data, stride, x0, y0);
            let c10 = Texture2d::texel(data, stride, x1, y0);
            let c01 = Texture2d::texel(data, stride, x0, y1);
            let c11 = Texture2d::texel(data, stride, x1, y1);

            let top = lerp(c00, c10, fx);
            let bot = lerp(c01, c11, fx);
            lerp(top, bot, fy)
        }
    }
}

impl Texture2d {
    /// The texture filtered at `uv` (0 to 1). On the device the mip level is
    /// chosen from the quad's derivatives; on the host it samples mip 0 with `smp`.
    #[inline(never)]
    pub fn sample(&self, smp: &Sampler, uv: Vec2) -> Vec4 {
        self.sample_level(smp, uv, 0.0)
    }

    /// The texture filtered at `uv` at explicit mip `level`. Supports bilinear and
    /// trilinear filtering across mip levels on the host. Nonfinite coordinates
    /// and NaN mip levels return zero. Infinite levels clamp to the mip range.
    #[inline(never)]
    pub fn sample_level(&self, smp: &Sampler, uv: Vec2, level: f32) -> Vec4 {
        if !uv.x.is_finite() || !uv.y.is_finite() || level.is_nan() {
            return Vec4::splat(0.0);
        }
        let max_mip = self.mip_levels().saturating_sub(1);
        let clamped = level.clamp(0.0, max_mip as f32);
        match smp.filter {
            Filter::Nearest => {
                let mip = crate::math::round(clamped) as u32;
                sample_mip(self, smp, uv, mip)
            }
            Filter::Linear => {
                let l0 = floor(clamped) as u32;
                let l1 = l0.saturating_add(1).min(max_mip);
                let frac_l = clamped - (l0 as f32);
                let c0 = sample_mip(self, smp, uv, l0);
                if l0 == l1 || frac_l == 0.0 {
                    c0
                } else {
                    let c1 = sample_mip(self, smp, uv, l1);
                    lerp(c0, c1, frac_l)
                }
            }
        }
    }

    /// The texel at `at` of mip `level`, unfiltered. Out-of-bounds coordinates
    /// return `Vec4::splat(0.0)`, matching Metal/WGSL/D3D12 robust texel load semantics.
    #[inline(never)]
    pub fn load(&self, at: IVec2, level: u32) -> Vec4 {
        if level >= self.mip_levels() {
            return Vec4::splat(0.0);
        }
        let (w, h, data) = self.mip_slice(level);
        if at.x < 0 || at.y < 0 || at.x as u32 >= w || at.y as u32 >= h {
            return Vec4::splat(0.0);
        }
        Texture2d::texel(data, w as usize, at.x as usize, at.y as usize)
    }
}

#[cfg(test)]
#[test]
fn linear_repeat_reduces_huge_coordinates_before_texel_scaling() {
    let pixels = [Vec4::splat(1.0), Vec4::splat(3.0)];
    let tex = Texture2d::from_rgba32f(2, 1, &pixels);
    let smp = Sampler::new(Filter::Linear, AddressMode::Repeat);
    assert_eq!(tex.sample(&smp, Vec2::splat(f32::MAX)), Vec4::splat(2.0));
    assert_eq!(tex.sample(&smp, Vec2::splat(f32::INFINITY)), Vec4::splat(0.0));
    assert_eq!(tex.sample_level(&smp, Vec2::splat(0.0), f32::NAN), Vec4::splat(0.0));
}
