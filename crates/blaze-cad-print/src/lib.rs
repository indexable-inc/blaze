//! Deterministic 3D printing DFM audit, hardware/material/insert catalogs, multi-objective
//! [`auto_orient`] optimizer, and per-face DFM severity heatmap PNG renderer.
//!
//! Pure `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, explicit [`Alloc`],
//! typed [`blaze_units`] quantities, zero `core::fmt`, zero `as` casts, zero stored-allocator
//! ADTs, and zero third-party dependencies.
//!
//! # Modules
//!
//! | module | what |
//! |---|---|
//! | [`profiles`] | `const` tables of 18 printer profiles (build volumes + exclusion zones), 9 material profiles, and M2..M6 brass heat-set insert specs |
//! | [`dfm`] | 9-check deterministic DFM audit ([`audit_dfm`], [`audit_dfm_verified`], [`audit_dfm_oriented`], [`audit_assembly_dfm`], [`audit_min_wall_sdf`]) returning [`DfmReport`] |
//! | [`orient`] | Multi-objective [`auto_orient`] evaluating 6 axis-aligned + principal face-normal orientations |
//! | [`heatmap`] | Per-face severity classification ([`classify_faces`]) and deterministic RGBA8 / PNG heatmap renderer ([`render_heatmap_rgba`], [`render_heatmap_png`]) |

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes, core_float_math, default_field_values)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

pub mod dfm;
pub mod heatmap;
pub mod orient;
pub mod profiles;

#[cfg(test)]
mod tests;

pub use dfm::{
    AmsEstimateCheck, BedPlacement, BridgeCeilingCheck, BuildVolumeCheck, ClearanceCheck, DfmOpts, DfmPlant, DfmReport,
    DfmSeverity, FloatingIslandsCheck, MinWallCheck, OverhangCheck, StabilityCheck, WatertightCheck, audit_assembly_dfm,
    audit_clearance_assembly_sdf, audit_dfm, audit_dfm_oriented, audit_dfm_planted, audit_dfm_verified, audit_min_wall_sdf,
};
pub use heatmap::{
    COLOR_FAIL, COLOR_PASS, COLOR_WARN, FaceAudit, FaceIssue, HeatmapOpts, classify_faces, classify_faces_oriented,
    face_colors_rgb, face_colors_rgba, render_heatmap_png, render_heatmap_rgba,
};
pub use orient::{OrientOpts, OrientPlant, OrientResult, OrientWeights, auto_orient, auto_orient_planted};
pub use profiles::{
    ExclusionZone, HEAT_SET_INSERTS, HeatSetInsertSpec, InsertSize, MATERIALS, MaterialId, MaterialProfile, PRINTERS,
    PrintProcess, PrinterId, PrinterProfile, find_material, find_printer, heat_set_insert, material_profile, printer_profile,
};

use blaze_cad::ModelError;
use blaze_cad_out::PngError;
use blaze_int::Int;
use blaze_own::{Alloc, AllocFailure, Vec};
use blaze_text::{Put, Show, Writes};

/// Resource bounds enforced across every walk in this crate (rule 18).
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PrintLimits {
    /// Maximum triangle count accepted in one audit or orientation search.
    pub most_triangles: u32,
    /// Maximum Z-slice layers used in floating-island and AMS sweeps.
    pub most_layers: u32,
    /// Maximum parts checked in one assembly clearance audit.
    pub most_parts: u32,
    /// Maximum wall-thickness sample rays cast in mesh-only wall checks.
    pub most_wall_samples: u32,
    /// Maximum candidate orientations evaluated by [`auto_orient`].
    pub most_orient_candidates: u32,
    /// Maximum pixels rendered in a heatmap image.
    pub most_heatmap_pixels: u64,
}

impl PrintLimits {
    /// Shipped bounds for production models.
    pub const SHIPPED: PrintLimits = PrintLimits {
        most_triangles: 1 << 22,
        most_layers: 4096,
        most_parts: 256,
        most_wall_samples: 4096,
        most_orient_candidates: 32,
        most_heatmap_pixels: 1 << 24,
    };
}

/// Typed failures returned by this crate; every variant names what failed and why (rule 3, 19).
#[derive(Clone, Copy, PartialEq)]
pub enum PrintError {
    /// An argument outside the accepted domain.
    Argument { function: &'static str, arg: &'static str, accepted: &'static str },
    /// Input mesh had zero triangles.
    EmptyMesh { function: &'static str },
    /// Input exceeded a configured [`PrintLimits`] cap.
    LimitExceeded { what: &'static str, got: u64, most: u64 },
    /// Per-face audit slice length did not match mesh triangle count.
    FaceAuditLength { want: usize, got: usize },
    /// Allocator refused an allocation.
    Alloc(AllocFailure),
    /// PNG encoding failed.
    Png(PngError),
    /// Underlying `blaze-cad` SDF check failed.
    Cad(ModelError),
}

impl From<AllocFailure> for PrintError {
    #[inline]
    fn from(e: AllocFailure) -> PrintError {
        PrintError::Alloc(e)
    }
}

impl From<PngError> for PrintError {
    #[inline]
    fn from(e: PngError) -> PrintError {
        PrintError::Png(e)
    }
}

impl From<ModelError> for PrintError {
    #[inline]
    fn from(e: ModelError) -> PrintError {
        PrintError::Cad(e)
    }
}

impl Show for PrintError {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            PrintError::Argument { function, arg, accepted } => {
                out.str("blaze-cad-print: ")
                    .str(function)
                    .str(": invalid ")
                    .str(arg)
                    .str(" (expected ")
                    .str(accepted)
                    .str(")");
            }
            PrintError::EmptyMesh { function } => {
                out.str("blaze-cad-print: ").str(function).str(": empty mesh (0 triangles)");
            }
            PrintError::LimitExceeded { what, got, most } => {
                out.str("blaze-cad-print: ")
                    .str(what)
                    .str(" exceeded cap (")
                    .int(got)
                    .str(" > ")
                    .int(most)
                    .str(")");
            }
            PrintError::FaceAuditLength { want, got } => {
                out.str("blaze-cad-print: face audit slice length mismatch (want ")
                    .int(want)
                    .str(", got ")
                    .int(got)
                    .str(")");
            }
            PrintError::Alloc(_) => {
                out.str("blaze-cad-print: allocator refused allocation");
            }
            PrintError::Png(_) => {
                out.str("blaze-cad-print: PNG encoding failed");
            }
            PrintError::Cad(_) => {
                out.str("blaze-cad-print: blaze-cad SDF check failed");
            }
        }
    }
}

// ---- Cast-free deterministic IEEE 754 conversion helpers ------------------------------------
//
// Adding 2^52 (4_503_599_627_370_496.0) to a finite f64 in [0, 2^51] aligns the unit bit to
// bit 0 of the mantissa with IEEE round-to-nearest-even, allowing exact extraction via
// `f64::to_bits()` without any `as` cast.

const MAGIC_TWO_52: f64 = 4_503_599_627_370_496.0;
const MAGIC_SIGNED_BIAS: f64 = 6_755_399_441_055_744.0; // 3 * 2^51
const MANTISSA_MASK_52: u64 = (1u64 << 52) - 1;
const SIGNED_OFFSET: i64 = 1i64 << 51;

/// Round a finite non-negative `f64` clamped to `[0, 255]` to `u8`, without `as`.
#[inline]
pub(crate) fn f64_to_u8_clamped(x: f64) -> u8 {
    if !x.is_finite() || x <= 0.0 {
        return 0;
    }
    if x >= 255.0 {
        return 255;
    }
    let rounded = (x + MAGIC_TWO_52).to_bits() & 0xFF;
    rounded.truncate_to::<u8>()
}

/// Floor a finite `f64` clamped to `[0, max_val]` (with `max_val <= u32::MAX`) to `u32`, without `as`.
#[inline]
pub(crate) fn f64_floor_to_u32(x: f64, max_val: u32) -> u32 {
    if !x.is_finite() || x <= 0.0 {
        return 0;
    }
    let f = core::f64::math::floor(x);
    let max_f = f64::from(max_val);
    if f >= max_f {
        return max_val;
    }
    let raw = (f + MAGIC_TWO_52).to_bits() & MANTISSA_MASK_52;
    raw.saturate::<u32>()
}

/// Ceil a finite positive `f64` clamped to `[1, max_val]` to `u32`, without `as`.
#[inline]
pub(crate) fn f64_ceil_to_u32(x: f64, max_val: u32) -> u32 {
    if !x.is_finite() || x <= 1.0 {
        return 1;
    }
    let c = core::f64::math::ceil(x);
    let max_f = f64::from(max_val);
    if c >= max_f {
        return max_val;
    }
    let raw = (c + MAGIC_TWO_52).to_bits() & MANTISSA_MASK_52;
    raw.saturate::<u32>().max(1)
}

/// Floor a finite `f64` clamped to `[min_val, max_val]` to `i32`, without `as`.
#[inline]
pub(crate) fn f64_floor_to_i32(x: f64, min_val: i32, max_val: i32) -> i32 {
    if !x.is_finite() {
        return min_val;
    }
    let f = core::f64::math::floor(x);
    let min_f = f64::from(min_val);
    let max_f = f64::from(max_val);
    if f <= min_f {
        return min_val;
    }
    if f >= max_f {
        return max_val;
    }
    let raw = (f + MAGIC_SIGNED_BIAS).to_bits() & MANTISSA_MASK_52;
    let signed = raw.cast_signed() - SIGNED_OFFSET;
    signed.saturate::<i32>()
}

/// Round a finite `f64` clamped to `[min_val, max_val]` to `i32`, without `as`.
#[inline]
pub(crate) fn f64_round_to_i32(x: f64, min_val: i32, max_val: i32) -> i32 {
    if !x.is_finite() {
        return min_val;
    }
    let r = core::f64::math::round_ties_even(x);
    let min_f = f64::from(min_val);
    let max_f = f64::from(max_val);
    if r <= min_f {
        return min_val;
    }
    if r >= max_f {
        return max_val;
    }
    let raw = (r + MAGIC_SIGNED_BIAS).to_bits() & MANTISSA_MASK_52;
    let signed = raw.cast_signed() - SIGNED_OFFSET;
    signed.saturate::<i32>()
}

/// Convert a `usize` count safely to `f64` (exact up to `u32::MAX`).
#[inline]
pub(crate) fn usize_to_f64(n: usize) -> f64 {
    f64::from(n.saturate::<u32>())
}

/// Saturating `usize -> u32` length conversion without `as`.
#[inline]
pub(crate) fn len_u32(n: usize) -> u32 {
    n.saturate::<u32>()
}

/// Push `val` into `v`, converting `Refused<T>` to `AllocFailure`.
#[inline]
pub(crate) fn push<T>(v: &mut Vec<T, Alloc<'_>>, val: T) -> Result<(), AllocFailure> {
    v.try_push(val).map_err(|r| r.why)
}

/// Allocate a vector of `len` copies of `val` in `alloc`.
pub(crate) fn filled<T: Copy>(len: usize, val: T, alloc: Alloc<'_>) -> Result<Vec<T, Alloc<'_>>, AllocFailure> {
    let mut v = Vec::new_in(alloc);
    v.try_reserve_exact(len)?;
    for _ in 0..len {
        v.try_push(val).map_err(|r| r.why)?;
    }
    Ok(v)
}
