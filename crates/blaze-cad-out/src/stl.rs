//! A binary STL writer (3D Systems Stereolithography Interface Specification) for 3D printing,
//! CNC and CAM fabrication.
//!
//! # Layout
//!
//! 1. An 80-byte fixed ASCII header beginning with `"blaze-cad binary stl"` (and the chosen unit
//!    and optional title, zero-padded to 80 bytes). It NEVER begins with `"solid "`, which breaks
//!    ASCII/binary STL auto-detectors in slicers and viewers.
//! 2. A little-endian `u32` triangle count `N`.
//! 3. `N` contiguous 50-byte facets, in triangle order:
//!    - outward unit face normal `[f32; 3]` computed in `f64` from `(v1 − v0) × (v2 − v0)`,
//!      normalized, narrowed to `f32`, and canonicalized (`−0.0 → +0.0`);
//!    - three counter-clockwise vertices `[f32; 3]` scaled into [`StlUnit`] and canonicalized
//!      (`−0.0 → +0.0`);
//!    - two-byte little-endian attribute byte count `0`.
//!
//! # Soundness and determinism
//!
//! Only a [`Verified`] mesh (closed, manifold, outward-oriented, finite, non-degenerate) can be
//! written. Every operation is deterministic IEEE arithmetic in triangle order, with no scratch
//! allocation and no `core::fmt`, so two exports of one mesh are byte-identical on every machine.

#![blaze::sans_io]

use blaze_cad_mesh::Verified;
use blaze_cad_mesh::geom::{P3, dot, narrow, plus_zeros, tri_normal, unit, wide};
use blaze_cad_mesh::ids::TriId;
use blaze_int::Int;
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, AllocFailure, LinearGuard, cap::Vec};

use crate::Limits;
use crate::plant::StlPlant;

/// Fixed binary STL header length in bytes.
pub const HEADER_BYTES: usize = 80;

/// Fixed size of one binary STL triangle facet in bytes (4 × 12 + 2).
pub const FACET_BYTES: usize = 50;

const HEADER_PREFIX: &[u8] = b"blaze-cad binary stl";

/// Length unit of the coordinates written into the binary STL.
///
/// STL carries no unit metadata in the binary container; most slicers and CAM tools interpret
/// coordinates as millimetres.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StlUnit {
    /// Millimetres (`m × 1000`): the slicer and CAM default.
    Millimetres,
    /// Metres (`m × 1`): exact stored `f32` coordinates.
    Metres,
}

impl StlUnit {
    /// Multiplier from metres to this unit.
    #[inline]
    pub const fn scale(self) -> f64 {
        match self {
            StlUnit::Millimetres => 1000.0,
            StlUnit::Metres => 1.0,
        }
    }

    fn tag(self) -> &'static [u8] {
        match self {
            StlUnit::Millimetres => b" (mm)",
            StlUnit::Metres => b" (m)",
        }
    }
}

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct StlOpts<'a, 't> {
    /// Optional ASCII title appended to the 80-byte header (truncated to fit; non-printable bytes
    /// replaced with spaces).
    pub title: &'t str,
    /// Coordinate unit written to each facet's vertices.
    pub unit: StlUnit,
    pub limits: Limits,
    pub alloc: Alloc<'a>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StlError {
    /// Output size exceeds `limits.most_stl_bytes` or the host address space.
    TooLarge { bytes: u64, most: u64 },
    /// Scaling exceeded f32 range or precision. Corner 2 closes the facet
    /// and detects rounding that collapses or reverses its orientation.
    Overflow { triangle: u32, corner: u8 },
    Alloc(AllocFailure),
}

impl From<AllocFailure> for StlError {
    fn from(e: AllocFailure) -> Self {
        Self::Alloc(e)
    }
}

/// Write `mesh` as a standard binary STL into `opts.alloc`.
pub fn stl<'a>(mesh: &Verified<'_>, opts: StlOpts<'a, '_>) -> Result<Vec<u8>, StlError> {
    stl_planted(mesh, opts, NoPlant)
}

/// [`stl`] with a planted bug, for the tests' controls.
pub fn stl_planted<'a>(
    mesh: &Verified<'_>,
    opts: StlOpts<'a, '_>,
    plant: impl Planted<StlPlant>,
) -> Result<Vec<u8>, StlError> {
    let view = mesh.view();
    let n_tris = view.triangle_count();
    let total_bytes = HEADER_BYTES.widen_to::<u64>() + 4 + u64::from(n_tris) * FACET_BYTES.widen_to::<u64>();
    if total_bytes > opts.limits.most_stl_bytes {
        return Err(StlError::TooLarge { bytes: total_bytes, most: opts.limits.most_stl_bytes });
    }
    let Ok(cap) = usize::try_from(total_bytes) else {
        return Err(StlError::TooLarge { bytes: total_bytes, most: usize::MAX.widen_to::<u64>() });
    };

    let mut out = crate::work_vec(cap, opts.alloc)?;

    // 1. Fixed 80-byte header.
    let mut header = [0u8; HEADER_BYTES];
    let separator: &[u8] = if opts.title.is_empty() { b"" } else { b": " };
    let title = [HEADER_PREFIX, opts.unit.tag(), separator, opts.title.as_bytes()];
    for (slot, &b) in header.iter_mut().zip(title.iter().copied().flatten()) {
        *slot = if (0x20..=0x7E).contains(&b) { b } else { b' ' };
    }
    if plant.has(StlPlant::SolidHeader) {
        for (slot, &b) in header.iter_mut().zip(b"solid ") {
            *slot = b;
        }
    }
    with alloc = opts.alloc { out.try_extend_from_slice(&header) }?;

    // 2. Little-endian u32 triangle count.
    let declared_tris = if plant.has(StlPlant::WrongTriCount) { n_tris.saturating_sub(1) } else { n_tris };
    with alloc = opts.alloc { out.try_extend_from_slice(&declared_tris.to_le_bytes()) }?;

    // 3. Facets: 50 bytes each.
    let scale = opts.unit.scale();
    let mut neg_zero_fired = false;

    for t in 0..n_tris {
        let mut corners = view.corners(TriId(t));
        if t == 0 && plant.has(StlPlant::FlipWinding) {
            let [a, b, c] = corners;
            corners = [a, c, b];
        }

        let mut verts: [P3; 3] = [[0.0; 3]; 3];
        for ((corner, &c), slot) in (0u8..3).zip(&corners).zip(&mut verts) {
            *slot = match opts.unit {
                StlUnit::Metres => plus_zeros(c),
                StlUnit::Millimetres => {
                    let scaled = narrow(wide(c).map(|v| v * scale));
                    if !scaled.iter().all(|x| x.is_finite()) {
                        return Err(StlError::Overflow { triangle: t, corner });
                    }
                    plus_zeros(scaled)
                }
            };
        }

        // The normal must describe the actual rounded facet.
        let [a, b, c] = verts.map(wide);
        let mut n = unit(tri_normal(a, b, c))
            .ok_or(StlError::Overflow { triangle: t, corner: 2 })?;
        if opts.unit == StlUnit::Millimetres {
            let [a, b, c] = corners.map(wide);
            let original = tri_normal(a, b, c);
            if dot(n, original) <= 0.0 {
                return Err(StlError::Overflow { triangle: t, corner: 2 });
            }
        }
        if t == 0 && plant.has(StlPlant::FlipNormal) {
            n = n.map(|x| -x);
        }
        let nf = plus_zeros(narrow(n));

        for x in nf {
            put_f32(&mut out, opts.alloc, x, plant.has(StlPlant::NegativeZero), &mut neg_zero_fired)?;
        }
        for v in verts {
            for x in v {
                put_f32(&mut out, opts.alloc, x, plant.has(StlPlant::NegativeZero), &mut neg_zero_fired)?;
            }
        }
        with alloc = opts.alloc { out.try_extend_from_slice(&0u16.to_le_bytes()) }?;
    }

    Ok(LinearGuard::dismiss(out))
}

#[inline]
fn put_f32(out: &mut Vec<u8>, alloc: Alloc<'_>, x: f32, plant_neg_zero: bool, fired: &mut bool) -> Result<(), AllocFailure> {
    let val = if plant_neg_zero && !*fired && x == 0.0 {
        *fired = true;
        -0.0f32
    } else {
        x
    };
    with alloc = alloc { out.try_extend_from_slice(&val.to_le_bytes()) }
}
