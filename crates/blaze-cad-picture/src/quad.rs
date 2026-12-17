//! 1-call 4-view studio contact sheet ([`quad_preview`]): auto-frames `Front`, `Right`, `Top`,
//! and `Iso` views of any field [`Tape`], renders each with studio CAD lighting, composites a
//! deterministic feature-edge ink overlay (silhouette + normal-crease detection), and assembles
//! the 2×2 studio sheet via [`crate::compose_grid`].
//!
//! Purely deterministic, `#![no_std]`, zero `unsafe`, zero `core::fmt`, zero `as` integer casts,
//! zero stored allocators, bounded loops (rules 11, 18, 25).

#![blaze::sans_io]

use blaze_cad_field::{Scratch, Tape, eval_grad};
use blaze_math::{Aabb3, Vec3};
use blaze_own::{Alloc, Vec};
use blaze_units::Length;

use crate::compare::compose_grid;
use crate::shade::quantize;
use crate::{
    Camera, Picture, PictureError, PictureOpts, Projection, RenderMode, Shading, StudioOpts, View, render,
};

/// One of the four canonical engineering views in a [`quad_preview`] 2×2 sheet.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum QuadView {
    /// Front elevation (looking from `-Y` toward `+Y`, `+Z` up).
    Front,
    /// Right elevation (looking from `+X` toward `-X`, `+Z` up).
    Right,
    /// Top plan (looking from `+Z` toward `-Z`, `+Y` up).
    Top,
    /// Isometric 3/4 view (looking from `(+1, -1, +0.85)` toward the model centre, `+Z` up).
    Iso,
}

/// Configuration for [`quad_preview`] (rule 83, zero stored allocators).
#[blaze::args]
#[derive(Clone, Copy, PartialEq)]
pub struct QuadOpts {
    /// Width of each individual view panel in pixels.
    pub panel_width: u32 = 256,
    /// Height of each individual view panel in pixels.
    pub panel_height: u32 = 256,
    /// Gutter width between panels in pixels.
    pub gap_px: u32 = 6,
    /// Background RGBA colour.
    pub background: [u8; 4] = [244, 246, 249, 255],
    /// Base RGB albedo of the solid.
    pub colour: [u8; 3] = [176, 186, 200],
    /// Studio lighting parameters applied to every panel.
    pub studio: StudioOpts = StudioOpts::DEFAULT,
    /// Deterministic supersampling per axis (`1` or `2`).
    pub supersample: u8 = 1,
    /// Composite crisp silhouette and crease feature-edge ink lines over each panel.
    pub ink_edges: bool = true,
    /// Ink line RGBA colour.
    pub ink_colour: [u8; 4] = [24, 28, 36, 255],
    /// Depth jump threshold as a fraction of bounding-box diagonal that triggers a silhouette edge.
    pub silhouette_threshold: f64 = 0.035,
    /// Minimum unit-normal dot product below which a surface crease triggers an ink edge (`cos(38°)`).
    pub crease_cos_threshold: f64 = 0.788,
    /// Maximum ray-march steps per pixel.
    pub most_steps: u32 = 4096,
}

fn finite_box(b: &Aabb3) -> bool {
    let lo = b.lo.to_array();
    let hi = b.hi.to_array();
    lo[0].is_finite()
        && lo[1].is_finite()
        && lo[2].is_finite()
        && hi[0].is_finite()
        && hi[1].is_finite()
        && hi[2].is_finite()
}

/// Auto-frames one canonical orthographic [`View`] (`Front`, `Right`, `Top`, or `Iso`) around
/// `bounds` with comfortable studio padding.
pub fn quad_view(bounds: &Aabb3, kind: QuadView, width: u32, height: u32) -> Result<View, PictureError> {
    if width == 0 || height == 0 {
        return Err(PictureError::Empty { width, height });
    }
    if bounds.is_empty() {
        return Err(PictureError::Empty { width: 0, height: 0 });
    }
    if !finite_box(bounds) {
        return Err(PictureError::Unbounded);
    }

    let (eye_dir_raw, up_raw) = match kind {
        QuadView::Front => (Vec3::new(0.0, -1.0, 0.0), [0.0, 0.0, 1.0]),
        QuadView::Right => (Vec3::new(1.0, 0.0, 0.0), [0.0, 0.0, 1.0]),
        QuadView::Top => (Vec3::new(0.0, 0.0, 1.0), [0.0, 1.0, 0.0]),
        QuadView::Iso => (Vec3::new(1.0, -1.0, 0.85), [0.0, 0.0, 1.0]),
    };

    let eye_dir = eye_dir_raw.normalized().unwrap_or(Vec3::new(0.0, -1.0, 0.0));
    let forward = -eye_dir;
    let up_hint = Vec3::new(up_raw[0], up_raw[1], up_raw[2]);
    let right = forward
        .cross(up_hint)
        .normalized()
        .unwrap_or(Vec3::new(1.0, 0.0, 0.0));
    let up = right.cross(forward);

    let center = bounds.center();
    let diag = (bounds.hi - bounds.lo).length().max(1e-6);

    // Project all 8 AABB corners into camera `(right, up)` to compute tight orthographic framing.
    let mut max_rx = 0.0f64;
    let mut max_ry = 0.0f64;
    let xs = [bounds.lo.x, bounds.hi.x];
    let ys = [bounds.lo.y, bounds.hi.y];
    let zs = [bounds.lo.z, bounds.hi.z];
    for &x in &xs {
        for &y in &ys {
            for &z in &zs {
                let rel = Vec3::new(x, y, z) - center;
                max_rx = max_rx.max(rel.dot(right).abs());
                max_ry = max_ry.max(rel.dot(up).abs());
            }
        }
    }

    let aspect = f64::from(width) / f64::from(height);
    let pad = 1.28;
    let ortho_h = (2.0 * max_ry).max((2.0 * max_rx) / aspect).max(1e-5) * pad;
    let eye = center + eye_dir * (2.5 * diag);

    // Length::m asserts a strict nanometre bound. Even finite input corners can
    // overflow it after framing, especially with a very narrow aspect ratio.
    let metres = [center.x, center.y, center.z, eye.x, eye.y, eye.z, ortho_h];
    if !metres.iter().all(|x| (x * 1e9).abs() < 9.223_372_036_854_775e18) {
        return Err(PictureError::Unbounded);
    }
    let view = View {
        eye: [Length::m(eye.x), Length::m(eye.y), Length::m(eye.z)],
        target: [Length::m(center.x), Length::m(center.y), Length::m(center.z)],
        up: up_raw,
        projection: Projection::Orthographic { height: Length::m(ortho_h) },
        width,
        height,
    };
    Camera::new(&view)?;
    Ok(view)
}

/// Composites deterministic silhouette (depth-jump / background boundary) and crease
/// (surface-normal discontinuity) feature-edge ink lines onto `pic` in place.
fn apply_ink_overlay(
    tape: &Tape<'_>,
    view: &View,
    pic: &mut Picture<'_>,
    o: &QuadOpts,
    diag: f64,
    scratch: Alloc<'_>,
) -> Result<(), PictureError> {
    let cam = Camera::new(view)?;
    let w = pic.width;
    let h = pic.height;
    let w_us = usize::try_from(w).map_err(|_| PictureError::Empty { width: w, height: h })?;
    let total = crate::frame_pixels(w, h, crate::MAX_FRAME_PIXELS)?;

    let mut normals: Vec<Option<Vec3>, Alloc<'_>> = Vec::try_with_capacity_in(total, scratch)?;
    let mut sc = Scratch::new(scratch);
    for py in 0..h {
        let row_base = usize::try_from(py).unwrap_or(0).saturating_mul(w_us);
        for px in 0..w {
            let idx = row_base.saturating_add(usize::try_from(px).unwrap_or(0));
            let d = pic.depth.get(idx).copied().unwrap_or(f64::INFINITY);
            let n = if d.is_finite() {
                let (origin, dir) = cam.ray(px, py);
                let hit_p = origin + dir * d;
                let (_, g) = eval_grad(tape, hit_p, &mut sc);
                g.normalized()
            } else {
                None
            };
            normals.try_push(n).map_err(|r| r.why)?;
        }
    }

    let depth_jump = (o.silhouette_threshold * diag).max(1e-6);
    let cos_thresh = o.crease_cos_threshold.clamp(-1.0, 1.0);
    let ink_alpha_base = f64::from(o.ink_colour[3]) / 255.0;
    let ink_r = f64::from(o.ink_colour[0]) / 255.0;
    let ink_g = f64::from(o.ink_colour[1]) / 255.0;
    let ink_b = f64::from(o.ink_colour[2]) / 255.0;

    for py in 0..h {
        let py_us = usize::try_from(py).unwrap_or(0);
        let row_base = py_us.saturating_mul(w_us);
        for px in 0..w {
            let px_us = usize::try_from(px).unwrap_or(0);
            let idx = row_base.saturating_add(px_us);
            let d = pic.depth.get(idx).copied().unwrap_or(f64::INFINITY);
            if !d.is_finite() {
                continue;
            }

            let mut edge_strength = 0.0f64;
            let n_here = normals.get(idx).copied().flatten();

            // Inspect 4-connected neighbors for silhouette and crease discontinuities.
            let neighbors: [Option<usize>; 4] = [
                if px > 0 { Some(idx - 1) } else { None },
                if px + 1 < w { Some(idx + 1) } else { None },
                if py > 0 { Some(idx - w_us) } else { None },
                if py + 1 < h { Some(idx + w_us) } else { None },
            ];
            for nb_opt in neighbors {
                let Some(nb_idx) = nb_opt else {
                    continue;
                };
                let nd = pic.depth.get(nb_idx).copied().unwrap_or(f64::INFINITY);
                if !nd.is_finite() {
                    // Outer silhouette boundary against background.
                    edge_strength = 1.0;
                    break;
                }
                if (nd - d).abs() > depth_jump {
                    // Internal occlusion silhouette edge.
                    edge_strength = 1.0;
                    break;
                }
                if let (Some(na), Some(nb)) = (n_here, normals.get(nb_idx).copied().flatten()) {
                    let dot = na.dot(nb);
                    if dot < cos_thresh {
                        let s = ((cos_thresh - dot) / 0.25).clamp(0.45, 1.0);
                        edge_strength = edge_strength.max(s);
                    }
                }
            }

            if edge_strength > 0.0 {
                let a = (edge_strength * ink_alpha_base).clamp(0.0, 1.0);
                let off = idx.saturating_mul(4);
                if let Some(px_slice) = pic.pixels.get_mut(off..off + 4) {
                    let r0 = f64::from(px_slice[0]) / 255.0;
                    let g0 = f64::from(px_slice[1]) / 255.0;
                    let b0 = f64::from(px_slice[2]) / 255.0;
                    let under = f64::from(px_slice[3]) / 255.0 * (1.0 - a);
                    let alpha = a + under;
                    if alpha.is_finite() && alpha > f64::EPSILON {
                        px_slice[0] = quantize((r0 * under + ink_r * a) / alpha);
                        px_slice[1] = quantize((g0 * under + ink_g * a) / alpha);
                        px_slice[2] = quantize((b0 * under + ink_b * a) / alpha);
                        px_slice[3] = quantize(alpha);
                    }
                }
            }
        }
    }

    Ok(())
}

/// Renders a deterministic 1-call 4-view (`Front`, `Right`, `Top`, `Iso`) studio sheet of `tape`
/// with optional feature-edge ink overlay, composed into a crisp 2×2 RGBA8 [`Picture`].
///
/// Call `.png(PngOpts { .. })` on the returned [`Picture`] to encode PNG bytes directly.
pub fn quad_preview<'a>(
    tape: &Tape<'_>,
    o: QuadOpts,
    alloc: Alloc<'a>,
    scratch: Alloc<'_>,
) -> Result<Picture<'a>, PictureError> {
    if o.panel_width == 0 || o.panel_height == 0 {
        return Err(PictureError::Empty { width: o.panel_width, height: o.panel_height });
    }
    // Check the complete bordered sheet before allocating any of its four panels.
    let extent = |side: u32| {
        2 * (u64::from(side) + 2 * u64::from(crate::PANEL_BORDER_PX)) + u64::from(o.gap_px)
    };
    let pixels = extent(o.panel_width).checked_mul(extent(o.panel_height))
        .ok_or(PictureError::TooManyPixels { pixels: u64::MAX, most: crate::MAX_FRAME_PIXELS })?;
    if pixels > crate::MAX_FRAME_PIXELS {
        return Err(PictureError::TooManyPixels { pixels, most: crate::MAX_FRAME_PIXELS });
    }
    let bounds = tape.aabb();
    if bounds.is_empty() {
        return Err(PictureError::Empty { width: 0, height: 0 });
    }
    if !finite_box(&bounds) {
        return Err(PictureError::Unbounded);
    }
    let diag = (bounds.hi - bounds.lo).length().max(1e-6);
    if !diag.is_finite()
        || (o.ink_edges && (!(o.silhouette_threshold * diag).is_finite() || !o.crease_cos_threshold.is_finite()))
    {
        return Err(PictureError::Unbounded);
    }

    let v_front = quad_view(&bounds, QuadView::Front, o.panel_width, o.panel_height)?;
    let v_right = quad_view(&bounds, QuadView::Right, o.panel_width, o.panel_height)?;
    let v_top = quad_view(&bounds, QuadView::Top, o.panel_width, o.panel_height)?;
    let v_iso = quad_view(&bounds, QuadView::Iso, o.panel_width, o.panel_height)?;

    let render_panel = |view: View| -> Result<Picture<'_>, PictureError> {
        let mut p = render(
            tape,
            view,
            PictureOpts {
                alloc: scratch,
                scratch,
                background: o.background,
                colour: o.colour,
                shading: Shading::Studio(o.studio),
                mode: RenderMode::Shaded,
                supersample: o.supersample,
                most_steps: o.most_steps,
                ..
            },
        )?;
        if o.ink_edges {
            apply_ink_overlay(tape, &view, &mut p, &o, diag, scratch)?;
        }
        Ok(p)
    };

    let front = render_panel(v_front)?;
    let right = render_panel(v_right)?;
    let top = render_panel(v_top)?;
    let iso = render_panel(v_iso)?;

    compose_grid(&[&front, &right, &top, &iso], 2, o.gap_px, o.background, alloc)
}
