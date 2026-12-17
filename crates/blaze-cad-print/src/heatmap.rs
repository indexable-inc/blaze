//! Deterministic per-face DFM severity heatmap classifier, RGB/RGBA color buffers, software
//! Z-buffered orthographic renderer, and deterministic PNG encoder (`blaze-cad-out::png`).
//!
//! Color legend:
//! - **Green** (`COLOR_PASS`): no detected face issue
//! - **Amber** (`COLOR_WARN`): moderate overhang or thin wall warning
//! - **Red** (`COLOR_FAIL`): thin wall failure, floating island, unsupported ceiling, severe overhang, or volume violation
//!
//! Each returned vector belongs to the supplied output allocator. Call
//! `drop_with(alloc)` on it, or place it under a [`LinearGuard`] before further fallible work.

#![blaze::sans_io]

use blaze_cad_mesh::MeshView;
use blaze_cad_out::{Image, Limits as OutLimits, PngKind, PngOpts, png_planted};
use blaze_deflate::Level;
use blaze_int::{Int, idx};
use blaze_math::{Mat3, Vec3};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec, planted::NoPlant};
use blaze_text::{Put, Show, Writes};

use crate::dfm::{
    DfmOpts, DfmSeverity, detect_bridges_and_ceilings_faces, detect_floating_islands_faces, effective_layer_height_m,
    boxes_overlap, measure_face_wall_m, mesh_point, overhang_degrees, validate_opts, validate_rotation, wall_severity,
    with_tri_geom, with_triangle_adjacency,
};
use crate::{MAX_VERTICES, PrintError, PrintLimits, f64_floor_to_i32, f64_to_u8_clamped, filled, push, work_vec};

/// No detected face issue: emerald green RGBA8.
pub const COLOR_PASS: [u8; 4] = [46, 204, 113, 255];
/// Moderate overhang or thin wall warning: amber RGBA8.
pub const COLOR_WARN: [u8; 4] = [245, 166, 35, 255];
/// Thin wall failure, floating island, unsupported ceiling, severe overhang, or volume violation: crimson red RGBA8.
pub const COLOR_FAIL: [u8; 4] = [231, 76, 60, 255];

/// Primary DFM finding assigned to one mesh triangle.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FaceIssue {
    Pass,
    ThinWall,
    ModerateOverhang,
    SevereOverhang,
    UnsupportedCeiling,
    FloatingIsland,
    OutOfVolume,
    ExclusionZone,
}

impl Show for FaceIssue {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            FaceIssue::Pass => out.str("pass"),
            FaceIssue::ThinWall => out.str("thin_wall"),
            FaceIssue::ModerateOverhang => out.str("moderate_overhang"),
            FaceIssue::SevereOverhang => out.str("severe_overhang"),
            FaceIssue::UnsupportedCeiling => out.str("unsupported_ceiling"),
            FaceIssue::FloatingIsland => out.str("floating_island"),
            FaceIssue::OutOfVolume => out.str("out_of_volume"),
            FaceIssue::ExclusionZone => out.str("exclusion_zone"),
        };
    }
}

/// Per-face DFM classification and severity color.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FaceAudit {
    pub severity: DfmSeverity,
    pub issue: FaceIssue,
    pub rgba: [u8; 4],
}

impl FaceAudit {
    #[inline]
    pub const fn new(severity: DfmSeverity, issue: FaceIssue) -> FaceAudit {
        let rgba = match severity {
            DfmSeverity::Pass => COLOR_PASS,
            DfmSeverity::Warn => COLOR_WARN,
            DfmSeverity::Fail => COLOR_FAIL,
        };
        FaceAudit { severity, issue, rgba }
    }
}

/// Rendering options for [`render_heatmap_rgba`] and [`render_heatmap_png`] (no stored allocator).
#[blaze::args]
#[derive(Clone, Copy, PartialEq)]
pub struct HeatmapOpts {
    pub width: u32 = 512,
    pub height: u32 = 512,
    /// Direction from the model center toward the orthographic camera (`+Z` is build-plate up).
    pub camera_dir: [f64; 3] = [1.0, -1.0, 0.75],
    /// Background RGBA8 clear color.
    pub background: [u8; 4] = [24, 26, 32, 255],
    /// Orientation rotation applied to the mesh before projection.
    pub rotation: Mat3 = Mat3::IDENTITY,
    /// PNG zlib compression level.
    pub compression: Level = Level::Default,
    /// May lower the shipped pixel bound.
    pub most_pixels: u64 = PrintLimits::SHIPPED.most_heatmap_pixels,
}

/// Classify every triangle in `view` with its worst DFM severity and heatmap RGBA8 color.
/// Wall checks require a sample budget covering the mesh. Set `most_wall_samples` to zero
/// to explicitly request a heatmap without wall checks. A ray missing an opposing
/// face supplies no wall finding. The aggregate audit warns if all rays miss.
pub fn classify_faces(
    view: MeshView<'_>,
    opts: DfmOpts<'_, '_>,
    alloc: Alloc<'_>,
    scratch: Alloc<'_>,
) -> Result<Vec<FaceAudit>, PrintError> {
    classify_faces_oriented(view, Mat3::IDENTITY, opts, alloc, scratch)
}

/// Classify every triangle in `view` under orientation `rotation`.
pub fn classify_faces_oriented(
    view: MeshView<'_>,
    rotation: Mat3,
    opts: DfmOpts<'_, '_>,
    alloc: Alloc<'_>,
    scratch: Alloc<'_>,
) -> Result<Vec<FaceAudit>, PrintError> {
    validate_opts("classify_faces", &view, &opts)?;

    let check_walls = opts.limits.most_wall_samples != 0;
    if check_walls && view.triangle_count() > opts.limits.most_wall_samples {
        return Err(PrintError::LimitExceeded {
            what: "heatmap wall samples",
            got: u64::from(view.triangle_count()),
            most: u64::from(opts.limits.most_wall_samples),
        });
    }
    with_tri_geom(&view, rotation, opts.bed_placement, opts.printer, check_walls, scratch, |geom| {
        with_triangle_adjacency(&view, scratch, |adj| {
            let layer_h_m = effective_layer_height_m(&opts);
            let plate_tol_m = opts.plate_tolerance.as_m().max(0.0);

            let (_, is_island) = detect_floating_islands_faces(
                &geom,
                &adj,
                opts.material,
                layer_h_m,
                plate_tol_m,
                opts.limits.most_layers,
                scratch,
            )?;
            let (_, is_unsupported_ceiling) =
                detect_bridges_and_ceilings_faces(&geom, &adj, opts.material, plate_tol_m, scratch)?;

            let [width, depth, height] = opts.printer.build_volume.map(|d| d.as_m());
            let plate_z = plate_tol_m;
            let max_deg = opts.material.max_overhang.as_degrees();
            let min_wall_m = opts.material.min_wall.as_m();

            for got in [is_island.len(), is_unsupported_ceiling.len(), geom.normals.len()] {
                if got != geom.len() {
                    return Err(PrintError::FaceAuditLength { want: geom.len(), got });
                }
            }
            let mut out = work_vec(geom.len(), alloc)?;
            let flags = is_island.iter().zip(is_unsupported_ceiling.iter());
            for (t, (normal, (&island, &ceiling))) in geom.normals.iter().zip(flags).enumerate() {
                let [tmin, tmax] = geom.bounds(t)?;

                let out_of_vol = tmin.x < -1e-7
                    || tmin.y < -1e-7
                    || tmin.z < -1e-7
                    || tmax.x > width + 1e-7
                    || tmax.y > depth + 1e-7
                    || tmax.z > height + 1e-7;
                if out_of_vol {
                    push(alloc, &mut out, FaceAudit::new(DfmSeverity::Fail, FaceIssue::OutOfVolume))?;
                    continue;
                }

                if opts.printer.exclusion_zones.iter().any(|zone| {
                    let [zmin, zmax] = zone.bounds_m();
                    boxes_overlap(tmin, tmax, zmin, zmax)
                }) {
                    push(alloc, &mut out, FaceAudit::new(DfmSeverity::Fail, FaceIssue::ExclusionZone))?;
                    continue;
                }

                if !opts.material.self_supporting_powder && island {
                    push(alloc, &mut out, FaceAudit::new(DfmSeverity::Fail, FaceIssue::FloatingIsland))?;
                    continue;
                }

                if !opts.material.self_supporting_powder && ceiling {
                    push(alloc, &mut out, FaceAudit::new(DfmSeverity::Fail, FaceIssue::UnsupportedCeiling))?;
                    continue;
                }

                let mut audit = FaceAudit::new(DfmSeverity::Pass, FaceIssue::Pass);
                if !opts.material.self_supporting_powder && tmax.z > plate_z && normal.z < 0.0 {
                    let deg = overhang_degrees(normal.z);
                    if deg > max_deg + 10.0 {
                        push(alloc, &mut out, FaceAudit::new(DfmSeverity::Fail, FaceIssue::SevereOverhang))?;
                        continue;
                    }
                    if deg > max_deg + 0.5 {
                        audit = FaceAudit::new(DfmSeverity::Warn, FaceIssue::ModerateOverhang);
                    }
                }

                if check_walls {
                    if let Some(wall_m) = measure_face_wall_m(&geom, t)? {
                        let severity = wall_severity(wall_m, min_wall_m);
                        if severity > audit.severity {
                            audit = FaceAudit::new(severity, FaceIssue::ThinWall);
                        }
                    }
                }

                push(alloc, &mut out, audit)?;
            }

            Ok(LinearGuard::dismiss(out))
        })
    })
}

/// Extract a flat per-face RGB8 color buffer (`3` bytes per triangle) from `audits`.
pub fn face_colors_rgb(audits: &[FaceAudit], alloc: Alloc<'_>) -> Result<Vec<[u8; 3]>, PrintError> {
    face_colors(audits, alloc, |[r, g, b, _]| [r, g, b])
}

/// Extract a flat per-face RGBA8 color buffer (`4` bytes per triangle) from `audits`.
pub fn face_colors_rgba(audits: &[FaceAudit], alloc: Alloc<'_>) -> Result<Vec<[u8; 4]>, PrintError> {
    face_colors(audits, alloc, |rgba| rgba)
}

fn face_colors<const N: usize>(
    audits: &[FaceAudit],
    alloc: Alloc<'_>,
    color: impl Fn([u8; 4]) -> [u8; N],
) -> Result<Vec<[u8; N]>, PrintError> {
    check_face_count(audits.len())?;
    let mut out = work_vec(audits.len(), alloc)?;
    for a in audits {
        push(alloc, &mut out, color(a.rgba))?;
    }
    Ok(LinearGuard::dismiss(out))
}

fn check_face_count(count: usize) -> Result<(), PrintError> {
    let most = PrintLimits::SHIPPED.most_triangles;
    if count > idx(most) {
        return Err(PrintError::LimitExceeded {
            what: "heatmap faces", got: count.widen_to::<u64>(), most: u64::from(most),
        });
    }
    Ok(())
}

/// Deterministically rasterize `view` colored by `audits` into a row-major RGBA8 pixel buffer
/// (`width * height * 4` bytes).
pub fn render_heatmap_rgba(
    view: MeshView<'_>,
    audits: &[FaceAudit],
    opts: HeatmapOpts,
    alloc: Alloc<'_>,
    scratch: Alloc<'_>,
) -> Result<Vec<u8>, PrintError> {
    let tcount = view.triangles().len();
    if tcount == 0 {
        return Err(PrintError::EmptyMesh { function: "render_heatmap_rgba" });
    }
    if audits.len() != tcount {
        return Err(PrintError::FaceAuditLength { want: tcount, got: audits.len() });
    }
    check_face_count(tcount)?;
    let vcount = view.positions().len();
    if vcount > idx(MAX_VERTICES) {
        return Err(PrintError::LimitExceeded {
            what: "heatmap vertices", got: vcount.widen_to::<u64>(), most: u64::from(MAX_VERTICES),
        });
    }
    if opts.width == 0 || opts.height == 0 || opts.width > 0x7fff_ffff || opts.height > 0x7fff_ffff {
        return Err(PrintError::Argument {
            function: "render_heatmap_rgba",
            arg: "width/height",
            accepted: "positive dimensions fitting signed 32-bit raster coordinates",
        });
    }
    // Two u32 dimensions multiply exactly in u64.
    let pixel_count = u64::from(opts.width) * u64::from(opts.height);
    // The f64 depth buffer is the larger allocation. Its slice byte bound also
    // proves that row offsets and every RGBA index through 4 * npix - 1 fit.
    let most = opts.most_pixels.min(PrintLimits::SHIPPED.most_heatmap_pixels).min((isize::MAX / 8).saturate::<u64>());
    if pixel_count > most {
        return Err(PrintError::LimitExceeded { what: "heatmap pixels", got: pixel_count, most });
    }
    // The checked byte bound above makes this conversion exact.
    let npix = pixel_count.truncate_to::<usize>();

    // Build orthonormal camera basis from `camera_dir` looking at mesh bounding-box center.
    validate_rotation(opts.rotation)?;
    let bad_camera = PrintError::Argument {
        function: "render_heatmap_rgba",
        arg: "camera_dir",
        accepted: "a finite nonzero direction",
    };
    let magnitude = Vec3::from_array(opts.camera_dir).abs().max_component();
    if !opts.camera_dir.iter().all(|x| x.is_finite()) || magnitude <= 0.0 {
        return Err(bad_camera);
    }
    let fwd = Vec3::from_array(opts.camera_dir.map(|x| x / magnitude)).normalized().ok_or(bad_camera)?;
    let world_up = if fwd.z.abs() < 0.95 { Vec3::new(0.0, 0.0, 1.0) } else { Vec3::new(0.0, 1.0, 0.0) };
    let right = world_up.cross(fwd).normalized().ok_or(bad_camera)?;
    let up = fwd.cross(right);

    // Transform positions once and measure orthographic projection bounds.
    let mut cam_pts = work_vec::<Vec3>(vcount, scratch)?;
    for &p in view.positions() {
        let wp = opts.rotation.apply(mesh_point(p));
        push(scratch, &mut cam_pts, Vec3::new(wp.dot(right), wp.dot(up), wp.dot(fwd)))?;
    }
    // Frame the same indexed surface that the printer places on the plate.
    let mut min_x = f64::INFINITY;
    let mut max_x = f64::NEG_INFINITY;
    let mut min_y = f64::INFINITY;
    let mut max_y = f64::NEG_INFINITY;
    let camera_point = |i| cam_pts.get(idx(i)).copied().ok_or(PrintError::Argument {
        function: "render_heatmap_rgba",
        arg: "triangles",
        accepted: "indices into mesh positions",
    });
    for &i in view.triangles().iter().flatten() {
        let p = camera_point(i)?;
        min_x = min_x.min(p.x);
        max_x = max_x.max(p.x);
        min_y = min_y.min(p.y);
        max_y = max_y.max(p.y);
    }

    let span_x = (max_x - min_x).max(1e-6);
    let span_y = (max_y - min_y).max(1e-6);
    let wf = f64::from(opts.width);
    let hf = f64::from(opts.height);
    let scale = (0.84 * wf / span_x).min(0.84 * hf / span_y);
    let mid_x = 0.5 * (min_x + max_x);
    let mid_y = 0.5 * (min_y + max_y);

    let mut rgba = work_vec(npix * 4, alloc)?;
    for _ in 0..npix {
        with alloc = alloc { rgba.try_extend_from_slice(&opts.background) }?;
    }

    let mut zbuf = filled::<f64>(npix, f64::NEG_INFINITY, scratch)?;

    let light_dir = Vec3::new(0.35, 0.55, 0.75).normalized().unwrap_or(Vec3::new(0.0, 0.0, 1.0));
    let w_i32 = opts.width.saturate::<i32>();
    let h_i32 = opts.height.saturate::<i32>();
    let w_usize = idx(opts.width);

    let bad_pixel = PrintError::Argument {
        function: "render_heatmap_rgba",
        arg: "pixel",
        accepted: "raster coordinates inside the image",
    };
    for (&[ia, ib, ic], audit) in view.triangles().iter().zip(audits) {
        let a = camera_point(ia)?;
        let b = camera_point(ib)?;
        let c = camera_point(ic)?;

        // Screen coordinates: +X right, +Y down.
        let sx0 = (a.x - mid_x) * scale + 0.5 * wf;
        let sy0 = 0.5 * hf - (a.y - mid_y) * scale;
        let sx1 = (b.x - mid_x) * scale + 0.5 * wf;
        let sy1 = 0.5 * hf - (b.y - mid_y) * scale;
        let sx2 = (c.x - mid_x) * scale + 0.5 * wf;
        let sy2 = 0.5 * hf - (c.y - mid_y) * scale;

        let area2 = edge_fn(sx0, sy0, sx1, sy1, sx2, sy2);
        if !area2.is_finite() || area2.abs() <= 1e-9 {
            continue;
        }
        let inv_area = 1.0 / area2;

        // Modulate severity RGB with subtle deterministic Lambertian shading so 3D form is legible.
        let cam_n = (b - a).cross(c - a).normalized().unwrap_or(Vec3::new(0.0, 0.0, 1.0));
        let ndotl = cam_n.dot(light_dir).abs();
        let shade = 0.52 + 0.48 * ndotl;
        let [red, green, blue, alpha] = audit.rgba;
        let shaded = [
            f64_to_u8_clamped(f64::from(red) * shade),
            f64_to_u8_clamped(f64::from(green) * shade),
            f64_to_u8_clamped(f64::from(blue) * shade),
            alpha,
        ];

        let min_px = f64_floor_to_i32(sx0.min(sx1).min(sx2), 0, w_i32 - 1);
        let max_px = f64_floor_to_i32(sx0.max(sx1).max(sx2), 0, w_i32 - 1);
        let min_py = f64_floor_to_i32(sy0.min(sy1).min(sy2), 0, h_i32 - 1);
        let max_py = f64_floor_to_i32(sy0.max(sy1).max(sy2), 0, h_i32 - 1);

        let sign = if area2 > 0.0 { 1.0 } else { -1.0 };
        for py in min_py..=max_py {
            let cy_p = f64::from(py) + 0.5;
            let row_off = idx(py.saturate::<u32>()) * w_usize;
            for px in min_px..=max_px {
                let cx_p = f64::from(px) + 0.5;
                let w0 = edge_fn(sx1, sy1, sx2, sy2, cx_p, cy_p) * sign;
                let w1 = edge_fn(sx2, sy2, sx0, sy0, cx_p, cy_p) * sign;
                let w2 = edge_fn(sx0, sy0, sx1, sy1, cx_p, cy_p) * sign;
                if w0 >= -1e-9 && w1 >= -1e-9 && w2 >= -1e-9 {
                    let abs_inv = inv_area * sign;
                    let z = (w0 * a.z + w1 * b.z + w2 * c.z) * abs_inv;
                    let p_idx = row_off + idx(px.saturate::<u32>());
                    let depth = zbuf.get_mut(p_idx).ok_or(bad_pixel)?;
                    if z > *depth {
                        *depth = z;
                        let dst = rgba.get_mut(p_idx * 4..).ok_or(bad_pixel)?;
                        dst.get_mut(..4).ok_or(bad_pixel)?.copy_from_slice(&shaded);
                    }
                }
            }
        }
    }

    Ok(LinearGuard::dismiss(rgba))
}

/// Render a deterministic per-face DFM severity heatmap PNG.
pub fn render_heatmap_png(
    view: MeshView<'_>,
    audits: &[FaceAudit],
    opts: HeatmapOpts,
    alloc: Alloc<'_>,
    scratch: Alloc<'_>,
) -> Result<Vec<u8>, PrintError> {
    let pixels = render_heatmap_rgba(view, audits, opts, scratch, scratch)?;
    let pixels = LinearGuard::new(pixels, |v| v.drop_with(scratch));
    let bytes = png_planted(
        Image {
            width: opts.width,
            height: opts.height,
            kind: PngKind::Rgba8,
            pixels: &pixels,
        },
        PngOpts {
            level: opts.compression,
            limits: OutLimits::SHIPPED,
            alloc,
            scratch,
        },
        NoPlant,
    )?;
    Ok(bytes)
}

#[inline]
fn edge_fn(ax: f64, ay: f64, bx: f64, by: f64, px: f64, py: f64) -> f64 {
    (bx - ax) * (py - ay) - (by - ay) * (px - ax)
}
