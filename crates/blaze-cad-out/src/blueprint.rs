//! 1200×900 4-view dimensioned engineering blueprint SVG exporter.
//!
//! Projects a [`Verified`] closed manifold mesh into four canonical views:
//! - **Top** (looking from `+Z` onto XY: Width × Depth),
//! - **Front** (looking from `-Y` onto XZ: Width × Height),
//! - **Right** (looking from `+X` onto YZ: Depth × Height),
//! - **Iso** (isometric 3D view from `(+1, -1, +1) / √3`).
//!
//! For each view, geometric edges (matched by exact vertex position so split shading normals
//! never break edge adjacency) are classified into sharp dihedral feature edges and view
//! silhouettes, split into visible (solid) and hidden (dashed) strokes, projected at a uniform
//! scale across the three orthogonal views, annotated with automatic SI/imperial `W × D × H`
//! dimension arrows, and paired with an ISO engineering title block reporting part name, units,
//! bounding dimensions, exact volume, surface area, triangle count, and `VERIFIED` status.

#![blaze::sans_io]

use core::cmp::Ordering;

use blaze_cad_mesh::geom::{D3, P3, dot, sqrt, tri_normal, unit, wide};
use blaze_cad_mesh::ids::TriId;
use blaze_cad_mesh::measure::surface_bounds;
use blaze_cad_mesh::{Verified, mass_properties};
use blaze_int::{Int, idx};
use blaze_own::{Alloc, AllocFailure, LinearGuard, cap::Vec};
use blaze_text::Writes;

use crate::{Limits, MM_PER_INCH};
use crate::sink::{Bytes, canon, xml_escape};

/// Fixed SVG canvas width in user units (pixels).
pub const BLUEPRINT_WIDTH: u32 = 1200;

/// Fixed SVG canvas height in user units (pixels).
pub const BLUEPRINT_HEIGHT: u32 = 900;

/// Default dihedral cosine threshold (`cos(30°) = √3 / 2`): edges sharper than 30° are drawn.
pub const DEFAULT_CREASE_COS: f64 = 0.866_025_403_784_438_6;

/// Display unit for dimensions, area, and volume on the engineering blueprint.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BlueprintUnit {
    /// Millimetres (`mm`, `mm²`, `mm³`).
    Millimeter,
    /// Metres (`m`, `m²`, `m³`).
    Meter,
    /// International inches (`in`, `in²`, `in³`).
    Inch,
}

impl BlueprintUnit {
    /// Multiplier converting metres to this unit.
    #[inline]
    pub const fn length_scale(self) -> f64 {
        match self {
            Self::Millimeter => crate::MM_PER_M,
            Self::Meter => 1.0,
            Self::Inch => crate::MM_PER_M / crate::MM_PER_INCH,
        }
    }

    const fn labels(self) -> [&'static str; 3] {
        match self {
            Self::Millimeter => ["mm", "mm^2", "mm^3"],
            Self::Meter => ["m", "m^2", "m^3"],
            Self::Inch => ["in", "in^2", "in^3"],
        }
    }

    #[inline]
    pub const fn unit_str(self) -> &'static str {
        let [label, _, _] = self.labels();
        label
    }

    #[inline]
    pub const fn area_unit_str(self) -> &'static str {
        let [_, label, _] = self.labels();
        label
    }

    #[inline]
    pub const fn volume_unit_str(self) -> &'static str {
        let [_, _, label] = self.labels();
        label
    }

    #[inline]
    const fn decimals(self) -> usize {
        match self {
            Self::Millimeter => 2,
            Self::Meter => 4,
            Self::Inch => 3,
        }
    }
}

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct BlueprintOpts<'a, 's, 't> {
    /// Part name displayed in the SVG `<title>` and ISO title block.
    pub part_name: &'t str,
    /// Dimension display unit (SI mm/m or Imperial in).
    pub unit: BlueprintUnit,
    /// Cosine of the dihedral crease threshold (default `cos(30°)`). Edges whose adjacent face
    /// normals satisfy `dot(n_a, n_b) < crease_cos` are emitted as feature edges.
    pub crease_cos: f64 = DEFAULT_CREASE_COS,
    /// Include hidden back-face edges as thin dashed lines in orthogonal views.
    pub show_hidden: bool = true,
    pub limits: Limits,
    /// Maximum output SVG size in bytes (default 64 MiB).
    pub max_bytes: u64 = 1 << 26,
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BlueprintError {
    /// `crease_cos` was not finite or outside `[-1.0, 1.0]`.
    BadCreaseThreshold,
    /// The mesh had zero bounding extent along all axes.
    EmptyBounds,
    CountOverflow,
    DegenerateTriangle { triangle: u32 },
    /// Output exceeded `opts.max_bytes`.
    TooLarge { bytes: u64, most: u64 },
    Alloc(AllocFailure),
}

impl From<AllocFailure> for BlueprintError {
    fn from(e: AllocFailure) -> Self {
        Self::Alloc(e)
    }
}

/// Render a 1200×900 4-view dimensioned engineering blueprint SVG for `mesh`.
pub fn blueprint<'a>(
    mesh: &Verified<'_>,
    opts: BlueprintOpts<'a, '_, '_>,
) -> Result<Vec<u8>, BlueprintError> {
    if !(opts.crease_cos.is_finite() && opts.crease_cos >= -1.0 && opts.crease_cos <= 1.0) {
        return Err(BlueprintError::BadCreaseThreshold);
    }

    let view = mesh.view();
    let aabb = surface_bounds(&view);
    let [xmin, ymin, zmin] = wide(aabb.min);
    let [xmax, ymax, zmax] = wide(aabb.max);
    let [dx, dy, dz] = [xmax - xmin, ymax - ymin, zmax - zmin];
    let max_dim = dx.max(dy).max(dz);
    if !(max_dim.is_finite() && max_dim > 0.0) {
        return Err(BlueprintError::EmptyBounds);
    }

    let props = mass_properties(mesh);
    let s = opts.scratch;

    // 1. Build geometric edge adjacency by exact vertex position (handles split shading vertices).
    let spots = crate::guard(mesh.spots(s)?, s);
    let spot_of = &spots.of_vertex;

    // Compute per-triangle unit normals.
    let n_tris = view.triangle_count();
    let mut tri_normals = crate::work_vec::<D3>(idx(n_tris), s)?;
    let edge_count = idx(n_tris).checked_mul(3).ok_or(BlueprintError::CountOverflow)?;
    let mut half_edges = crate::work_vec::<HalfEdge>(edge_count, s)?;
    for t in 0..n_tris {
        let [a, b, c] = view.corners(TriId(t)).map(wide);
        let n = unit(tri_normal(a, b, c))
            .ok_or(BlueprintError::DegenerateTriangle { triangle: t })?;
        with alloc = s { tri_normals.try_push(n) }.map_err(|r| r.why)?;
        let &[i, j, k] = view.triangles().get(idx(t)).ok_or(BlueprintError::CountOverflow)?;
        let spot = |v| spot_of.get(idx(v)).copied().ok_or(BlueprintError::CountOverflow);
        let (s0, s1, s2) = (spot(i)?, spot(j)?, spot(k)?);
        for &(a, b) in &[(s0, s1), (s1, s2), (s2, s0)] {
            if a != b {
                let (lo, hi) = if a < b { (a, b) } else { (b, a) };
                with alloc = s { half_edges.try_push(HalfEdge { lo, hi, tri: t }) }.map_err(|r| r.why)?;
            }
        }
    }
    half_edges.sort_unstable();

    // Collapse half-edge runs into unique geometric edges with their incident triangles.
    let mut geom_edges = crate::work_vec::<GeomEdge>(0, s)?;
    let mut edges = half_edges.iter().peekable();
    while let Some(&HalfEdge { lo, hi, tri: t0 }) = edges.next() {
        let mut t1 = None;
        while let Some(edge) = edges.next_if(|e| e.lo == lo && e.hi == hi) {
            t1.get_or_insert(edge.tri);
        }
        let lo = *spots.first.get(idx(lo)).ok_or(BlueprintError::CountOverflow)?;
        let hi = *spots.first.get(idx(hi)).ok_or(BlueprintError::CountOverflow)?;
        with alloc = s { geom_edges.try_push(GeomEdge { lo, hi, t0, t1 }) }.map_err(|r| r.why)?;
    }

    // 2. Define the 4 canonical views and compute shared orthogonal scale.
    let inv_s2 = 1.0 / sqrt(2.0);
    let inv_s3 = 1.0 / sqrt(3.0);
    let inv_s6 = 1.0 / sqrt(6.0);

    let view_top = ViewSpec {
        id: "view-top",
        title: "TOP",
        u: [1.0, 0.0, 0.0],
        v: [0.0, 1.0, 0.0],
        dir: [0.0, 0.0, 1.0],
        box_x: 24.0,
        box_y: 24.0,
        box_w: 576.0,
        box_h: 366.0,
        is_iso: false,
    };
    let view_iso = ViewSpec {
        id: "view-iso",
        title: "ISOMETRIC",
        u: [inv_s2, inv_s2, 0.0],
        v: [-inv_s6, inv_s6, 2.0 * inv_s6],
        dir: [inv_s3, -inv_s3, inv_s3],
        box_x: 600.0,
        box_y: 24.0,
        box_w: 576.0,
        box_h: 366.0,
        is_iso: true,
    };
    let view_front = ViewSpec {
        id: "view-front",
        title: "FRONT",
        u: [1.0, 0.0, 0.0],
        v: [0.0, 0.0, 1.0],
        dir: [0.0, -1.0, 0.0],
        box_x: 24.0,
        box_y: 390.0,
        box_w: 576.0,
        box_h: 366.0,
        is_iso: false,
    };
    let view_right = ViewSpec {
        id: "view-right",
        title: "RIGHT",
        u: [0.0, 1.0, 0.0],
        v: [0.0, 0.0, 1.0],
        dir: [1.0, 0.0, 0.0],
        box_x: 600.0,
        box_y: 390.0,
        box_w: 576.0,
        box_h: 366.0,
        is_iso: false,
    };

    // Inner drawable area per orthogonal view leaves space for title and dimension arrows.
    const ORTHO_INNER_W: f64 = 380.0;
    const ORTHO_INNER_H: f64 = 210.0;
    const ISO_INNER_W: f64 = 440.0;
    const ISO_INNER_H: f64 = 260.0;

    // Only triangle corners belong to the drawing. Unused vertices can be arbitrarily distant.
    let top_ext = Bounds2D { min_u: xmin, max_u: xmax, min_v: ymin, max_v: ymax };
    let front_ext = Bounds2D { min_u: xmin, max_u: xmax, min_v: zmin, max_v: zmax };
    let right_ext = Bounds2D { min_u: ymin, max_u: ymax, min_v: zmin, max_v: zmax };
    let corners = (0..n_tris).flat_map(|t| view.corners(TriId(t)).map(wide));
    let iso_ext = projected_bounds(corners, &view_iso);

    let ortho_max_u = top_ext.span_u().max(front_ext.span_u()).max(right_ext.span_u());
    let ortho_max_v = top_ext.span_v().max(front_ext.span_v()).max(right_ext.span_v());
    let ortho_scale = fit_scale(ortho_max_u, ortho_max_v, ORTHO_INNER_W, ORTHO_INNER_H);
    let iso_scale = fit_scale(iso_ext.span_u(), iso_ext.span_v(), ISO_INNER_W, ISO_INNER_H);

    // 3. Emit standalone 1200x900 SVG 1.1 document via blaze-text.
    let part_label = if opts.part_name.is_empty() { "UNNAMED PART" } else { opts.part_name };
    let mut bytes = crate::work_vec(0, opts.alloc)?;
    let mut out = Bytes::new(&mut bytes, opts.alloc);

    out.str("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n");
    out.str("<svg xmlns=\"http://www.w3.org/2000/svg\" version=\"1.1\" width=\"")
        .int(BLUEPRINT_WIDTH)
        .str("\" height=\"")
        .int(BLUEPRINT_HEIGHT)
        .str("\" viewBox=\"0 0 ")
        .int(BLUEPRINT_WIDTH)
        .byte(b' ')
        .int(BLUEPRINT_HEIGHT)
        .str("\">\n");
    out.str("  <title>");
    xml_escape(part_label, &mut out);
    out.str(" — 4-View Engineering Blueprint</title>\n");
    out.str("  <desc>blaze-cad-out 1200x900 4-view orthographic and isometric engineering blueprint</desc>\n");

    // Arrowhead markers for dimension lines.
    out.str("  <defs>\n");
    out.str("    <marker id=\"arrow-end\" viewBox=\"0 0 10 6\" refX=\"10\" refY=\"3\" markerWidth=\"8\" markerHeight=\"5\" orient=\"auto\">\n");
    out.str("      <path d=\"M 0 0 L 10 3 L 0 6 Z\" fill=\"#334155\"/>\n");
    out.str("    </marker>\n");
    out.str("    <marker id=\"arrow-start\" viewBox=\"0 0 10 6\" refX=\"0\" refY=\"3\" markerWidth=\"8\" markerHeight=\"5\" orient=\"auto\">\n");
    out.str("      <path d=\"M 10 0 L 0 3 L 10 6 Z\" fill=\"#334155\"/>\n");
    out.str("    </marker>\n");
    out.str("  </defs>\n");

    // Sheet background and ISO drafting frame.
    out.str("  <rect x=\"0\" y=\"0\" width=\"1200\" height=\"900\" fill=\"#f8fafc\"/>\n");
    out.str("  <g id=\"frame\" fill=\"none\" stroke=\"#0f172a\">\n");
    out.str("    <rect x=\"12\" y=\"12\" width=\"1176\" height=\"876\" stroke-width=\"2\"/>\n");
    out.str("    <rect x=\"20\" y=\"20\" width=\"1160\" height=\"860\" stroke-width=\"1\"/>\n");
    out.str("    <line x1=\"600\" y1=\"20\" x2=\"600\" y2=\"758\" stroke=\"#cbd5e1\" stroke-width=\"1\"/>\n");
    out.str("    <line x1=\"20\" y1=\"390\" x2=\"1180\" y2=\"390\" stroke=\"#cbd5e1\" stroke-width=\"1\"/>\n");
    out.str("    <line x1=\"20\" y1=\"758\" x2=\"1180\" y2=\"758\" stroke=\"#0f172a\" stroke-width=\"1.5\"/>\n");
    out.str("  </g>\n");

    // Reusable scratch buffer for projected segments.
    let mut segs = crate::work_vec::<ProjSeg>(0, s)?;
    let unit_scale = opts.unit.length_scale();
    let unit_str = opts.unit.unit_str();
    let dec = opts.unit.decimals();

    let geometry = ViewGeometry {
        positions: view.positions(),
        tri_normals: &tri_normals,
        edges: &geom_edges,
        crease_cos: opts.crease_cos,
        show_hidden: opts.show_hidden,
    };

    // Emit the 4 views with bounding dimensions.
    for (spec, ext, scale, dims) in [
        (&view_top, &top_ext, ortho_scale, Some((dx, dy))),
        (&view_iso, &iso_ext, iso_scale, None),
        (&view_front, &front_ext, ortho_scale, Some((dx, dz))),
        (&view_right, &right_ext, ortho_scale, Some((dy, dz))),
    ] {
        emit_view(
            &mut out,
            spec,
            ext,
            scale,
            &geometry,
            dims.map(|(u, v)| (u * unit_scale, v * unit_scale, unit_str, dec)),
            &mut segs,
            s,
        )?;
    }

    // 4. Emit ISO Title Block (y = 758..880, x = 20..1180).
    let (vol_val, area_val) = match opts.unit {
        BlueprintUnit::Millimeter => (props.volume.as_mm3(), props.area.as_mm2()),
        BlueprintUnit::Meter => (props.volume.as_m3(), props.area.as_m2()),
        BlueprintUnit::Inch => (
            props.volume.as_mm3() / (MM_PER_INCH * MM_PER_INCH * MM_PER_INCH),
            props.area.as_mm2() / (MM_PER_INCH * MM_PER_INCH),
        ),
    };

    out.str("  <g id=\"title-block\" font-family=\"monospace\">\n");
    out.str("    <rect x=\"20\" y=\"758\" width=\"1160\" height=\"122\" fill=\"#ffffff\" stroke=\"#0f172a\" stroke-width=\"1.2\"/>\n");
    // Column dividers.
    out.str("    <line x1=\"420\" y1=\"758\" x2=\"420\" y2=\"880\" stroke=\"#0f172a\" stroke-width=\"1\"/>\n");
    out.str("    <line x1=\"720\" y1=\"758\" x2=\"720\" y2=\"880\" stroke=\"#0f172a\" stroke-width=\"1\"/>\n");
    out.str("    <line x1=\"960\" y1=\"758\" x2=\"960\" y2=\"880\" stroke=\"#0f172a\" stroke-width=\"1\"/>\n");
    // Row divider inside right three columns.
    out.str("    <line x1=\"420\" y1=\"819\" x2=\"1180\" y2=\"819\" stroke=\"#94a3b8\" stroke-width=\"0.8\"/>\n");

    // Col 1: Part Name & Status.
    out.str("    <text x=\"36\" y=\"780\" font-size=\"11\" fill=\"#64748b\">PART NAME</text>\n");
    out.str("    <text x=\"36\" y=\"808\" font-size=\"18\" font-weight=\"bold\" fill=\"#0f172a\">");
    xml_escape(part_label, &mut out);
    out.str("</text>\n");
    out.str("    <text x=\"36\" y=\"840\" font-size=\"11\" fill=\"#64748b\">PROJECTION: THIRD ANGLE (TOP / FRONT / RIGHT / ISO)</text>\n");
    out.str("    <text x=\"36\" y=\"864\" font-size=\"12\" font-weight=\"bold\" fill=\"#15803d\">STATUS: VERIFIED (MANIFOLD SOLID)</text>\n");

    // Col 2: Bounding Dims & Units.
    out.str("    <text x=\"436\" y=\"780\" font-size=\"11\" fill=\"#64748b\">DIMENSIONS (W x D x H)</text>\n");
    out.str("    <text x=\"436\" y=\"805\" font-size=\"13\" font-weight=\"bold\" fill=\"#0f172a\">");
    out.float_fixed(canon(dx * unit_scale), dec);
    out.str(" x ");
    out.float_fixed(canon(dy * unit_scale), dec);
    out.str(" x ");
    out.float_fixed(canon(dz * unit_scale), dec);
    out.byte(b' ');
    out.str(unit_str);
    out.str("</text>\n");
    out.str("    <text x=\"436\" y=\"840\" font-size=\"11\" fill=\"#64748b\">UNITS</text>\n");
    out.str("    <text x=\"436\" y=\"864\" font-size=\"13\" fill=\"#0f172a\">");
    out.str(unit_str);
    out.str(" (");
    out.str(match opts.unit {
        BlueprintUnit::Millimeter => "SI MILLIMETRES",
        BlueprintUnit::Meter => "SI METRES",
        BlueprintUnit::Inch => "IMPERIAL INCHES",
    });
    out.str(")</text>\n");

    // Col 3: Volume & Surface Area.
    out.str("    <text x=\"736\" y=\"780\" font-size=\"11\" fill=\"#64748b\">VOLUME</text>\n");
    out.str("    <text x=\"736\" y=\"805\" font-size=\"13\" fill=\"#0f172a\">");
    out.float_fixed(canon(vol_val), dec);
    out.byte(b' ');
    out.str(opts.unit.volume_unit_str());
    out.str("</text>\n");
    out.str("    <text x=\"736\" y=\"840\" font-size=\"11\" fill=\"#64748b\">SURFACE AREA</text>\n");
    out.str("    <text x=\"736\" y=\"864\" font-size=\"13\" fill=\"#0f172a\">");
    out.float_fixed(canon(area_val), dec);
    out.byte(b' ');
    out.str(opts.unit.area_unit_str());
    out.str("</text>\n");

    // Col 4: Triangles & Generator.
    out.str("    <text x=\"976\" y=\"780\" font-size=\"11\" fill=\"#64748b\">TRIANGLES</text>\n");
    out.str("    <text x=\"976\" y=\"805\" font-size=\"14\" font-weight=\"bold\" fill=\"#0f172a\">");
    out.int(n_tris);
    out.str("</text>\n");
    out.str("    <text x=\"976\" y=\"840\" font-size=\"11\" fill=\"#64748b\">SHEET / GENERATOR</text>\n");
    out.str("    <text x=\"976\" y=\"864\" font-size=\"12\" fill=\"#0f172a\">1200x900 · blaze-cad-out</text>\n");
    out.str("  </g>\n");

    out.str("</svg>\n");

    out.finish().map_err(BlueprintError::Alloc)?;
    let len_u64 = bytes.len().widen_to::<u64>();
    if len_u64 > opts.max_bytes {
        return Err(BlueprintError::TooLarge { bytes: len_u64, most: opts.max_bytes });
    }
    Ok(LinearGuard::dismiss(bytes))
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct HalfEdge {
    lo: u32,
    hi: u32,
    tri: u32,
}

#[derive(Clone, Copy)]
struct GeomEdge {
    lo: u32,
    hi: u32,
    t0: u32,
    t1: Option<u32>,
}

struct ViewSpec {
    id: &'static str,
    title: &'static str,
    u: D3,
    v: D3,
    dir: D3,
    box_x: f64,
    box_y: f64,
    box_w: f64,
    box_h: f64,
    is_iso: bool,
}

#[derive(Clone, Copy)]
struct Bounds2D {
    min_u: f64,
    max_u: f64,
    min_v: f64,
    max_v: f64,
}

impl Bounds2D {
    #[inline]
    fn span_u(&self) -> f64 {
        (self.max_u - self.min_u).max(0.0)
    }

    #[inline]
    fn span_v(&self) -> f64 {
        (self.max_v - self.min_v).max(0.0)
    }

    #[inline]
    fn mid_u(&self) -> f64 {
        0.5 * (self.min_u + self.max_u)
    }

    #[inline]
    fn mid_v(&self) -> f64 {
        0.5 * (self.min_v + self.max_v)
    }
}

#[derive(Clone, Copy)]
struct ProjSeg {
    visible: bool,
    x1: f64,
    y1: f64,
    x2: f64,
    y2: f64,
}

impl ProjSeg {
    fn canonical(visible: bool, ax: f64, ay: f64, bx: f64, by: f64) -> ProjSeg {
        let ax = canon(ax);
        let ay = canon(ay);
        let bx = canon(bx);
        let by = canon(by);
        match ax.total_cmp(&bx).then_with(|| ay.total_cmp(&by)) {
            Ordering::Greater => ProjSeg { visible, x1: bx, y1: by, x2: ax, y2: ay },
            Ordering::Less | Ordering::Equal => ProjSeg { visible, x1: ax, y1: ay, x2: bx, y2: by },
        }
    }

    fn cmp_canon(&self, other: &ProjSeg) -> Ordering {
        // Hidden lines first (drawn underneath), then visible lines on top.
        self.visible
            .cmp(&other.visible)
            .then_with(|| self.x1.total_cmp(&other.x1))
            .then_with(|| self.y1.total_cmp(&other.y1))
            .then_with(|| self.x2.total_cmp(&other.x2))
            .then_with(|| self.y2.total_cmp(&other.y2))
    }

    fn same_geom(&self, other: &ProjSeg) -> bool {
        self.visible == other.visible
            && (self.x1 - other.x1).abs() < 1e-4
            && (self.y1 - other.y1).abs() < 1e-4
            && (self.x2 - other.x2).abs() < 1e-4
            && (self.y2 - other.y2).abs() < 1e-4
    }
}

fn projected_bounds(pts: impl Iterator<Item = D3>, spec: &ViewSpec) -> Bounds2D {
    let mut min_u = f64::INFINITY;
    let mut max_u = f64::NEG_INFINITY;
    let mut min_v = f64::INFINITY;
    let mut max_v = f64::NEG_INFINITY;
    for p in pts {
        let u = dot(p, spec.u);
        let v = dot(p, spec.v);
        if u < min_u {
            min_u = u;
        }
        if u > max_u {
            max_u = u;
        }
        if v < min_v {
            min_v = v;
        }
        if v > max_v {
            max_v = v;
        }
    }
    Bounds2D { min_u, max_u, min_v, max_v }
}

fn fit_scale(span_u: f64, span_v: f64, max_w: f64, max_h: f64) -> f64 {
    let su = if span_u > 0.0 { max_w / span_u } else { f64::INFINITY };
    let sv = if span_v > 0.0 { max_h / span_v } else { f64::INFINITY };
    let s = su.min(sv);
    if s.is_finite() && s > 0.0 { s } else { 1.0 }
}

struct ViewGeometry<'a> {
    positions: &'a [P3],
    tri_normals: &'a [D3],
    edges: &'a [GeomEdge],
    crease_cos: f64,
    show_hidden: bool,
}

fn emit_view(
    out: &mut Bytes<'_, '_>,
    spec: &ViewSpec,
    ext: &Bounds2D,
    scale: f64,
    geometry: &ViewGeometry<'_>,
    dims: Option<(f64, f64, &str, usize)>,
    segs: &mut blaze_own::cap::Vec<ProjSeg>,
    s: Alloc<'_>,
) -> Result<(), BlueprintError> {
    segs.clear();
    let cx = spec.box_x + spec.box_w * 0.5 - if dims.is_some() { 18.0 } else { 0.0 };
    let cy = spec.box_y + spec.box_h * 0.5 + 14.0;
    let mid_u = ext.mid_u();
    let mid_v = ext.mid_v();

    let project = |p: D3| -> (f64, f64) {
        let x = cx + (dot(p, spec.u) - mid_u) * scale;
        let y = cy - (dot(p, spec.v) - mid_v) * scale;
        (x, y)
    };

    let show_hidden = !spec.is_iso && geometry.show_hidden;
    for &e in geometry.edges {
        let n0 = *geometry.tri_normals.get(idx(e.t0)).ok_or(BlueprintError::CountOverflow)?;
        let d0 = dot(n0, spec.dir);
        let (is_feature, is_visible) = match e.t1 {
            None => (true, d0 >= -1e-9),
            Some(t1) => {
                let n1 = *geometry.tri_normals.get(idx(t1)).ok_or(BlueprintError::CountOverflow)?;
                let d1 = dot(n1, spec.dir);
                let sharp = dot(n0, n1) < geometry.crease_cos;
                let silhouette = (d0 > 1e-9) != (d1 > 1e-9);
                let front = d0 > -1e-9 || d1 > -1e-9;
                (sharp || silhouette, front)
            }
        };
        if !is_feature {
            continue;
        }
        if !is_visible && !show_hidden {
            continue;
        }
        let (x1, y1) = project(wide(*geometry.positions.get(idx(e.lo)).ok_or(BlueprintError::CountOverflow)?));
        let (x2, y2) = project(wide(*geometry.positions.get(idx(e.hi)).ok_or(BlueprintError::CountOverflow)?));
        let dx = x2 - x1;
        let dy = y2 - y1;
        if dx * dx + dy * dy < 1e-4 {
            continue;
        }
        with alloc = s { segs.try_push(ProjSeg::canonical(is_visible, x1, y1, x2, y2)) }.map_err(|r| r.why)?;
    }

    segs.sort_unstable_by(|a, b| a.cmp_canon(b));

    out.str("  <g id=\"").str(spec.id).str("\">\n");
    out.str("    <text x=\"");
    put_coord(out, spec.box_x + 14.0);
    out.str("\" y=\"");
    put_coord(out, spec.box_y + 22.0);
    out.str("\" font-family=\"monospace\" font-size=\"13\" font-weight=\"bold\" fill=\"#334155\">");
    out.str(spec.title);
    out.str("</text>\n");

    // Hidden edges (dashed) first.
    let (hidden, visible) = segs.split_at(segs.partition_point(|s| !s.visible));
    if !hidden.is_empty() {
        out.str("    <path class=\"hidden-edges\" d=\"");
        emit_segments(out, hidden);
        out.str("\" fill=\"none\" stroke=\"#94a3b8\" stroke-width=\"0.9\" stroke-dasharray=\"5 3\" stroke-linecap=\"round\"/>\n");
    }

    // Visible sharp & silhouette edges (solid crisp strokes).
    out.str("    <path class=\"visible-edges\" d=\"");
    emit_segments(out, visible);
    let stroke_w = if spec.is_iso { "1.5" } else { "1.8" };
    out.str("\" fill=\"none\" stroke=\"#0f172a\" stroke-width=\"")
        .str(stroke_w)
        .str("\" stroke-linecap=\"round\" stroke-linejoin=\"round\"/>\n");

    // Bounding dimension arrows for orthogonal views.
    if let Some((dim_u, dim_v, unit_str, dec)) = dims {
        let half_w = ext.span_u() * scale * 0.5;
        let half_h = ext.span_v() * scale * 0.5;
        let x_left = cx - half_w;
        let x_right = cx + half_w;
        let y_top = cy - half_h;
        let y_bot = cy + half_h;

        out.str("    <g class=\"dimensions\" stroke=\"#334155\" stroke-width=\"1\" fill=\"#334155\" font-family=\"monospace\" font-size=\"11\">\n");

        // Horizontal dimension above geometry.
        let dim_y = y_top - 22.0;
        emit_svg_line(out, x_left, y_top - 4.0, x_left, dim_y - 5.0, PLAIN);
        emit_svg_line(out, x_right, y_top - 4.0, x_right, dim_y - 5.0, PLAIN);
        emit_svg_line(out, x_left, dim_y, x_right, dim_y, ARROWS);
        out.str("      <text x=\"");
        put_coord(out, cx);
        out.str("\" y=\"");
        put_coord(out, dim_y - 6.0);
        out.str("\" text-anchor=\"middle\" stroke=\"none\">");
        out.float_fixed(canon(dim_u), dec).byte(b' ').str(unit_str);
        out.str("</text>\n");

        // Vertical dimension right of geometry.
        let dim_x = x_right + 26.0;
        emit_svg_line(out, x_right + 4.0, y_top, dim_x + 5.0, y_top, PLAIN);
        emit_svg_line(out, x_right + 4.0, y_bot, dim_x + 5.0, y_bot, PLAIN);
        emit_svg_line(out, dim_x, y_top, dim_x, y_bot, ARROWS);
        let label_x = dim_x + 14.0;
        out.str("      <text x=\"");
        put_coord(out, label_x);
        out.str("\" y=\"");
        put_coord(out, cy);
        out.str("\" text-anchor=\"middle\" dominant-baseline=\"central\" transform=\"rotate(-90 ");
        put_coord(out, label_x);
        out.byte(b' ');
        put_coord(out, cy);
        out.str(")\" stroke=\"none\">");
        out.float_fixed(canon(dim_v), dec).byte(b' ').str(unit_str);
        out.str("</text>\n");

        out.str("    </g>\n");
    }

    out.str("  </g>\n");
    Ok(())
}

fn emit_segments(out: &mut Bytes<'_, '_>, segs: &[ProjSeg]) {
    let mut prev: Option<ProjSeg> = None;
    for &seg in segs {
        if prev.is_some_and(|p| p.same_geom(&seg)) {
            continue;
        }
        if prev.is_some() {
            out.byte(b' ');
        }
        out.str("M ");
        put_coord(out, seg.x1);
        out.byte(b' ');
        put_coord(out, seg.y1);
        out.str(" L ");
        put_coord(out, seg.x2);
        out.byte(b' ');
        put_coord(out, seg.y2);
        prev = Some(seg);
    }
}

const PLAIN: &str = "\"/>\n";
const ARROWS: &str = "\" marker-start=\"url(#arrow-start)\" marker-end=\"url(#arrow-end)\"/>\n";

fn emit_svg_line(out: &mut Bytes<'_, '_>, x1: f64, y1: f64, x2: f64, y2: f64, end: &str) {
    out.str("      <line x1=\"");
    crate::svg::line_coords(out, [x1, y1, x2, y2], put_coord);
    out.str(end);
}

#[inline]
fn put_coord(out: &mut Bytes<'_, '_>, v: f64) {
    out.float_fixed(canon(v), 2);
}

#[cfg(test)]
mod tests {
    use super::{BlueprintOpts, BlueprintUnit, Limits, blueprint};
    use blaze_cad_mesh::{CheckOpts, Columns, MaterialRole, MeshLimits, MeshView, PartId, check};
    use blaze_own::DropWith;
    use crate::tests::heap;

    #[test]
    fn unused_vertex_cannot_change_dimensions_or_any_projection() {
        let positions = [
            [0.0; 3], [1.0, 0.0, 0.0], [0.0, 2.0, 0.0], [0.0, 0.0, 3.0], [1000.0, -4000.0, 500.0],
        ];
        let normals = [[0.0, 0.0, 1.0]; 5];
        let draw = |count: usize| {
            let view = match MeshView::new(Columns {
                positions: &positions[..count],
                normals: &normals[..count],
                triangles: &[[0, 2, 1], [0, 1, 3], [1, 2, 3], [2, 0, 3]],
                parts: &[PartId(0); 4],
                roles: &[MaterialRole(0); 4],
                tangents: &[],
                uvs: &[],
                colours: &[],
                creases: &[],
            }) {
                Ok(view) => view,
                Err(err) => panic!("invalid tetrahedron columns: {err:?}"),
            };
            let solid = match check(view, CheckOpts { limits: MeshLimits::SHIPPED, scratch: heap() }) {
                Ok(solid) => solid,
                Err(err) => panic!("tetrahedron verification failed: {err:?}"),
            };
            match blueprint(&solid, BlueprintOpts {
                part_name: "tetrahedron",
                unit: BlueprintUnit::Meter,
                limits: Limits::SHIPPED,
                alloc: heap(),
                scratch: heap(),
                ..
            }) {
                Ok(bytes) => bytes,
                Err(err) => panic!("tetrahedron blueprint failed: {err:?}"),
            }
        };
        let base = crate::guard(draw(4), heap());
        let extra = draw(5);
        let identical = base.as_slice() == extra.as_slice();
        extra.drop_with(heap());
        assert!(identical, "unused vertex changed the blueprint");
    }
}
