//! ISO 10303-21 STEP AP214 (`AUTOMOTIVE_DESIGN`) B-Rep exporter: true analytic surfaces
//! (`PLANE`, `CYLINDRICAL_SURFACE`, `SPHERICAL_SURFACE`, `CONICAL_SURFACE`, `TOROIDAL_SURFACE`)
//! for exact primitive solids AND exact planar `MANIFOLD_SOLID_BREP` from any
//! [`Verified`] triangle mesh.
//!
//! # Determinism
//!
//! Every exported STEP file is a pure function of its input (rule 25):
//! - Fixed ISO-8601 epoch timestamp `1970-01-01T00:00:00` in `FILE_NAME`.
//! - Sequential `#1`, `#2`, ... entity numbering in canonical order (no hash tables).
//! - Undirected mesh edges deduplicated by sorted `(lo, hi)` vertex pairs in scratch memory.
//! - ISO 10303-21 REAL literals always include a decimal point (`0.0`, `1.0E16`), formatted
//!   directly via `blaze-text` with canonical `+0.0` (zero `core::fmt`, zero `as` casts).

#![blaze::sans_io]

use blaze_cad_mesh::Verified;
use blaze_cad_mesh::geom::{D3, add, cross, scale, sub, tri_normal, unit, wide};
use blaze_int::{Int, idx};
use blaze_own::{Alloc, AllocFailure, LinearGuard, cap::Vec};
use blaze_text::{Put, Writes};

use crate::Limits;
use crate::sink::Bytes;

/// Deterministic epoch timestamp mandated for reproducible STEP AP214 headers.
pub const DETERMINISTIC_TIMESTAMP: &str = "1970-01-01T00:00:00";

const HALF_PI: f64 = core::f64::consts::FRAC_PI_2;
const FRAC_PI_6: f64 = core::f64::consts::FRAC_PI_6;
/// `sqrt(3)` (correctly rounded f64).
const SQRT_3: f64 = 1.732_050_807_568_877_2;
/// `tan(pi / 12) = 2 - sqrt(3)`.
const TAN_PI_12: f64 = 0.267_949_192_431_122_7;

/// Length unit declared in the STEP AP214 geometric representation context.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StepUnit {
    /// Millimetres (`SI_UNIT(.MILLI.,.METRE.)`): CAD industry standard.
    Millimeter,
    /// Metres (`SI_UNIT($,.METRE.)`): native SI unit of `blaze-cad-mesh`.
    Meter,
    /// International inches (`CONVERSION_BASED_UNIT('INCH', ...)` = 25.4 mm).
    Inch,
}

impl StepUnit {
    /// Multiplier converting metres to this unit.
    #[inline]
    pub const fn scale_from_metres(self) -> f64 {
        match self {
            Self::Millimeter => crate::MM_PER_M,
            Self::Meter => 1.0,
            Self::Inch => crate::MM_PER_M / crate::MM_PER_INCH,
        }
    }
}

/// Right-handed local coordinate frame in metres for placing an analytic STEP primitive.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct StepAxis {
    /// Origin in metres.
    pub origin: D3,
    /// Primary Z axis direction (normalized on emit; must be non-zero).
    pub axis: D3,
    /// Reference X axis direction (orthogonalized against `axis` on emit).
    pub ref_dir: D3,
}

impl StepAxis {
    /// World origin with standard Z-up axis and X reference direction.
    pub const STANDARD: StepAxis = StepAxis {
        origin: [0.0, 0.0, 0.0],
        axis: [0.0, 0.0, 1.0],
        ref_dir: [1.0, 0.0, 0.0],
    };
}

/// Exact analytic solid primitives emitted with native ISO 10303-42 surfaces (all dimensions in
/// metres, scaled into [`StepUnit`] on export).
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum StepPrimitive {
    /// Axis-aligned box from `origin` with positive extents `size = [dx, dy, dz]` (6 `PLANE` faces).
    Box { origin: D3, size: D3 },
    /// Right circular cylinder along `axis.axis` from `z = 0` to `z = height`
    /// (`CYLINDRICAL_SURFACE` + 2 `PLANE` caps).
    Cylinder { axis: StepAxis, radius: f64, height: f64 },
    /// Sphere centred at `center` with positive `radius` (`SPHERICAL_SURFACE`).
    Sphere { center: D3, radius: f64 },
    /// Right circular cone or frustum along `axis.axis` from `z = 0` (`bottom_radius`) to
    /// `z = height` (`top_radius`), with `bottom_radius != top_radius` (`CONICAL_SURFACE` + caps).
    Cone { axis: StepAxis, bottom_radius: f64, top_radius: f64, height: f64 },
    /// Ring torus around `axis.axis` with `major_radius > minor_radius > 0` (`TOROIDAL_SURFACE`).
    Torus { axis: StepAxis, major_radius: f64, minor_radius: f64 },
}

/// A shape exported into a STEP AP214 `ADVANCED_BREP_SHAPE_REPRESENTATION`.
#[derive(Clone, Copy, Debug)]
pub enum StepShape<'a> {
    /// Exact analytic primitive with native curved surfaces.
    Analytic(StepPrimitive),
    /// One exact planar `MANIFOLD_SOLID_BREP` per connected component of a verified mesh.
    Mesh(&'a Verified<'a>),
}

/// A named solid body inside a multi-body STEP AP214 export.
#[derive(Clone, Copy, Debug)]
pub struct StepNamedShape<'a> {
    pub name: &'a str,
    pub shape: StepShape<'a>,
}

#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct StepOpts<'a, 's, 't> {
    /// Product and file name inside the STEP header and `PRODUCT` entity.
    pub name: &'t str,
    /// Declared length unit for all coordinates and radii.
    pub unit: StepUnit,
    /// Output size and part-count caps.
    pub limits: Limits,
    /// Maximum output bytes allowed (default 256 MiB).
    pub max_bytes: u64 = 1 << 28,
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StepError {
    /// Zero shapes were supplied to [`step`].
    EmptyShapes,
    /// Shape count exceeded `limits.most_parts`.
    TooManyShapes { shapes: usize, most: u32 },
    /// Output size exceeded `opts.max_bytes`.
    TooLarge { bytes: u64, most: u64 },
    /// An analytic primitive had non-finite, non-positive, or degenerate parameters.
    InvalidPrimitive { shape: usize, why: &'static str },
    /// A mesh triangle produced a degenerate plane or non-finite scaled coordinate.
    DegenerateFace { shape: usize, triangle: u32 },
    /// Entity counter overflowed `u64` or triangle count overflowed `u32`.
    CountOverflow,
    Alloc(AllocFailure),
}

impl From<AllocFailure> for StepError {
    fn from(e: AllocFailure) -> Self {
        Self::Alloc(e)
    }
}

/// Export a [`Verified`] triangle mesh as one STEP AP214 planar
/// `MANIFOLD_SOLID_BREP` per connected component.
pub fn step_mesh<'a>(mesh: &Verified<'_>, opts: StepOpts<'a, '_, '_>) -> Result<Vec<u8>, StepError> {
    write_step(&[StepNamedShape { name: opts.name, shape: StepShape::Mesh(mesh) }], &opts)
}

/// Export a single analytic [`StepPrimitive`] as an ISO 10303-21 STEP AP214 solid with native
/// curved surfaces.
pub fn step_primitive<'a>(
    primitive: StepPrimitive,
    opts: StepOpts<'a, '_, '_>,
) -> Result<Vec<u8>, StepError> {
    write_step(&[StepNamedShape { name: opts.name, shape: StepShape::Analytic(primitive) }], &opts)
}

/// Export one or more named analytic primitives and/or [`Verified`] meshes into a single
/// ISO 10303-21 STEP AP214 file.
pub fn step<'a>(shapes: &[StepNamedShape<'_>], opts: StepOpts<'a, '_, '_>) -> Result<Vec<u8>, StepError> {
    write_step(shapes, &opts)
}

fn write_step<'a>(shapes: &[StepNamedShape<'_>], opts: &StepOpts<'a, '_, '_>) -> Result<Vec<u8>, StepError> {
    if shapes.is_empty() {
        return Err(StepError::EmptyShapes);
    }
    if shapes.len() > idx(opts.limits.most_parts) {
        return Err(StepError::TooManyShapes { shapes: shapes.len(), most: opts.limits.most_parts });
    }

    let mut bytes = crate::work_vec(0, opts.alloc)?;
    let mut w = StepWriter {
        out: Bytes::new(&mut bytes, opts.alloc),
        next_id: 1,
        scale: opts.unit.scale_from_metres(),
    };

    let product_name = if opts.name.is_empty() { "blaze_part" } else { opts.name };

    // 1. ISO 10303-21 HEADER section.
    w.out.str("ISO-10303-21;\nHEADER;\n");
    w.out.str("FILE_DESCRIPTION(('blaze-cad-out STEP AP214'),'2;1');\n");
    w.out.str("FILE_NAME('");
    step_escape(product_name, &mut w.out);
    w.out.str(".stp','");
    w.out.str(DETERMINISTIC_TIMESTAMP);
    w.out.str("',('blaze-cad'),('blaze'),'blaze-cad-out','blaze','');\n");
    w.out.str("FILE_SCHEMA(('AUTOMOTIVE_DESIGN { 1 0 10303 214 1 1 1 1 }'));\n");
    w.out.str("ENDSEC;\nDATA;\n");

    // 2. AP214 product metadata & geometric representation context.
    let app_ctx = w.emit_line("APPLICATION_CONTEXT('automotive design')");
    let _app_proto = w.emit_with(|out| {
        out.str("APPLICATION_PROTOCOL_DEFINITION('international standard','automotive_design',2000,#")
            .int(app_ctx)
            .byte(b')');
    });
    let prod_ctx = w.emit_with(|out| {
        out.str("PRODUCT_CONTEXT('',#").int(app_ctx).str(",'mechanical')");
    });
    let prod = w.emit_with(|out| {
        out.str("PRODUCT('");
        step_escape(product_name, out);
        out.str("','");
        step_escape(product_name, out);
        out.str("','',(#").int(prod_ctx).str("))");
    });
    let pdf = w.emit_with(|out| {
        out.str("PRODUCT_DEFINITION_FORMATION('','',#").int(prod).byte(b')');
    });
    let pdc = w.emit_with(|out| {
        out.str("PRODUCT_DEFINITION_CONTEXT('part definition',#").int(app_ctx).str(",'design')");
    });
    let pd = w.emit_with(|out| {
        out.str("PRODUCT_DEFINITION('design','',#").int(pdf).str(",#").int(pdc).byte(b')');
    });
    let pds = w.emit_with(|out| {
        out.str("PRODUCT_DEFINITION_SHAPE('','',#").int(pd).byte(b')');
    });

    // Units context.
    let len_unit = match opts.unit {
        StepUnit::Millimeter => w.emit_line("(LENGTH_UNIT() NAMED_UNIT(*) SI_UNIT(.MILLI.,.METRE.))"),
        StepUnit::Meter => w.emit_line("(LENGTH_UNIT() NAMED_UNIT(*) SI_UNIT($,.METRE.))"),
        StepUnit::Inch => {
            let mm_unit = w.emit_line("(LENGTH_UNIT() NAMED_UNIT(*) SI_UNIT(.MILLI.,.METRE.))");
            let dim_exp = w.emit_line("DIMENSIONAL_EXPONENTS(1.0,0.0,0.0,0.0,0.0,0.0,0.0)");
            let measure = w.emit_with(|out| {
                out.str("LENGTH_MEASURE_WITH_UNIT(LENGTH_MEASURE(25.4),#").int(mm_unit).byte(b')');
            });
            w.emit_with(|out| {
                out.str("(CONVERSION_BASED_UNIT('INCH',#")
                    .int(measure)
                    .str(") LENGTH_UNIT() NAMED_UNIT(#")
                    .int(dim_exp)
                    .str("))");
            })
        }
    };
    let angle_unit = w.emit_line("(NAMED_UNIT(*) PLANE_ANGLE_UNIT() SI_UNIT($,.RADIAN.))");
    let solid_angle_unit = w.emit_line("(NAMED_UNIT(*) SI_UNIT($,.STERADIAN.) SOLID_ANGLE_UNIT())");
    // Preserve the millimetre export's 1 nm distance tolerance in all file units.
    let tolerance = 1.0e-9 * w.scale;
    let uncertainty = w.emit_with(|out| {
        out.str("UNCERTAINTY_MEASURE_WITH_UNIT(LENGTH_MEASURE(");
        put_step_real(out, tolerance);
        out.str("),#")
            .int(len_unit)
            .str(",'distance_accuracy_value','confusion accuracy')");
    });
    let geom_ctx = w.emit_with(|out| {
        out.str("(GEOMETRIC_REPRESENTATION_CONTEXT(3) GLOBAL_UNCERTAINTY_ASSIGNED_CONTEXT((#")
            .int(uncertainty)
            .str(")) GLOBAL_UNIT_ASSIGNED_CONTEXT((#")
            .int(len_unit)
            .str(",#")
            .int(angle_unit)
            .str(",#")
            .int(solid_angle_unit)
            .str(")) REPRESENTATION_CONTEXT('Context #1','3D Context with UNIT and UNCERTAINTY'))");
    });

    // World placement axis.
    let world_axis = w.emit_axis2([0.0, 0.0, 0.0], [0.0, 0.0, 1.0], [1.0, 0.0, 0.0]);

    // 3. Emit each solid body.
    let mut solid_ids = crate::work_vec::<u64>(shapes.len(), opts.scratch)?;
    for (shape_idx, item) in shapes.iter().enumerate() {
        let label = if item.name.is_empty() { product_name } else { item.name };
        match item.shape {
            StepShape::Analytic(prim) => {
                let solid_id = emit_primitive(&mut w, shape_idx, label, prim)?;
                with alloc = opts.scratch { solid_ids.try_push(solid_id) }.map_err(|r| r.why)?;
            }
            StepShape::Mesh(mesh) => emit_verified_mesh(&mut w, shape_idx, label, mesh, opts.scratch, &mut solid_ids)?,
        }
    }

    // 4. Bind solids to the AP214 shape representation.
    let rep = w.emit_with(|out| {
        out.str("ADVANCED_BREP_SHAPE_REPRESENTATION('");
        step_escape(product_name, out);
        out.str("',(#").int(world_axis);
        for &sid in solid_ids.iter() {
            out.str(",#").int(sid);
        }
        out.str("),#").int(geom_ctx).byte(b')');
    });
    let _sdr = w.emit_with(|out| {
        out.str("SHAPE_DEFINITION_REPRESENTATION(#").int(pds).str(",#").int(rep).byte(b')');
    });

    w.out.str("ENDSEC;\nEND-ISO-10303-21;\n");
    w.out.finish().map_err(StepError::Alloc)?;
    if w.next_id == u64::MAX {
        return Err(StepError::CountOverflow);
    }
    let len_u64 = bytes.len().widen_to::<u64>();
    if len_u64 > opts.max_bytes {
        return Err(StepError::TooLarge { bytes: len_u64, most: opts.max_bytes });
    }
    Ok(LinearGuard::dismiss(bytes))
}

struct StepWriter<'b, 'a> {
    out: Bytes<'b, 'a>,
    next_id: u64,
    scale: f64,
}

impl StepWriter<'_, '_> {
    /// Check actual derived coordinates, including the conversion into file units.
    fn check_geometry(&self, shape: usize, points: &[D3], radii: &[f64]) -> Result<(), StepError> {
        if points.iter().any(|&p| !all_finite(scale(p, self.scale)))
            || radii.iter().any(|&r| !(r * self.scale).is_finite())
        {
            return Err(StepError::InvalidPrimitive { shape, why: "coordinate or radius overflows file units" });
        }
        Ok(())
    }

    fn emit_line(&mut self, body: &str) -> u64 {
        self.emit_with(|out| {
            out.str(body);
        })
    }

    fn emit_with(&mut self, f: impl FnOnce(&mut Bytes<'_, '_>)) -> u64 {
        // Reserve MAX as a sticky exhaustion marker, checked before publishing.
        let id = self.next_id;
        self.next_id = id.saturating_add(1);
        self.out.byte(b'#').int(id).byte(b'=');
        f(&mut self.out);
        self.out.str(";\n");
        id
    }

    fn emit_point_scaled(&mut self, p_m: D3) -> u64 {
        self.emit_triple("CARTESIAN_POINT('',(", scale(p_m, self.scale))
    }

    fn emit_triple(&mut self, prefix: &str, [x, y, z]: D3) -> u64 {
        self.emit_with(|out| {
            out.str(prefix);
            put_step_real(out, x);
            out.byte(b',');
            put_step_real(out, y);
            out.byte(b',');
            put_step_real(out, z);
            out.str("))");
        })
    }

    fn emit_axis2(&mut self, origin_m: D3, z_dir: D3, x_dir: D3) -> u64 {
        let p = self.emit_point_scaled(origin_m);
        let z = self.emit_triple("DIRECTION('',(", z_dir);
        let x = self.emit_triple("DIRECTION('',(", x_dir);
        self.emit_with(|out| {
            out.str("AXIS2_PLACEMENT_3D('',#").int(p).str(",#").int(z).str(",#").int(x).byte(b')');
        })
    }

    fn emit_vertex(&mut self, p: D3) -> u64 {
        let pt_id = self.emit_point_scaled(p);
        self.emit_with(|out| {
            out.str("VERTEX_POINT('',#").int(pt_id).byte(b')');
        })
    }

    fn emit_line_edge(&mut self, p0_m: D3, p1_m: D3, v0: u64, v1: u64) -> Option<u64> {
        let dir = unit(sub(p1_m, p0_m))?;
        let pt = self.emit_point_scaled(p0_m);
        let d = self.emit_triple("DIRECTION('',(", dir);
        let vec_id = self.emit_with(|out| {
            out.str("VECTOR('',#").int(d).str(",1.0)");
        });
        let line_id = self.emit_with(|out| {
            out.str("LINE('',#").int(pt).str(",#").int(vec_id).byte(b')');
        });
        Some(self.emit_edge_curve([v0, v1], line_id))
    }

    fn emit_circle_edge(&mut self, axis_id: u64, radius_m: f64, v0: u64, v1: u64) -> u64 {
        let r_scaled = radius_m * self.scale;
        let circle = self.emit_with(|out| {
            out.str("CIRCLE('',#").int(axis_id).byte(b',');
            put_step_real(out, r_scaled);
            out.byte(b')');
        });
        self.emit_edge_curve([v0, v1], circle)
    }

    fn emit_edge_curve(&mut self, [v0, v1]: [u64; 2], curve: u64) -> u64 {
        self.emit_with(|out| {
            out.str("EDGE_CURVE('',#").int(v0).str(",#").int(v1).str(",#").int(curve).str(",.T.)");
        })
    }

    fn emit_oriented_edge(&mut self, edge_curve: u64, same_sense: bool) -> u64 {
        self.emit_with(|out| {
            out.str("ORIENTED_EDGE('',*,*,#")
                .int(edge_curve)
                .str(if same_sense { ",.T.)" } else { ",.F.)" });
        })
    }

    fn emit_refs(&mut self, prefix: &str, ids: &[u64]) -> u64 {
        self.emit_with(|out| {
            out.str(prefix);
            for (k, &id) in ids.iter().enumerate() {
                if k > 0 {
                    out.byte(b',');
                }
                out.byte(b'#').int(id);
            }
            out.str("))");
        })
    }

    fn emit_face_from_edges(&mut self, surface_id: u64, oriented_edges: &[u64]) -> u64 {
        let el = self.emit_refs("EDGE_LOOP('',(", oriented_edges);
        let fob = self.emit_with(|out| {
            out.str("FACE_OUTER_BOUND('',#").int(el).str(",.T.)");
        });
        self.emit_with(|out| {
            out.str("ADVANCED_FACE('',(#")
                .int(fob)
                .str("),#")
                .int(surface_id)
                .str(",.T.)");
        })
    }

    fn emit_plane(&mut self, axis: u64) -> u64 {
        self.emit_with(|out| {
            out.str("PLANE('',#").int(axis).byte(b')');
        })
    }

    fn emit_cap(&mut self, axis: u64, edge: u64, top: bool) -> u64 {
        let plane = self.emit_plane(axis);
        let oriented = self.emit_oriented_edge(edge, top);
        self.emit_face_from_edges(plane, &[oriented])
    }

    fn emit_solid(&mut self, name: &str, faces: &[u64]) -> u64 {
        let shell = self.emit_refs("CLOSED_SHELL('',(", faces);
        self.emit_with(|out| {
            out.str("MANIFOLD_SOLID_BREP('");
            step_escape(name, out);
            out.str("',#").int(shell).byte(b')');
        })
    }
}

/// Orthonormal frame `(origin, u_x, v_y, w_z)` validated from a [`StepAxis`].
struct Frame {
    o: D3,
    u: D3,
    v: D3,
    w: D3,
}

fn validate_frame(shape: usize, axis: StepAxis) -> Result<Frame, StepError> {
    if !all_finite(axis.origin) || !all_finite(axis.axis) || !all_finite(axis.ref_dir) {
        return Err(StepError::InvalidPrimitive { shape, why: "non-finite axis coordinate" });
    }
    let Some(w) = unit(axis.axis) else {
        return Err(StepError::InvalidPrimitive { shape, why: "zero axis vector" });
    };
    // Form the transverse axis first. Subtracting an almost equal projection
    // can otherwise leave a parallel vector that normalizes successfully.
    let v = match unit(cross(w, axis.ref_dir)) {
        Some(v) => v,
        None => {
            // Pick a deterministic orthogonal reference vector when `ref_dir` is parallel to `w`.
            let [wx, _, _] = w;
            let seed = if wx.abs() < 0.9 { [1.0, 0.0, 0.0] } else { [0.0, 1.0, 0.0] };
            let Some(v) = unit(cross(w, seed)) else {
                return Err(StepError::InvalidPrimitive { shape, why: "degenerate axis basis" });
            };
            v
        }
    };
    let Some(u) = unit(cross(v, w)) else {
        return Err(StepError::InvalidPrimitive { shape, why: "degenerate axis basis" });
    };
    let v = cross(w, u);
    Ok(Frame { o: axis.origin, u, v, w })
}

fn emit_primitive(
    w: &mut StepWriter<'_, '_>,
    shape: usize,
    name: &str,
    prim: StepPrimitive,
) -> Result<u64, StepError> {
    match prim {
        StepPrimitive::Box { origin, size } => emit_box(w, shape, name, origin, size),
        StepPrimitive::Cylinder { axis, radius, height } => emit_cylinder(w, shape, name, axis, radius, height),
        StepPrimitive::Sphere { center, radius } => emit_sphere(w, shape, name, center, radius),
        StepPrimitive::Cone { axis, bottom_radius, top_radius, height } => {
            emit_cone(w, shape, name, axis, bottom_radius, top_radius, height)
        }
        StepPrimitive::Torus { axis, major_radius, minor_radius } => {
            emit_torus(w, shape, name, axis, major_radius, minor_radius)
        }
    }
}

fn emit_box(
    w: &mut StepWriter<'_, '_>,
    shape: usize,
    name: &str,
    origin: D3,
    size: D3,
) -> Result<u64, StepError> {
    if !all_finite(origin) || size.iter().any(|&d| !d.is_finite() || d <= 0.0) {
        return Err(StepError::InvalidPrimitive { shape, why: "box requires finite origin and positive size" });
    }
    let [x0, y0, z0] = origin;
    let [x1, y1, z1] = add(origin, size);
    let corners: [D3; 8] = [
        [x0, y0, z0],
        [x1, y0, z0],
        [x1, y1, z0],
        [x0, y1, z0],
        [x0, y0, z1],
        [x1, y0, z1],
        [x1, y1, z1],
        [x0, y1, z1],
    ];
    w.check_geometry(shape, &corners, &[])?;
    let verts = corners.map(|corner| w.emit_vertex(corner));
    let edge_pairs: [(usize, usize); 12] = [
        (0, 1), (1, 2), (2, 3), (3, 0), // bottom loop (0..4)
        (4, 5), (5, 6), (6, 7), (7, 4), // top loop    (4..8)
        (0, 4), (1, 5), (2, 6), (3, 7), // verticals   (8..12)
    ];
    let mut edges = [0u64; 12];
    let corner = |i: usize| corners.get(i).copied().ok_or(StepError::CountOverflow);
    let vertex = |i: usize| verts.get(i).copied().ok_or(StepError::CountOverflow);
    for (edge, (a, b)) in edges.iter_mut().zip(edge_pairs) {
        *edge = w.emit_line_edge(corner(a)?, corner(b)?, vertex(a)?, vertex(b)?).ok_or(
            StepError::InvalidPrimitive { shape, why: "degenerate box edge" },
        )?;
    }

    // 6 outward-oriented planar faces: (origin_corner, normal, ref_dir, [(edge_idx, sense); 4]).
    let face_defs: [(usize, D3, D3, [(usize, bool); 4]); 6] = [
        (0, [0.0, 0.0, -1.0], [1.0, 0.0, 0.0], [(3, false), (2, false), (1, false), (0, false)]),
        (4, [0.0, 0.0, 1.0], [1.0, 0.0, 0.0], [(4, true), (5, true), (6, true), (7, true)]),
        (0, [0.0, -1.0, 0.0], [1.0, 0.0, 0.0], [(0, true), (9, true), (4, false), (8, false)]),
        (2, [0.0, 1.0, 0.0], [-1.0, 0.0, 0.0], [(2, true), (11, true), (6, false), (10, false)]),
        (0, [-1.0, 0.0, 0.0], [0.0, -1.0, 0.0], [(3, true), (8, true), (7, false), (11, false)]),
        (1, [1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [(1, true), (10, true), (5, false), (9, false)]),
    ];
    let mut faces = [0u64; 6];
    for (face, (c_idx, normal, ref_dir, loop_edges)) in faces.iter_mut().zip(face_defs) {
        let ax = w.emit_axis2(corner(c_idx)?, normal, ref_dir);
        let plane = w.emit_plane(ax);
        let mut oes = [0u64; 4];
        for (oe, (e_idx, sense)) in oes.iter_mut().zip(loop_edges) {
            let edge = *edges.get(e_idx).ok_or(StepError::CountOverflow)?;
            *oe = w.emit_oriented_edge(edge, sense);
        }
        *face = w.emit_face_from_edges(plane, &oes);
    }
    Ok(w.emit_solid(name, &faces))
}

fn emit_cylinder(
    w: &mut StepWriter<'_, '_>,
    shape: usize,
    name: &str,
    axis: StepAxis,
    radius: f64,
    height: f64,
) -> Result<u64, StepError> {
    if !(radius.is_finite() && radius > 0.0 && height.is_finite() && height > 0.0) {
        return Err(StepError::InvalidPrimitive { shape, why: "cylinder requires finite positive radius and height" });
    }
    let f = validate_frame(shape, axis)?;
    let top_origin = add(f.o, scale(f.w, height));
    let p_bot = add(f.o, scale(f.u, radius));
    let p_top = add(top_origin, scale(f.u, radius));
    w.check_geometry(shape, &[f.o, top_origin, p_bot, p_top], &[radius])?;

    let v_bot = w.emit_vertex(p_bot);
    let v_top = w.emit_vertex(p_top);

    let bot_axis = w.emit_axis2(f.o, f.w, f.u);
    let top_axis = w.emit_axis2(top_origin, f.w, f.u);

    let e_bot = w.emit_circle_edge(bot_axis, radius, v_bot, v_bot);
    let e_top = w.emit_circle_edge(top_axis, radius, v_top, v_top);
    let e_seam = w.emit_line_edge(p_bot, p_top, v_bot, v_top).ok_or(
        StepError::InvalidPrimitive { shape, why: "degenerate cylinder seam" },
    )?;

    // Lateral CYLINDRICAL_SURFACE.
    let scaled_radius = radius * w.scale;
    let cyl_surf = w.emit_with(|out| {
        out.str("CYLINDRICAL_SURFACE('',#").int(bot_axis).byte(b',');
        put_step_real(out, scaled_radius);
        out.byte(b')');
    });
    let oe_bot = w.emit_oriented_edge(e_bot, true);
    let oe_seam_up = w.emit_oriented_edge(e_seam, true);
    let oe_top_rev = w.emit_oriented_edge(e_top, false);
    let oe_seam_dn = w.emit_oriented_edge(e_seam, false);
    let f_lat = w.emit_face_from_edges(cyl_surf, &[oe_bot, oe_seam_up, oe_top_rev, oe_seam_dn]);

    // Bottom cap PLANE (normal = -w).
    let bot_cap_axis = w.emit_axis2(f.o, scale(f.w, -1.0), f.u);
    let f_bot = w.emit_cap(bot_cap_axis, e_bot, false);
    let f_top = w.emit_cap(top_axis, e_top, true);

    Ok(w.emit_solid(name, &[f_lat, f_bot, f_top]))
}

fn emit_sphere(
    w: &mut StepWriter<'_, '_>,
    shape: usize,
    name: &str,
    center: D3,
    radius: f64,
) -> Result<u64, StepError> {
    if !all_finite(center) || !(radius.is_finite() && radius > 0.0) {
        return Err(StepError::InvalidPrimitive { shape, why: "sphere requires finite center and positive radius" });
    }
    let [x, y, z] = center;
    let p_south = [x, y, z - radius];
    let p_north = [x, y, z + radius];
    w.check_geometry(shape, &[center, p_south, p_north], &[radius])?;
    if p_south == p_north {
        return Err(StepError::InvalidPrimitive { shape, why: "sphere poles coincide" });
    }
    let scaled_radius = radius * w.scale;
    let sphere_axis = w.emit_axis2(center, [0.0, 0.0, 1.0], [1.0, 0.0, 0.0]);
    let surf = w.emit_with(|out| {
        out.str("SPHERICAL_SURFACE('',#").int(sphere_axis).byte(b',');
        put_step_real(out, scaled_radius);
        out.byte(b')');
    });

    let v_s = w.emit_vertex(p_south);
    let v_n = w.emit_vertex(p_north);

    // Meridian seam circle in the XZ plane (normal = -Y).
    let seam_axis = w.emit_axis2(center, [0.0, -1.0, 0.0], [0.0, 0.0, -1.0]);
    let e_seam = w.emit_circle_edge(seam_axis, radius, v_s, v_n);
    let oe_fwd = w.emit_oriented_edge(e_seam, true);
    let oe_rev = w.emit_oriented_edge(e_seam, false);
    let face = w.emit_face_from_edges(surf, &[oe_fwd, oe_rev]);

    Ok(w.emit_solid(name, &[face]))
}

fn emit_cone(
    w: &mut StepWriter<'_, '_>,
    shape: usize,
    name: &str,
    axis: StepAxis,
    bottom_radius: f64,
    top_radius: f64,
    height: f64,
) -> Result<u64, StepError> {
    if !(bottom_radius.is_finite()
        && top_radius.is_finite()
        && height.is_finite()
        && bottom_radius >= 0.0
        && top_radius >= 0.0
        && height > 0.0
        && (bottom_radius > 0.0 || top_radius > 0.0))
    {
        return Err(StepError::InvalidPrimitive {
            shape,
            why: "cone requires finite non-negative radii (at least one positive) and positive height",
        });
    }
    let dr = (top_radius - bottom_radius).abs();
    if dr == 0.0 {
        return Err(StepError::InvalidPrimitive {
            shape,
            why: "cone requires distinct bottom_radius and top_radius (use Cylinder when equal)",
        });
    }
    let f = validate_frame(shape, axis)?;
    // Divide the smaller positive length by the larger to avoid slope overflow.
    let semi_angle = if dr > height {
        HALF_PI - atan_unit(height / dr)
    } else {
        atan_unit(dr / height)
    };
    if !(semi_angle > 0.0 && semi_angle < HALF_PI) {
        return Err(StepError::InvalidPrimitive { shape, why: "unrepresentable cone angle" });
    }
    let top_origin = add(f.o, scale(f.w, height));
    let p_bot = add(f.o, scale(f.u, bottom_radius));
    let p_top = add(top_origin, scale(f.u, top_radius));
    w.check_geometry(shape, &[f.o, top_origin, p_bot, p_top], &[bottom_radius, top_radius])?;

    // ISO 10303-42 CONICAL_SURFACE expands in its +Z direction with radius(z) = r0 + z * tan(semi_angle).
    let (cone_axis, cone_base_r) = if top_radius > bottom_radius {
        (w.emit_axis2(f.o, f.w, f.u), bottom_radius)
    } else {
        (w.emit_axis2(top_origin, scale(f.w, -1.0), f.u), top_radius)
    };
    let scaled_radius = cone_base_r * w.scale;
    let cone_surf = w.emit_with(|out| {
        out.str("CONICAL_SURFACE('',#").int(cone_axis).byte(b',');
        put_step_real(out, scaled_radius);
        out.byte(b',');
        put_step_real(out, semi_angle);
        out.byte(b')');
    });

    let v_bot = w.emit_vertex(p_bot);
    let v_top = w.emit_vertex(p_top);

    let e_seam = w.emit_line_edge(p_bot, p_top, v_bot, v_top).ok_or(
        StepError::InvalidPrimitive { shape, why: "degenerate cone seam" },
    )?;

    let mut face_buf = [0u64; 3];
    let mut face_count = 0usize;

    let mut loop_buf = [0u64; 4];
    let mut loop_len = 0usize;

    let e_bot = if bottom_radius > 0.0 {
        let bot_ax = w.emit_axis2(f.o, f.w, f.u);
        let ec = w.emit_circle_edge(bot_ax, bottom_radius, v_bot, v_bot);
        *loop_buf.get_mut(loop_len).ok_or(StepError::CountOverflow)? = w.emit_oriented_edge(ec, true);
        loop_len += 1;
        Some(ec)
    } else {
        None
    };

    *loop_buf.get_mut(loop_len).ok_or(StepError::CountOverflow)? = w.emit_oriented_edge(e_seam, true);
    loop_len += 1;

    let e_top = if top_radius > 0.0 {
        let top_ax = w.emit_axis2(top_origin, f.w, f.u);
        let ec = w.emit_circle_edge(top_ax, top_radius, v_top, v_top);
        *loop_buf.get_mut(loop_len).ok_or(StepError::CountOverflow)? = w.emit_oriented_edge(ec, false);
        loop_len += 1;
        Some((ec, top_ax))
    } else {
        None
    };

    *loop_buf.get_mut(loop_len).ok_or(StepError::CountOverflow)? = w.emit_oriented_edge(e_seam, false);
    loop_len += 1;

    let loop_edges = loop_buf.get(..loop_len).ok_or(StepError::CountOverflow)?;
    *face_buf.get_mut(face_count).ok_or(StepError::CountOverflow)? = w.emit_face_from_edges(cone_surf, loop_edges);
    face_count += 1;

    if let Some(ec) = e_bot {
        let bot_cap_ax = w.emit_axis2(f.o, scale(f.w, -1.0), f.u);
        *face_buf.get_mut(face_count).ok_or(StepError::CountOverflow)? = w.emit_cap(bot_cap_ax, ec, false);
        face_count += 1;
    }

    if let Some((ec, top_ax)) = e_top {
        *face_buf.get_mut(face_count).ok_or(StepError::CountOverflow)? = w.emit_cap(top_ax, ec, true);
        face_count += 1;
    }

    Ok(w.emit_solid(name, face_buf.get(..face_count).ok_or(StepError::CountOverflow)?))
}

fn emit_torus(
    w: &mut StepWriter<'_, '_>,
    shape: usize,
    name: &str,
    axis: StepAxis,
    major_radius: f64,
    minor_radius: f64,
) -> Result<u64, StepError> {
    if !(major_radius.is_finite()
        && minor_radius.is_finite()
        && minor_radius > 0.0
        && major_radius > minor_radius)
    {
        return Err(StepError::InvalidPrimitive {
            shape,
            why: "torus requires finite radii with major_radius > minor_radius > 0",
        });
    }
    let f = validate_frame(shape, axis)?;
    let outer_radius = major_radius + minor_radius;
    let p_seam = add(f.o, scale(f.u, outer_radius));
    let minor_center = add(f.o, scale(f.u, major_radius));
    w.check_geometry(shape, &[f.o, p_seam, minor_center], &[outer_radius, major_radius, minor_radius])?;
    let scaled_major = major_radius * w.scale;
    let scaled_minor = minor_radius * w.scale;
    let torus_axis = w.emit_axis2(f.o, f.w, f.u);
    let surf = w.emit_with(|out| {
        out.str("TOROIDAL_SURFACE('',#").int(torus_axis).byte(b',');
        put_step_real(out, scaled_major);
        out.byte(b',');
        put_step_real(out, scaled_minor);
        out.byte(b')');
    });

    let v_seam = w.emit_vertex(p_seam);

    let e_major = w.emit_circle_edge(torus_axis, outer_radius, v_seam, v_seam);
    let minor_axis = w.emit_axis2(minor_center, scale(f.v, -1.0), f.u);
    let e_minor = w.emit_circle_edge(minor_axis, minor_radius, v_seam, v_seam);

    let oe_maj_t = w.emit_oriented_edge(e_major, true);
    let oe_min_t = w.emit_oriented_edge(e_minor, true);
    let oe_maj_f = w.emit_oriented_edge(e_major, false);
    let oe_min_f = w.emit_oriented_edge(e_minor, false);
    let face = w.emit_face_from_edges(surf, &[oe_maj_t, oe_min_t, oe_maj_f, oe_min_f]);

    Ok(w.emit_solid(name, &[face]))
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct UndirEdge {
    lo: u32,
    hi: u32,
}

impl UndirEdge {
    #[inline]
    fn new(a: u32, b: u32) -> (UndirEdge, bool) {
        if a <= b {
            (UndirEdge { lo: a, hi: b }, true)
        } else {
            (UndirEdge { lo: b, hi: a }, false)
        }
    }
}

fn emit_verified_mesh(
    w: &mut StepWriter<'_, '_>,
    shape: usize,
    name: &str,
    mesh: &Verified<'_>,
    scratch: Alloc<'_>,
    solid_ids: &mut blaze_own::cap::Vec<u64>,
) -> Result<(), StepError> {
    let view = mesh.view();
    let spots = crate::guard(mesh.spots(scratch)?, scratch);
    let position = |v| view.positions().get(idx(v)).copied().map(wide).ok_or(StepError::CountOverflow);
    let point = |spot| {
        let vertex = *spots.first.get(idx(spot)).ok_or(StepError::CountOverflow)?;
        position(vertex)
    };
    let triangle = |t| -> Result<[u32; 3], StepError> {
        let &[a, b, c] = view.triangles().get(idx(t)).ok_or(StepError::CountOverflow)?;
        let spot = |v| spots.of_vertex.get(idx(v)).copied().ok_or(StepError::CountOverflow);
        Ok([spot(a)?, spot(b)?, spot(c)?])
    };
    let n_tris = view.triangle_count();

    // 1. Share VERTEX_POINT and EDGE_CURVE across shading seams exactly as the verifier does.
    let mut vert_ids = crate::work_vec::<u64>(spots.first.len(), scratch)?;
    for &vertex in spots.first.iter() {
        let pm = position(vertex)?;
        let scaled = scale(pm, w.scale);
        if !all_finite(scaled) {
            return Err(StepError::DegenerateFace { shape, triangle: 0 });
        }
        let vp = w.emit_vertex(pm);
        with alloc = scratch { vert_ids.try_push(vp) }.map_err(|r| r.why)?;
    }

    // 2. Collect and deduplicate undirected mesh edges deterministically via sort.
    let n_tris_usize = idx(n_tris);
    let edge_count = n_tris_usize.checked_mul(3).ok_or(StepError::CountOverflow)?;
    let mut edges_key = crate::work_vec::<UndirEdge>(edge_count, scratch)?;
    for t in 0..n_tris {
        let [a, b, c] = triangle(t)?;
        for &(a, b) in &[(a, b), (b, c), (c, a)] {
            let (key, _) = UndirEdge::new(a, b);
            with alloc = scratch { edges_key.try_push(key) }.map_err(|r| r.why)?;
        }
    }
    edges_key.sort_unstable();
    edges_key.dedup();

    // 3. Emit one LINE + EDGE_CURVE per unique undirected edge.
    let mut edge_ids = crate::work_vec::<u64>(edges_key.len(), scratch)?;
    for &e in edges_key.iter() {
        let p0 = point(e.lo)?;
        let p1 = point(e.hi)?;
        let v0 = *vert_ids.get(idx(e.lo)).ok_or(StepError::CountOverflow)?;
        let v1 = *vert_ids.get(idx(e.hi)).ok_or(StepError::CountOverflow)?;
        let ec = w
            .emit_line_edge(p0, p1, v0, v1)
            .ok_or(StepError::DegenerateFace { shape, triangle: 0 })?;
        with alloc = scratch { edge_ids.try_push(ec) }.map_err(|r| r.why)?;
    }

    // 4. A CLOSED_SHELL must be connected. Split only when the proof
    // identifies multiple components, retaining triangle order within each.
    let count = mesh.proof().components();
    let components = if count > 1 { Some(crate::guard(blaze_cad_mesh::components(&view, scratch)?, scratch)) } else { None };
    // Prefix sums give each shell its own range in one face buffer. As we
    // append in triangle order, the write cursors become exclusive ends.
    let mut cursors = crate::work_vec::<usize>(idx(count), scratch)?;
    let mut faces = crate::work_vec::<u64>(n_tris_usize, scratch)?;
    with alloc = scratch {
        cursors.try_resize(idx(count), 0)?;
        faces.try_resize(n_tris_usize, 0)?;
    }
    if let Some(c) = &components {
        for &shell in c.of_triangle.iter() {
            *cursors.get_mut(idx(shell)).ok_or(StepError::CountOverflow)? += 1;
        }
        let mut start = 0;
        for cursor in cursors.iter_mut() {
            let len = *cursor;
            *cursor = start;
            start += len;
        }
    }
    for t in 0..n_tris {
        let [a, b, c] = triangle(t)?;
        let [p0, p1, p2] = [point(a)?, point(b)?, point(c)?];
        let Some(n) = unit(tri_normal(p0, p1, p2)) else {
            return Err(StepError::DegenerateFace { shape, triangle: t });
        };
        let Some(ref_dir) = unit(sub(p1, p0)) else {
            return Err(StepError::DegenerateFace { shape, triangle: t });
        };
        let ax = w.emit_axis2(p0, n, ref_dir);
        let plane = w.emit_plane(ax);
        let pairs = [(a, b), (b, c), (c, a)];
        let mut oes = [0u64; 3];
        for (oe, (a, b)) in oes.iter_mut().zip(pairs) {
            let (key, sense) = UndirEdge::new(a, b);
            let Ok(pos) = edges_key.binary_search(&key) else {
                return Err(StepError::DegenerateFace { shape, triangle: t });
            };
            *oe = w.emit_oriented_edge(*edge_ids.get(pos).ok_or(StepError::CountOverflow)?, sense);
        }
        let face = w.emit_face_from_edges(plane, &oes);
        let shell = match &components {
            Some(c) => idx(*c.of_triangle.get(idx(t)).ok_or(StepError::CountOverflow)?),
            None => 0,
        };
        let cursor = cursors.get_mut(shell).ok_or(StepError::CountOverflow)?;
        *faces.get_mut(*cursor).ok_or(StepError::CountOverflow)? = face;
        *cursor += 1;
    }

    let mut start = 0;
    for &end in cursors.iter() {
        let shell = faces.get(start..end).ok_or(StepError::CountOverflow)?;
        with alloc = scratch { solid_ids.try_push(w.emit_solid(name, shell)) }.map_err(|r| r.why)?;
        start = end;
    }
    Ok(())
}

#[inline]
fn all_finite(v: D3) -> bool {
    v.iter().all(|x| x.is_finite())
}

/// `atan(z)` for `0 <= z <= 1` via reduction to `|u| <= tan(pi/12) < 0.268` and alternating series.
fn atan_unit(z: f64) -> f64 {
    let (u, offset) = if z > TAN_PI_12 {
        ((SQRT_3 * z - 1.0) / (SQRT_3 + z), FRAC_PI_6)
    } else {
        (z, 0.0)
    };
    let u2 = u * u;
    let mut sum = 0.0;
    let mut term = u;
    let mut sign = 1.0;
    for k in 0u32..13 {
        let denom = f64::from(2 * k + 1);
        sum += sign * term / denom;
        term *= u2;
        sign = -sign;
    }
    offset + sum
}

/// Escape `text` into a STEP single-quoted string literal (`'` doubled, control chars sanitized).
fn step_escape(text: &str, out: &mut Bytes<'_, '_>) {
    for b in text.bytes() {
        match b {
            b'\'' => {
                out.str("''");
            }
            0x20..=0x7E => {
                out.byte(b);
            }
            _ => {
                out.byte(b'_');
            }
        }
    }
}

struct RealBuf {
    buf: [u8; 64],
    len: usize,
}

impl Put for RealBuf {
    fn put_str(&mut self, text: &str) {
        for (slot, byte) in self.buf.iter_mut().skip(self.len).zip(text.bytes()) {
            *slot = byte;
            self.len += 1;
        }
    }
}

/// Write `x` as a valid ISO 10303-21 REAL literal (canonical `+0.0`, always containing `.`,
/// uppercase `E` exponent).
fn put_step_real(out: &mut Bytes<'_, '_>, x: f64) {
    let v = crate::sink::canon(x);
    let mut rb = RealBuf { buf: [0u8; 64], len: 0 };
    rb.float_debug(v);
    // The significand and exponent are ASCII runs, each written in one batch.
    let digits = rb.buf.get(..rb.len).unwrap_or(&rb.buf);
    let mut parts = digits.splitn(2, |&b| b == b'e' || b == b'E');
    if let Some(mantissa) = parts.next() {
        out.raw(mantissa);
        if !mantissa.contains(&b'.') {
            out.str(".0");
        }
    }
    if let Some(exponent) = parts.next() {
        out.byte(b'E');
        out.raw(exponent);
    }
}
