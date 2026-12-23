//! 2D Tailor's Pattern IR, seam specifications, ease verification (`seam_ease_check`), and
//! deterministic 2D SVG flat-pattern export (`export_pattern_svg`).
//!
//! Every garment panel is authored in true flat 2D metric pattern coordinates `(u, v)` in metres:
//! - `u`: weft direction (horizontal around the body / across the panel).
//! - `v`: warp direction (vertical grainline / down the limb).
//!
//! Each panel is a 4-sided curvilinear Coons patch whose four sides (`Bottom`, `Right`, `Top`,
//! `Left`) may each be composed of one or more named [`SubEdge`] curves (straight segments,
//! quadratic Béziers, or cubic Béziers). Sewn edges are matched 1-to-1 by boundary vertex count
//! during meshing so every seam closes watertightly by construction.

#![blaze::sans_io]

use blaze_int::idx;
use blaze_math::{Vec2, Vec3, cos, round, sin};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap};
use blaze_text::Writes;
use blaze_units::Length;

use crate::{BytePut, MAX_ELEMENTS, Scratch};
use crate::fabric::Fabric;
use crate::grain::FabricGrain;

/// Identifies one of the four topological sides of a curvilinear Coons pattern panel.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Side {
    /// `t = 0`, parameterized left-to-right (`s: 0 -> 1`).
    Bottom,
    /// `s = 1`, parameterized bottom-to-top (`t: 0 -> 1`).
    Right,
    /// `t = 1`, parameterized left-to-right (`s: 0 -> 1`).
    Top,
    /// `s = 0`, parameterized bottom-to-top (`t: 0 -> 1`).
    Left,
}

/// A parametric 2D curve segment in flat pattern coordinates (metres).
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Curve2D {
    Line { p0: Vec2, p1: Vec2 },
    Quad { p0: Vec2, p1: Vec2, p2: Vec2 },
    Cubic { p0: Vec2, p1: Vec2, p2: Vec2, p3: Vec2 },
}

impl Curve2D {
    const fn point([x, y]: [f64; 2]) -> Vec2 {
        Vec2::new(x, y)
    }

    #[inline]
    pub const fn line(p0: [f64; 2], p1: [f64; 2]) -> Self {
        Self::Line { p0: Self::point(p0), p1: Self::point(p1) }
    }

    #[inline]
    pub const fn quad(p0: [f64; 2], p1: [f64; 2], p2: [f64; 2]) -> Self {
        Self::Quad { p0: Self::point(p0), p1: Self::point(p1), p2: Self::point(p2) }
    }

    #[inline]
    pub const fn cubic(p0: [f64; 2], p1: [f64; 2], p2: [f64; 2], p3: [f64; 2]) -> Self {
        Self::Cubic {
            p0: Self::point(p0),
            p1: Self::point(p1),
            p2: Self::point(p2),
            p3: Self::point(p3),
        }
    }

    /// Evaluate the curve at `t in [0, 1]`.
    #[inline]
    pub fn eval(&self, t: f64) -> Vec2 {
        if !t.is_finite() {
            return self.start();
        }
        let u = 1.0 - t;
        match *self {
            Self::Line { p0, p1 } => p0 * u + p1 * t,
            Self::Quad { p0, p1, p2 } => p0 * (u * u) + p1 * (2.0 * u * t) + p2 * (t * t),
            Self::Cubic { p0, p1, p2, p3 } => {
                let u2 = u * u;
                let t2 = t * t;
                p0 * (u2 * u) + p1 * (3.0 * u2 * t) + p2 * (3.0 * u * t2) + p3 * (t2 * t)
            }
        }
    }

    /// Start point (`t = 0`).
    #[inline]
    pub const fn start(&self) -> Vec2 {
        match *self {
            Self::Line { p0, .. } | Self::Quad { p0, .. } | Self::Cubic { p0, .. } => p0,
        }
    }

    /// End point (`t = 1`).
    #[inline]
    pub const fn end(&self) -> Vec2 {
        match *self {
            Self::Line { p1, .. } => p1,
            Self::Quad { p2, .. } => p2,
            Self::Cubic { p3, .. } => p3,
        }
    }

    /// Deterministic Simpson / 32-segment chord arc length in metres.
    pub fn arc_length(&self) -> f64 {
        match *self {
            Self::Line { p0, p1 } => (p1 - p0).length(),
            Self::Quad { .. } | Self::Cubic { .. } => {
                const STEPS: u32 = 32;
                let mut total = 0.0;
                let mut prev = self.start();
                for i in 1..=STEPS {
                    let t = f64::from(i) / f64::from(STEPS);
                    let cur = self.eval(t);
                    total += (cur - prev).length();
                    prev = cur;
                }
                total
            }
        }
    }

    /// Sample `n + 1` points parameterized uniformly by arc length along this curve.
    pub fn eval_arc_fraction(&self, frac: f64) -> Vec2 {
        if !frac.is_finite() || frac <= 0.0 || frac >= 1.0 {
            return self.eval(frac.clamp(0.0, 1.0));
        }
        // A common scale keeps squared chords finite without changing arc fractions.
        let extent = |p: Vec2| p.x.abs().max(p.y.abs()).max(1.0);
        let (scaled, scale) = match *self {
            Self::Line { .. } => return self.eval(frac),
            Self::Quad { p0, p1, p2 } => {
                let scale = 1.0 / extent(p0).max(extent(p1)).max(extent(p2));
                (Self::Quad { p0: p0 * scale, p1: p1 * scale, p2: p2 * scale }, scale)
            }
            Self::Cubic { p0, p1, p2, p3 } => {
                let scale = 1.0 / extent(p0).max(extent(p1)).max(extent(p2)).max(extent(p3));
                (Self::Cubic {
                    p0: p0 * scale, p1: p1 * scale, p2: p2 * scale, p3: p3 * scale,
                }, scale)
            }
        };
        const LUT: u32 = 32;
        let mut cum = [0.0f64; idx(LUT)];
        let steps = f64::from(LUT);
        let mut prev = scaled.start();
        let mut total = 0.0;
        for (i, end) in (1u32..).zip(cum.iter_mut()) {
            let t = f64::from(i) / steps;
            let cur = scaled.eval(t);
            total += (cur - prev).length();
            *end = total;
            prev = cur;
        }
        if !total.is_finite() {
            return self.eval(frac);
        }
        let tolerance = 1e-12 * scale;
        if total <= tolerance {
            return self.start();
        }
        let target = frac * total;
        let mut start = 0.0;
        for (lo, end) in (0u32..).zip(cum) {
            if end >= target {
                let seg = end - start;
                let alpha = if seg > tolerance { (target - start) / seg } else { 0.0 };
                return self.eval((f64::from(lo) + alpha) / steps);
            }
            start = end;
        }
        self.end()
    }
}

/// One named sub-edge along one of a panel's four sides.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct SubEdge {
    pub name: &'static str,
    pub curve: Curve2D,
    /// Number of discrete mesh segments along this sub-edge (`>= 1`).
    /// For two edges sewn together by a [`SeamSpec`], both edges must share the same `segments`
    /// count (automatically validated during meshing).
    pub segments: u32,
}

impl SubEdge {
    #[inline]
    pub const fn new(name: &'static str, curve: Curve2D, segments: u32) -> Self {
        Self { name, curve, segments }
    }
}

/// How a flat 2D pattern panel `(u, v)` is initially draped/wrapped into 3D around the mannequin
/// before the sewing and gravity simulation begins.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Wrap3D {
    /// Wrap around a vertical Y-axis elliptical cylinder:
    /// - `u` maps to angle `angle_center + (u - u_center) / radius_ref` around `+Y`
    ///   (with `angle = 0` at `-Z` front, `+pi/2` at `+X` right, `-pi/2` at `-X` left, `pi` at `+Z` back).
    /// - `v` maps directly to world `Y = y_origin + v`.
    VerticalCylinder {
        center_x: f64,
        center_z: f64,
        y_origin: f64,
        radius_x: f64,
        radius_z: f64,
        /// Optional linear taper of `(radius_x, radius_z)` per metre of `v`.
        taper_x: f64,
        taper_z: f64,
        u_center: f64,
        angle_center: f64,
        /// Effective arc-length radius converting `du` to radians (`dtheta = du / arc_radius`).
        arc_radius: f64,
    },
    /// Wrap around an arbitrary limb tube (e.g. left/right arm along `±X`, or tilted leg):
    /// - `v` maps along `axis` from `origin` (`p_axis = origin + axis * v`).
    /// - `u` maps to angle `angle_center + (u - u_center) / arc_radius` around `axis`,
    ///   with `angle = 0` along `ref_radial` and `+pi/2` along `axis x ref_radial`.
    LimbTube {
        origin: Vec3,
        axis: Vec3,
        ref_radial: Vec3,
        radius_a: f64,
        radius_b: f64,
        /// Linear taper of `(radius_a, radius_b)` per metre of `v`.
        taper_a: f64,
        taper_b: f64,
        u_center: f64,
        angle_center: f64,
        arc_radius: f64,
    },
    /// Flat planar placement in 3D: `origin + u_axis * u + v_axis * v`.
    Planar {
        origin: Vec3,
        u_axis: Vec3,
        v_axis: Vec3,
    },
}

impl Wrap3D {
    /// Map a 2D flat-pattern point `(u, v)` to its initial 3D pre-sewing position.
    /// Returns the zero vector for an unrepresentable placement.
    pub fn map(&self, p: Vec2) -> Vec3 {
        self.checked_map(p).unwrap_or(Vec3::ZERO)
    }

    pub(crate) fn checked_map(&self, p: Vec2) -> Option<Vec3> {
        let u = p.x;
        let v = p.y;
        let tapered = |radius: f64, taper: f64, minimum: f64| {
            let value = radius + taper * v;
            value.is_finite().then_some(value.max(minimum))
        };
        let angle = |center: f64, offset: f64, radius: f64| {
            if !radius.is_finite() || !offset.is_finite() {
                return None;
            }
            let theta = center + offset / radius.max(1e-4);
            theta.is_finite().then_some(theta)
        };
        let point = match *self {
            Self::VerticalCylinder {
                center_x,
                center_z,
                y_origin,
                radius_x,
                radius_z,
                taper_x,
                taper_z,
                u_center,
                angle_center,
                arc_radius,
            } => {
                let theta = angle(angle_center, u - u_center, arc_radius)?;
                let rx = tapered(radius_x, taper_x, 0.01)?;
                let rz = tapered(radius_z, taper_z, 0.01)?;
                // glTF Y-up convention matching spacer.glb: front = -Z, right = +X, left = -X, back = +Z.
                let x = center_x + rx * sin(theta);
                let z = center_z - rz * cos(theta);
                let y = y_origin + v;
                Vec3::new(x, y, z)
            }
            Self::LimbTube {
                origin,
                axis,
                ref_radial,
                radius_a,
                radius_b,
                taper_a,
                taper_b,
                u_center,
                angle_center,
                arc_radius,
            } => {
                let ax = axis.normalized()?;
                let ra_dir = (ref_radial - ax * ref_radial.dot(ax)).normalized()?;
                let rb_dir = ax.cross(ra_dir).normalized()?;
                let theta = angle(angle_center, u - u_center, arc_radius)?;
                let ra = tapered(radius_a, taper_a, 0.008)?;
                let rb = tapered(radius_b, taper_b, 0.008)?;
                origin + ax * v + ra_dir * (ra * cos(theta)) + rb_dir * (rb * sin(theta))
            }
            Self::Planar { origin, u_axis, v_axis } => origin + u_axis * u + v_axis * v,
        };
        (point.x.is_finite() && point.y.is_finite() && point.z.is_finite()).then_some(point)
    }
}

/// Pinning rule applied to a named sub-edge during simulation.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct PinSpec {
    pub panel: &'static str,
    pub edge: &'static str,
    /// `1.0` = completely fixed to initial 3D position; `(0.0..1.0)` = soft elastic tether
    /// back to initial 3D position (lets fabric settle naturally while preventing slip-off).
    pub stiffness: f64,
    /// Only active during sewing (`true`), or kept through gravity settle (`false`).
    pub sewing_only: bool,
}

/// Elastic/gather rule shrinking or stretching a named edge's rest length (e.g. rib cuff, waistband).
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct ElasticSpec {
    pub panel: &'static str,
    pub edge: &'static str,
    /// Factor applied to rest edge lengths along this sub-edge (e.g. `0.88` gathers by 12%).
    pub rest_scale: f64,
}

/// A 2D-attached structural pocket, flap, storm placket, or reinforcement patch built cleanly
/// outward along the draped single-sided outer surface normal (zero 2-sided shrinkwrap origami!).
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct SurfacePatchSpec {
    pub name: &'static str,
    pub panel: &'static str,
    /// Normalized `(s, t)` bounds in `[0, 1] x [0, 1]` on the host panel's Coons grid.
    pub s_min: f64,
    pub s_max: f64,
    pub t_min: f64,
    pub t_max: f64,
    /// Outward bellows extrusion depth in metres (e.g. `0.008..0.016` for cargo pocket).
    pub depth: Length,
    /// Subtle dome bulge at the centre of the pocket/flap for realistic padded volume.
    pub crown: Length,
    /// Bevel taper inset around the perimeter (`0.0..0.35`) for crisp tailored stitched edges.
    pub edge_bevel: f64,
    /// Optional separate angled top flap height fraction (`0.0` = no flap, `0.25..0.38` = pocket flap).
    pub flap_fraction: f64,
    /// Optional corner chamfer at the bottom corners (classic military field pocket bevel).
    pub bottom_chamfer: f64,
    /// Fabric index in `PatternColumns::fabrics` for the pocket body.
    pub fabric_idx: usize,
    /// Optional distinct fabric index for the flap (e.g. ballistic Cordura flap on canvas pocket).
    pub flap_fabric_idx: Option<usize>,
    /// Add a real folded central vertical military box-pleat channel down the pocket face.
    pub box_pleat: bool,
}

/// Rigid hardware piece (snap button, zipper pull, belt Cobra buckle, grommet) mounted directly
/// to the draped tangent frame `(T, B, N)` of a host panel at `(s, t)`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum HardwareKind {
    /// Cylindrical bevelled snap button (`radius`, `height`).
    SnapButton { radius: Length, height: Length },
    /// Raised bevelled bar / zipper pull tab (`width`, `length`, `thickness`).
    ZipperPull { width: Length, length: Length, thickness: Length },
    /// Rectangular tactical Cobra buckle plate (`width`, `height`, `thickness`).
    Buckle { width: Length, height: Length, thickness: Length },
    /// Vertical zipper teeth rail along `t` (`width`, `height_t`, `thickness`).
    ZipperRail { width: Length, length_m: f64, thickness: Length },
}

#[derive(Clone, Copy, PartialEq, Debug)]
pub struct HardwareMount {
    pub name: &'static str,
    pub panel: &'static str,
    pub s: f64,
    pub t: f64,
    pub normal_offset: Length,
    pub kind: HardwareKind,
    pub fabric_idx: usize,
}

/// Each side owns its storage while the remaining sides are still fallible.
pub struct PanelEdge<'a>(Scratch<'a, SubEdge>);

impl<'a> PanelEdge<'a> {
    pub fn new(alloc: Alloc<'a>, items: &[SubEdge]) -> Result<Self, AllocFailure> {
        let mut edge = Scratch::new(alloc);
        edge.try_extend_from_slice(items)?;
        Ok(Self(edge))
    }
}

/// A 4-sided curvilinear garment pattern panel.
pub struct PanelSpec<'a> {
    pub name: &'static str,
    /// Garment dressing layer (`0` = base undershirt, `1` = trousers, `2` = outer field jacket).
    pub layer: u8,
    pub fabric_idx: usize,
    /// Optional inner lining fabric index used when rim-solidifying near open edges.
    pub lining_fabric_idx: Option<usize>,
    pub bottom: PanelEdge<'a>,
    pub right: PanelEdge<'a>,
    pub top: PanelEdge<'a>,
    pub left: PanelEdge<'a>,
    pub wrap: Wrap3D,
    /// Whether this panel's outer surface normal should be flipped (`false` = `du x dv` points outward).
    pub flip_normal: bool,
    /// Physical fabric grain orientation & independent texture UV transform (default straight grain).
    pub grain: FabricGrain = FabricGrain::STRAIGHT,
}

impl<'a> PanelSpec<'a> {
    /// Total segment count along a side.
    pub fn side_segments(&self, side: Side) -> u32 {
        let edges = self.side_edges(side);
        let mut total = 0u32;
        for e in edges.iter() {
            total = total.saturating_add(e.segments);
        }
        total
    }

    pub fn side_edges(&self, side: Side) -> &[SubEdge] {
        match side {
            Side::Bottom => self.bottom.0.as_slice(),
            Side::Right => self.right.0.as_slice(),
            Side::Top => self.top.0.as_slice(),
            Side::Left => self.left.0.as_slice(),
        }
    }

    /// Find a sub-edge by name and return `(Side, start_seg_index, &SubEdge)`.
    pub fn find_edge(&self, name: &str) -> Option<(Side, u32, &SubEdge)> {
        for side in [Side::Bottom, Side::Right, Side::Top, Side::Left] {
            let mut offset = 0u32;
            for e in self.side_edges(side) {
                let end = offset.checked_add(e.segments)?;
                if e.name == name {
                    return Some((side, offset, e));
                }
                offset = end;
            }
        }
        None
    }

    /// Walk subedges once, recording a shared endpoint only on the preceding edge.
    pub(crate) fn sample_side<'s>(&self, side: Side, alloc: Alloc<'s>) -> Result<Scratch<'s, Vec2>, AllocFailure> {
        let mut points = Scratch::new(alloc);
        // Count the endpoint in the same u32 domain as grid vertices. A saturated
        // segment total cannot represent a full side, even on a 64-bit host.
        let count = self.side_segments(side);
        let vertices = count.checked_add(1).filter(|&n| idx(n) <= MAX_ELEMENTS)
            .ok_or(AllocFailure::CapacityOverflow { what: "panel side", len: idx(count), additional: 1 })?;
        points.try_reserve_exact(idx(vertices))?;
        for edge in self.side_edges(side) {
            let first = if points.as_slice().is_empty() { 0 } else { 1 };
            for k in first..=edge.segments {
                let fraction = f64::from(k) / f64::from(edge.segments.max(1));
                crate::push(&mut points, edge.curve.eval_arc_fraction(fraction))?;
            }
        }
        Ok(points)
    }

    /// Evaluate a point on one of the 4 sides at discrete vertex index `k in 0..=side_segments(side)`.
    pub fn eval_side_vertex(&self, side: Side, k: u32) -> Vec2 {
        let edges = self.side_edges(side);
        let mut offset = 0u32;
        for (idx, e) in edges.iter().enumerate() {
            let end = offset.saturating_add(e.segments);
            if k <= end || idx + 1 == edges.len() {
                let local = k.saturating_sub(offset);
                let frac = if e.segments == 0 { 0.0 } else { f64::from(local) / f64::from(e.segments) };
                return e.curve.eval_arc_fraction(frac.clamp(0.0, 1.0));
            }
            offset = end;
        }
        Vec2::new(0.0, 0.0)
    }
}

/// A seam joining two named sub-edges on two panels (or on the same panel, e.g. cylindrical sleeve).
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct SeamSpec {
    pub name: &'static str,
    pub panel_a: &'static str,
    pub edge_a: &'static str,
    pub panel_b: &'static str,
    pub edge_b: &'static str,
    /// Reverse vertex traversal order on `edge_b` when matching vertices 1-to-1.
    pub reversed: bool,
    /// Maximum allowed fractional arc-length difference (e.g. `0.15` = 15% sleeve cap ease).
    pub max_ease: f64,
    /// Flat-felled seam trench indentation applied after draping (`0.0` = smooth invisible weld).
    pub topstitch_depth: Length,
    /// Optional rest dihedral angle across this seam in radians (`0.0` = flat, `> 0` = folded crease).
    pub fold_angle_rad: f64,
    /// Whether this seam is topologically welded after sewing (almost always `true`).
    pub weld: bool,
}

impl SeamSpec {
    #[inline]
    pub const fn flat(
        name: &'static str,
        panel_a: &'static str,
        edge_a: &'static str,
        panel_b: &'static str,
        edge_b: &'static str,
    ) -> Self {
        Self {
            name,
            panel_a,
            edge_a,
            panel_b,
            edge_b,
            reversed: false,
            max_ease: 0.12,
            topstitch_depth: Length::nm(800_000),
            fold_angle_rad: 0.0,
            weld: true,
        }
    }
}

/// An internal stitch line attaching one named sub-edge of a secondary panel (e.g. a real
/// simulated hanging pocket flap, folded collar leaf, or belt loop) directly onto an arbitrary
/// interior line `(s0, t0) -> (s1, t1)` of a host panel during physics simulation!
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct InternalSeamSpec {
    pub name: &'static str,
    /// Host panel whose interior surface receives the stitch line.
    pub host_panel: &'static str,
    /// Start `(s0, t0)` and end `(s1, t1)` in normalized `[0, 1]^2` grid coordinates on `host_panel`.
    pub host_s0: f64,
    pub host_t0: f64,
    pub host_s1: f64,
    pub host_t1: f64,
    /// Attached sub-panel name and its stitched boundary edge name.
    pub sub_panel: &'static str,
    pub sub_edge: &'static str,
    /// Reverse traversal order along `sub_edge`.
    pub reversed: bool,
    /// Outward offset from the host surface along host normal (e.g. `2 mm` so flap sits proud).
    pub normal_offset: Length,
    /// Optional target fold angle at the stitch hinge (e.g. `1.45 rad` for a turned-down collar leaf).
    pub fold_angle_rad: f64,
    /// Flat-felled topstitch indentation depth along the stitch line.
    pub topstitch_depth: Length,
}

/// Complete parametric garment pattern collection.
pub struct PatternSet<'a>(crate::Storage<'a, PatternColumns<'a>>);

#[blaze::linear]
pub struct PatternColumns<'a> {
    pub fabrics: cap::Vec<Fabric>,
    pub panels: cap::Vec<PanelSpec<'a>>,
    pub seams: cap::Vec<SeamSpec>,
    pub internal_seams: cap::Vec<InternalSeamSpec>,
    pub pins: cap::Vec<PinSpec>,
    pub elastics: cap::Vec<ElasticSpec>,
    pub patches: cap::Vec<SurfacePatchSpec>,
    pub hardware: cap::Vec<HardwareMount>,
}

impl DropWith<Alloc<'_>> for PatternColumns<'_> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.fabrics.drop_with(alloc);
        // Dropping the panel elements releases each side through its original grant.
        self.panels.drop_with(alloc);
        self.seams.drop_with(alloc);
        self.internal_seams.drop_with(alloc);
        self.pins.drop_with(alloc);
        self.elastics.drop_with(alloc);
        self.patches.drop_with(alloc);
        self.hardware.drop_with(alloc);
    }
}

impl<'a> PatternSet<'a> {
    pub fn new(alloc: Alloc<'a>) -> Self {
        Self(crate::owned(PatternColumns {
            fabrics: cap::Vec::new(),
            panels: cap::Vec::new(),
            seams: cap::Vec::new(),
            internal_seams: cap::Vec::new(),
            pins: cap::Vec::new(),
            elastics: cap::Vec::new(),
            patches: cap::Vec::new(),
            hardware: cap::Vec::new(),
        }, alloc))
    }

    pub fn get(&self) -> &PatternColumns<'a> {
        &self.0.0
    }

    /// Mutate panel parameters without granting access to the backing allocation.
    pub fn panels_mut(&mut self) -> &mut [PanelSpec<'a>] {
        self.0.0.panels.as_mut_slice()
    }

    pub fn push_fabric(&mut self, value: Fabric) -> Result<(), AllocFailure> {
        let (columns, alloc) = &mut *self.0;
        crate::push_in(&mut columns.fabrics, value, *alloc)
    }

    pub fn push_panel(&mut self, value: PanelSpec<'a>) -> Result<(), AllocFailure> {
        let (columns, alloc) = &mut *self.0;
        crate::push_in(&mut columns.panels, value, *alloc)
    }

    pub fn push_seam(&mut self, value: SeamSpec) -> Result<(), AllocFailure> {
        let (columns, alloc) = &mut *self.0;
        crate::push_in(&mut columns.seams, value, *alloc)
    }

    pub fn push_internal_seam(&mut self, value: InternalSeamSpec) -> Result<(), AllocFailure> {
        let (columns, alloc) = &mut *self.0;
        crate::push_in(&mut columns.internal_seams, value, *alloc)
    }

    pub fn push_pin(&mut self, value: PinSpec) -> Result<(), AllocFailure> {
        let (columns, alloc) = &mut *self.0;
        crate::push_in(&mut columns.pins, value, *alloc)
    }

    pub fn push_elastic(&mut self, value: ElasticSpec) -> Result<(), AllocFailure> {
        let (columns, alloc) = &mut *self.0;
        crate::push_in(&mut columns.elastics, value, *alloc)
    }

    pub fn push_patch(&mut self, value: SurfacePatchSpec) -> Result<(), AllocFailure> {
        let (columns, alloc) = &mut *self.0;
        crate::push_in(&mut columns.patches, value, *alloc)
    }

    pub fn push_hardware(&mut self, value: HardwareMount) -> Result<(), AllocFailure> {
        let (columns, alloc) = &mut *self.0;
        crate::push_in(&mut columns.hardware, value, *alloc)
    }

    pub fn find_panel(&self, name: &str) -> Option<(usize, &PanelSpec<'a>)> {
        self.get().panels.iter().enumerate().find(|(_, p)| p.name == name)
    }
}

/// Finding reported when [`seam_ease_check`] detects an invalid or mismatched seam.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum SeamEaseFinding {
    Alloc(AllocFailure),
    DuplicatePanel { panel: &'static str },
    InvalidEdge { panel: &'static str, edge: &'static str },
    InvalidGeometry { seam: &'static str },
    MissingPanel { seam: &'static str, panel: &'static str },
    MissingEdge { seam: &'static str, panel: &'static str, edge: &'static str },
    SegmentCountMismatch { seam: &'static str, segs_a: u32, segs_b: u32 },
    ExcessiveEase { seam: &'static str, len_a: Length, len_b: Length, ease_ratio: f64, limit: f64 },
}

/// Resolve names once for bulk operations. Panel indices refer to the unfiltered pattern set.
pub(crate) struct PatternIndex<'a> {
    panels: Scratch<'a, (&'static str, usize)>,
    edges: Scratch<'a, ((usize, &'static str), Side, u32, &'a SubEdge)>,
}

impl<'a> PatternIndex<'a> {
    pub(crate) fn new(patterns: &'a PatternSet<'_>, alloc: Alloc<'a>) -> Result<Self, SeamEaseFinding> {
        if patterns.get().panels.len() > MAX_ELEMENTS {
            return Err(SeamEaseFinding::Alloc(AllocFailure::CapacityOverflow {
                what: "pattern panels", len: 0, additional: patterns.get().panels.len(),
            }));
        }
        let mut index = Self { panels: Scratch::new(alloc), edges: Scratch::new(alloc) };
        for (i, panel) in patterns.get().panels.iter().enumerate() {
            crate::push(&mut index.panels, (panel.name, i)).map_err(SeamEaseFinding::Alloc)?;
            for side in [Side::Bottom, Side::Right, Side::Top, Side::Left] {
                let mut offset = 0u32;
                let edges = panel.side_edges(side);
                if edges.len() > MAX_ELEMENTS - index.edges.len() {
                    return Err(SeamEaseFinding::Alloc(AllocFailure::CapacityOverflow {
                        what: "pattern edges", len: index.edges.len(), additional: edges.len(),
                    }));
                }
                for edge in edges {
                    if edge.segments == 0 {
                        return Err(SeamEaseFinding::InvalidEdge { panel: panel.name, edge: edge.name });
                    }
                    crate::push(&mut index.edges, ((i, edge.name), side, offset, edge)).map_err(SeamEaseFinding::Alloc)?;
                    offset = offset.checked_add(edge.segments)
                        .ok_or(SeamEaseFinding::InvalidEdge { panel: panel.name, edge: edge.name })?;
                }
            }
        }
        index.panels.as_mut_slice().sort_unstable_by_key(|p| p.0);
        index.edges.as_mut_slice().sort_unstable_by_key(|e| e.0);
        for (a, b) in index.panels.as_slice().iter().zip(index.panels.as_slice().iter().skip(1)) {
            if a.0 == b.0 {
                return Err(SeamEaseFinding::DuplicatePanel { panel: a.0 });
            }
        }
        for (a, b) in index.edges.as_slice().iter().zip(index.edges.as_slice().iter().skip(1)) {
            if a.0 == b.0 {
                let (i, edge) = a.0;
                let panel = patterns.get().panels.get(i).map_or("<invalid panel index>", |p| p.name);
                return Err(SeamEaseFinding::InvalidEdge { panel, edge });
            }
        }
        Ok(index)
    }

    pub(crate) fn panel(&self, name: &str) -> Option<usize> {
        match self.panels.as_slice().binary_search_by(|p| p.0.cmp(name)) {
            Ok(i) => self.panels.as_slice().get(i).map(|p| p.1),
            Err(_) => None,
        }
    }

    pub(crate) fn edge(&self, panel: usize, name: &str) -> Option<(Side, u32, &'a SubEdge)> {
        let Ok(i) = self.edges.as_slice().binary_search_by(|e| e.0.cmp(&(panel, name))) else { return None };
        let &(_, side, offset, edge) = self.edges.as_slice().get(i)?;
        Some((side, offset, edge))
    }
}

/// Blaze-style deterministic check verifying every seam's panel/edge existence, exact 1-to-1
/// vertex count match, and tailoring ease ratio (`|len_a - len_b| / min(len_a, len_b)`).
pub fn seam_ease_check(patterns: &PatternSet<'_>) -> Result<(), SeamEaseFinding> {
    let index = PatternIndex::new(patterns, patterns.0.1)?;
    for seam in patterns.get().seams.iter() {
        let pa = index.panel(seam.panel_a)
            .ok_or(SeamEaseFinding::MissingPanel { seam: seam.name, panel: seam.panel_a })?;
        let pb = index.panel(seam.panel_b)
            .ok_or(SeamEaseFinding::MissingPanel { seam: seam.name, panel: seam.panel_b })?;
        let (_, _, ea) = index.edge(pa, seam.edge_a)
            .ok_or(SeamEaseFinding::MissingEdge { seam: seam.name, panel: seam.panel_a, edge: seam.edge_a })?;
        let (_, _, eb) = index.edge(pb, seam.edge_b)
            .ok_or(SeamEaseFinding::MissingEdge { seam: seam.name, panel: seam.panel_b, edge: seam.edge_b })?;
        if ea.segments != eb.segments {
            return Err(SeamEaseFinding::SegmentCountMismatch {
                seam: seam.name,
                segs_a: ea.segments,
                segs_b: eb.segments,
            });
        }
        let la = ea.curve.arc_length();
        let lb = eb.curve.arc_length();
        // Length::m requires the scaled value to be strictly inside its nanometre grid.
        const GRID_END: f64 = 9.223_372_036_854_775e18;
        if !la.is_finite() || !lb.is_finite() || la <= 1e-12 || lb <= 1e-12
            || la.max(lb) * 1e9 >= GRID_END || !seam.max_ease.is_finite() || seam.max_ease < 0.0
        {
            return Err(SeamEaseFinding::InvalidGeometry { seam: seam.name });
        }
        let denom = la.min(lb);
        let ease = (la - lb).abs() / denom;
        if !ease.is_finite() {
            return Err(SeamEaseFinding::InvalidGeometry { seam: seam.name });
        }
        if ease > seam.max_ease {
            return Err(SeamEaseFinding::ExcessiveEase {
                seam: seam.name,
                len_a: Length::m(la),
                len_b: Length::m(lb),
                ease_ratio: ease,
                limit: seam.max_ease,
            });
        }
    }
    Ok(())
}

impl BytePut<'_> {
    fn push_f64(&mut self, v: f64) {
        if self.failed.is_some() {
            return;
        }
        self.float(round(v * 100.0) / 100.0);
    }
}

/// Export a deterministic 2D tailor's SVG blueprint of all flat panels (1 mm = 1 SVG unit) with
/// grainlines, outlines, and panel names so patterns can be visually audited in 2D before draping.
pub fn export_pattern_svg<'a>(
    patterns: &PatternSet<'_>,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<cap::Vec<u8>, impl FnOnce(cap::Vec<u8>) + use<'a>>, AllocFailure> {
    let mut out = BytePut::new(alloc);
    let cols = 4u32;
    let cell_w = 620.0f64; // mm
    let cell_h = 1120.0f64; // mm
    let margin = 45.0f64; // mm
    let Ok(count) = u32::try_from(patterns.get().panels.len()) else {
        return Err(AllocFailure::CapacityOverflow {
            what: "SVG panels", len: 0, additional: patterns.get().panels.len(),
        });
    };
    let rows = count / cols + u32::from(count % cols != 0);
    let width = f64::from(cols) * cell_w + 2.0 * margin;
    let height = f64::from(rows.max(1)) * cell_h + 2.0 * margin;

    out.push_str("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 ");
    out.push_f64(width);
    out.push_str(" ");
    out.push_f64(height);
    out.push_str("\" width=\"");
    out.push_f64(width);
    out.push_str("\" height=\"");
    out.push_f64(height);
    out.push_str("\">\n<rect width=\"100%\" height=\"100%\" fill=\"#faf8f4\"/>\n");

    // Panel names may share a single backing string but are escaped on every use.
    let mut name_bytes = MAX_ELEMENTS;
    let mut remaining = MAX_ELEMENTS;
    for (index, panel) in (0..count).zip(patterns.get().panels.iter()) {
        name_bytes = name_bytes.checked_sub(panel.name.len()).ok_or(AllocFailure::CapacityOverflow {
            what: "SVG panel names", len: MAX_ELEMENTS - name_bytes, additional: panel.name.len(),
        })?;
        for side in [Side::Bottom, Side::Right, Side::Top, Side::Left] {
            let count = idx(panel.side_segments(side));
            remaining = remaining.checked_sub(count).and_then(|n| n.checked_sub(1))
                .ok_or(AllocFailure::CapacityOverflow {
                    what: "SVG pattern samples", len: MAX_ELEMENTS - remaining, additional: count.saturating_add(1),
                })?;
        }
        let col = index % cols;
        let row = index / cols;
        let ox = margin + f64::from(col) * cell_w + cell_w * 0.5;
        let oy = margin + f64::from(row) * cell_h + cell_h * 0.5;

        // Compute 2D bounding box in metres.
        let mut min_u = f64::INFINITY;
        let mut max_u = f64::NEG_INFINITY;
        let mut min_v = f64::INFINITY;
        let mut max_v = f64::NEG_INFINITY;
        let bottom = panel.sample_side(Side::Bottom, alloc)?;
        let right = panel.sample_side(Side::Right, alloc)?;
        let top = panel.sample_side(Side::Top, alloc)?;
        let left = panel.sample_side(Side::Left, alloc)?;
        let scale = 1000.0; // One SVG unit per millimetre.
        // Leave room for centring, pixel scaling and rounding to hundredths.
        let limit = f64::MAX / (scale * 400.0);
        let mut valid = false;
        for p in bottom.as_slice().iter().chain(right.as_slice().iter()).chain(top.as_slice().iter()).chain(left.as_slice().iter()) {
            valid = p.x.abs() <= limit && p.y.abs() <= limit;
            if !valid {
                break;
            }
            min_u = min_u.min(p.x);
            max_u = max_u.max(p.x);
            min_v = min_v.min(p.y);
            max_v = max_v.max(p.y);
        }
        if !valid {
            out.push_str("<!-- omitted empty or unrepresentable panel -->\n");
            continue;
        }
        let cu = 0.5 * min_u + 0.5 * max_u;
        let cv = 0.5 * min_v + 0.5 * max_v;

        let colour = patterns.get().fabrics.get(panel.fabric_idx).map(|f| f.base_colour).unwrap_or([0.5, 0.5, 0.5]);
        let [r, g, b] = colour.map(|v| if v.is_finite() { crate::trunc_i64(v.clamp(0.0, 1.0) * 255.0) } else { 0 });

        out.push_str("<path d=\"");
        let mut first = true;
        let emit_pt = |p: Vec2, is_first: &mut bool, o: &mut BytePut<'a>| {
            let x = ox + (p.x - cu) * scale;
            let y = oy - (p.y - cv) * scale;
            o.push_str(if *is_first { "M " } else { "L " });
            *is_first = false;
            o.push_f64(x);
            o.push_str(" ");
            o.push_f64(y);
            o.push_str(" ");
        };
        for &p in bottom.as_slice().iter().chain(right.as_slice().iter().skip(1))
            .chain(top.as_slice().iter().rev().skip(1)).chain(left.as_slice().iter().rev().skip(1))
        {
            emit_pt(p, &mut first, &mut out);
        }
        out.push_str("Z\" fill=\"rgb(");
        out.int(r);
        out.push_str(",");
        out.int(g);
        out.push_str(",");
        out.int(b);
        out.push_str(")\" fill-opacity=\"0.22\" stroke=\"#1f242d\" stroke-width=\"1.8\"/>\n");

        // Grainline vertical arrow at panel centre.
        let grain_h = ((max_v - min_v) * 0.35 * scale).max(20.0);
        out.push_str("<line x1=\"");
        out.push_f64(ox);
        out.push_str("\" y1=\"");
        out.push_f64(oy - grain_h * 0.5);
        out.push_str("\" x2=\"");
        out.push_f64(ox);
        out.push_str("\" y2=\"");
        out.push_f64(oy + grain_h * 0.5);
        out.push_str("\" stroke=\"#9c3d28\" stroke-width=\"1.2\" stroke-dasharray=\"5,4\"/>\n");

        // Panel name label.
        out.push_str("<text x=\"");
        out.push_f64(ox);
        out.push_str("\" y=\"");
        out.push_f64(oy + 4.0);
        out.push_str("\" font-family=\"monospace\" font-size=\"15\" text-anchor=\"middle\" fill=\"#111\">");
        for ch in panel.name.chars() {
            match ch {
                '&' => out.push_str("&amp;"),
                '<' => out.push_str("&lt;"),
                '>' => out.push_str("&gt;"),
                // XML 1.0 forbids these even in numeric character references.
                '\0'..='\u{8}' | '\u{b}' | '\u{c}' | '\u{e}'..='\u{1f}' | '\u{fffe}' | '\u{ffff}' => {
                    out.push_str("\u{fffd}");
                }
                other => out.push_str(other.encode_utf8(&mut [0; 4])),
            }
        }
        out.push_str("</text>\n");
    }

    out.push_str("</svg>\n");
    if let Some(err) = out.failed {
        return Err(err);
    }
    Ok(out.buf.into_guarded())
}
