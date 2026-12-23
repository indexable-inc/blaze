//! THE GRAPH: an arena of canonical nodes in a handed allocator, hash-consed by BLAKE3 digest.
//!
//! # Digests are the incremental mechanism
//!
//! A node's digest is BLAKE3 (derived-key mode, context `blaze-cad-field 2026-11-20 node`) of
//! its kind, its integer parameters and its operands' digests. Building a node costs one hash of
//! a few dozen bytes; a node already present (same digest) is returned, not added. So changing
//! one leaf parameter makes one new leaf and one new node per ancestor: the count of new
//! digests is the path depth, never the graph size (tested in `tests.rs`).
//!
//! # Canonical form before hashing
//!
//! Every builder returns a canonical node, so one shape has one digest however it was written:
//!
//! - A rigid map is a [`Placement`] on the grid. Placing a primitive folds the placement into
//!   its frame (`Primitive { shape, frame }`: no transform node in the common case); placing a
//!   placed node composes the two; the identity placement is dropped.
//! - PLACEMENT IS HOISTED, NOT PUSHED: a boolean, offset, shell, redistance, detail or scale whose
//!   operands all share one placement is built on the unplaced operands and placed once above
//!   ([`Graph::split_placement`] reads it back). Operands with different placements keep their
//!   own; nothing is rewritten into the leaves, so moving one part re-keys the part's
//!   placement node and its ancestors only, never the part's geometry.
//! - Commutative operands are ordered by digest.
//! - Identities go: union with empty, an offset of zero, a scale of one, a repeat of one copy,
//!   `a union a`. Offsets compose (`grow(grow(a, r), s) = grow(a, r + s)`), scales multiply,
//!   placements compose.
//! - Parameters are integers before they are hashed: lengths as whole nanometres, angles as
//!   whole micro-arcseconds (blaze-units), counts as integers, ratios as millionths (or 10^-12
//!   for a scale), a placement's linear part on the 2^-40 grid. The f64 an interpreter uses is
//!   one fixed conversion of that integer.
//!
//! # Uniform scale
//!
//! A uniform scale keeps distances up to its factor, so it is not a placement and is not hoisted
//! as one: it is a node of its own, `Scale { inner, factor }`, with the factor keyed in units of
//! 10^-12. A placement under a scale is hoisted above it with its shift multiplied by the factor
//! (rounded to the nanometre: the only rounding a hoist makes); two scales multiply.
//!
//! # Bounds before intervals
//!
//! Every node carries a conservative box in its own frame, built from its operands' (exact for
//! primitives, union for a union, grown for offsets and blends, the image box for a map). A
//! deformation's field is guarded by its box (`BoxBound`, see `lower.rs`: outside the grown
//! box the box's own distance stands), and the inspections start from the root's box. A
//! union operand is NOT guarded by its box: for a field at least a bound, `max(f, box bound)`
//! is `f` wherever `f` is exact and no tighter elsewhere, so the guard would add instructions
//! and no pruning; a far part leaves a cell's tape by its own interval (tested in `tests.rs`).
//!
//! Names are kept in a side table, never hashed: a node rebuilt with the same shape is the same
//! node, and keeps its first name.

use core::marker::PhantomData;

use blaze_blake3::Hasher;
use blaze_hash::cap::Map;
use blaze_math::{Aabb3, Affine3, Mat3, Vec3};
use blaze_own::planted::{NoPlant, Planted};
use blaze_own::{Alloc, DropWith, cap::Vec};
use blaze_units::{Angle, Length, Plain};

use crate::Limits;
use crate::error::{CadError, Name, NodeKind, Value, positive};
use crate::level::{AtLeastInside, AtLeastOutside, Bound, Ex, Exact, Inside, Join, Level, Lipschitz, Outside};
use crate::node::{Boolean, Detail, Digest, Edge, LoftContinuity, Node, NodeId, ProfileId, Shape};
use crate::placement::{Axis, Placement, sin_cos_angle, snap_nm};
use crate::{i64_f64, trunc_i64, wide};
use crate::plant::CadPlant;
use crate::profile::{self, Closed, Point2, Profile, SEG_WIDTH};

/// A solid whose field is at level `K` (see `level.rs`): a node id with its exactness in its
/// type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Solid<K: Ex> {
    id: NodeId,
    level: PhantomData<K>,
}

impl<K: Ex> Solid<K> {
    fn new(id: NodeId) -> Solid<K> {
        Solid { id, level: PhantomData }
    }

    /// The node.
    pub const fn id(self) -> NodeId {
        self.id
    }

    /// The same solid at a weaker level.
    pub fn weaken<J: Ex>(self) -> Solid<J>
    where
        K: crate::level::Weakens<J>,
    {
        Solid::new(self.id)
    }
}

/// A profile whose field is at level `K`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Prof<K: Ex> {
    id: ProfileId,
    level: PhantomData<K>,
}

impl<K: Ex> Prof<K> {
    /// The profile.
    pub const fn id(self) -> ProfileId {
        self.id
    }
}

/// What the graph keeps per node.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Rec {
    pub node: Node,
    pub full: Digest,
    pub coarse: Digest,
    pub level: Level,
    pub aabb: Aabb3,
}

/// What the graph keeps per profile.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ProfileRec {
    /// `[lo_x, lo_y, hi_x, hi_y]`, metres.
    pub bounds: [f64; 4],
    pub closed: Closed,
    pub digest: Digest,
    pub level: Level,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<ProfileRec>() == 104);

/// A solved distance grid for a redistance node (the mesher makes it): values at the points
/// `origin + step * (i, j, k)`, `i` fastest, in metres.
#[derive(Clone, Copy, Debug)]
pub(crate) struct GridRec {
    pub origin: [f64; 3],
    pub step: f64,
    pub dims: [u32; 3],
    /// The band the grid covers beyond the solid: outside the grid's box the field is the box's
    /// bound plus this.
    pub band: f64,
    pub start: u32,
}

/// One quantized cubic spline span on `[z0_nm, z1_nm]` (coefficients in units of 10^-12).
/// Evaluated for `u = (z - z0) / (z1 - z0) in [0, 1]` as `c0 + u * (c1 + u * (c2 + u * c3))`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct SplineSpan {
    pub z0_nm: i64,
    pub z1_nm: i64,
    pub c_pp12: [i64; 4],
}

/// What the graph keeps per [`Node::GuidedLoft`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct GuidedLoftRec {
    pub stations_start: u32,
    pub stations_len: u32,
    /// `(start, len)` in `Graph::spline_spans` for `[sx, sy, cx, cy, twist]`.
    /// `len == 0` denotes the constant identity (`1.0` for `sx`/`sy`, `0.0` for `cx`/`cy`/`twist`).
    pub splines: [(u32, u32); 5],
    /// Minimum of `sx(z)` and `sy(z)` over the loft z-range in units of `10^-12` (strictly > 0).
    pub s_min_pp12: [i64; 2],
    pub continuity: LoftContinuity,
    pub cap_round: i64,
    pub lipschitz_ppm: i64,
    /// Whether any spline varies with `z` (requiring the grown-AABB box guard).
    pub guarded: bool,
}

/// Canonical quantized [`RadiusProfile`] stored in `Graph::var_fields`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum CanonProfile {
    Constant { r_nm: i64 },
    Linear { from_nm: [i64; 3], to_nm: [i64; 3], r0_nm: i64, r1_nm: i64 },
    Curve { origin_nm: [i64; 3], axis_pp12: [i64; 3], start: u32, len: u32 },
}

/// Canonical quantized [`EdgeSelect`] stored in `Graph::var_fields`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum CanonSelect {
    All,
    Box { lo_nm: [i64; 3], hi_nm: [i64; 3], fade_nm: i64 },
    Ball { center_nm: [i64; 3], radius_nm: i64, fade_nm: i64 },
    Capsule { a_nm: [i64; 3], b_nm: [i64; 3], radius_nm: i64, fade_nm: i64 },
}

/// What the graph keeps per variable-radius field (`Node::VariableBoolean`, `Node::VariableOffset`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct VarFieldRec {
    pub profile: CanonProfile,
    pub select: CanonSelect,
    pub r_max_nm: i64,
    pub l_r_ppm: i64,
}

/// The graph's construction arguments (rule 83).
#[blaze::args]
#[derive(Clone, Copy)]
pub struct GraphOpts<'a> {
    /// Where the graph's tables live.
    pub alloc: Alloc<'a>,
    /// Its bounds.
    pub limits: Limits = Limits::SHIPPED,
}

/// A half-space `z <= 0` in its frame.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct HalfSpaceOpts<'n> {
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// A sphere about the origin.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct SphereOpts<'n> {
    pub radius: Length,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// A box about the origin with optionally rounded edges.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct BoxOpts<'n> {
    pub size: [Length; 3],
    pub round: Length = Length::ZERO,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// A cylinder along `z`, centred.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct CylinderOpts<'n> {
    pub radius: Length,
    pub height: Length,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// A capsule along `z`: `length` between the centres of its end caps.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct CapsuleOpts<'n> {
    pub radius: Length,
    pub length: Length,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// A cone or frustum along `z`: `bottom` radius at `-height/2`, `top` at `+height/2`.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct ConeOpts<'n> {
    pub bottom: Length,
    pub top: Length,
    pub height: Length,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// A torus in the `xy` plane.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct TorusOpts<'n> {
    pub major: Length,
    pub minor: Length,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// An ellipsoid with these semi-axes.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct EllipsoidOpts<'n> {
    pub radii: [Length; 3],
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// `sum |x_i / r_i|^e = 1` (`exponent >= 1`).
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct SuperellipsoidOpts<'n> {
    pub radii: [Length; 3],
    pub exponent: f64,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// A triply periodic minimal surface (TPMS) gyroid sheet of spatial `period` and nominal wall `thickness`.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct GyroidOpts<'n> {
    pub period: Length,
    pub thickness: Length,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// A profile: every form but the superellipse (which is a bound).
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct ProfileOpts<'n> {
    pub profile: Profile<'n>,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// Extrude along `z`, centred.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct ExtrudeOpts<'n> {
    pub height: Length,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// Revolve about `z` a whole turn; the profile's `x` is the distance from the axis.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct RevolveOpts<'n> {
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// Revolve about `z` through `angle` from the `+x` axis counterclockwise.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct RevolvePartOpts<'n> {
    pub angle: Angle,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// Sweep along an arc of radius `radius` about `z`, from `+x` through `angle`.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct SweepArcOpts<'n> {
    pub radius: Length,
    pub angle: Angle,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// Sweep along the polyline through `points` (mitred joints of at most a quarter turn).
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct SweepPolylineOpts<'n> {
    pub points: &'n [[Length; 3]],
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// Uniform scale about the origin.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct ScaleOpts<'n> {
    pub factor: f64,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// A general affine map `p -> linear p + shift` (a bound).
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct AffineOpts<'n> {
    pub linear: Mat3,
    pub shift: [Length; 3],
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// A copy mirrored across the plane through the origin normal to `axis`.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct MirrorOpts<'n> {
    pub axis: Axis,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// `count` copies along `axis`, `step` apart, the first where the operand is.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct RepeatOpts<'n> {
    pub axis: Axis,
    pub step: Length,
    pub count: u32,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// `count` copies turned about `z`, evenly.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct CircularOpts<'n> {
    pub count: u32,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// A rounded (`round`) or chamfered (`chamfer`) boolean of size `radius`.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct BlendOpts<'n> {
    pub radius: Length,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// Grow or erode by `by`.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct OffsetOpts<'n> {
    pub by: Length,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// A wall of `thickness` inside the surface.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct ShellOpts<'n> {
    pub thickness: Length,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// Round every edge by `radius` (erode, redistance, grow).
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct RoundOpts<'n> {
    pub radius: Length,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// Turn the `xy` plane by `per_metre` for each metre of `z`.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct TwistOpts<'n> {
    pub per_metre: Angle,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// Bend about the axis parallel to `y` at height `radius`.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct BendOpts<'n> {
    pub radius: Length,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// Scale `xy` from 1 at the operand's bottom to `top_scale` at its top.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct TaperOpts<'n> {
    pub top_scale: f64,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// A relief of amplitude `amplitude` and period `period`, present only at `Detail::Full`.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct DetailOpts<'n> {
    pub amplitude: Length,
    pub period: Length,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// A loft through stations (each an exact profile at a height, heights increasing).
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct LoftOpts<'n> {
    pub stations: &'n [Station],
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// A solved grid for a redistance node: values at `origin + step (i, j, k)`, `i` fastest,
/// covering the solid grown by `band`.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct GridOpts<'n> {
    pub origin: [Length; 3],
    pub step: Length,
    pub dims: [u32; 3],
    pub values: &'n [f64],
    pub band: Length,
    /// The author's name for diagnostics, excluded from digests.
    pub name: Option<&'n str> = None,
}

/// One loft station.
#[derive(Clone, Copy, Debug)]
pub struct Station {
    pub z: Length,
    pub profile: Prof<Exact>,
}

/// One knot of a [`GuideRail`]: height `z`, target `value`, and optional dimensionless tangent
/// `d(value)/dz` (`None` solves the C2 natural cubic spline condition at this knot).
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct RailPoint {
    pub z: Length,
    pub value: Length,
    pub tangent: Option<f64> = None,
}

/// A smooth 1-D guide rail along `z` for [`Graph::guided_loft`]: C2 natural cubic spline where
/// tangents are `None`, clamped cubic Hermite where tangents are `Some`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct GuideRail<'s> {
    pub points: &'s [RailPoint],
}

/// One station of a [`Graph::guided_loft`]: exact 2-D profile at height `z` with optional center
/// offset, `(sx, sy)` scale, and twist angle (interpolated by C2 natural cubic spline when the
/// corresponding guide rail is omitted).
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct GuidedStation {
    pub z: Length,
    pub profile: Prof<Exact>,
    pub center: [Length; 2] = [Length::ZERO; 2],
    pub scale: [f64; 2] = [1.0, 1.0],
    pub twist: Angle = Angle::ZERO,
}

/// Options for [`Graph::guided_loft`] (rule 83).
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct GuidedLoftOpts<'s> {
    pub stations: &'s [GuidedStation],
    pub side_rail: Option<GuideRail<'s>> = None,
    pub ridge_rail: Option<GuideRail<'s>> = None,
    pub center_x_rail: Option<GuideRail<'s>> = None,
    pub center_y_rail: Option<GuideRail<'s>> = None,
    pub continuity: LoftContinuity = LoftContinuity::CurvatureC2,
    pub cap_round: Length = Length::ZERO,
    pub name: Option<&'s str> = None,
}

/// One knot of a [`RadiusProfile::Curve`]: parameter `at` along the axis and target `radius`.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct RadiusStop {
    pub at: Length,
    pub radius: Length,
}

/// Spatially varying radius profile for variable blends and variable offsets.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum RadiusProfile<'s> {
    /// Constant radius everywhere.
    Constant(Length),
    /// Linearly ramps from `r0` at `from` to `r1` at `to`, clamped outside `[0, 1]`.
    Linear { from: [Length; 3], to: [Length; 3], r0: Length, r1: Length },
    /// Smooth C1 cubic Hermite interpolation between `stops` along `(p - origin) . unit(axis)`.
    Curve { origin: [Length; 3], axis: [f64; 3], stops: &'s [RadiusStop] },
}

/// Spatial selection region for selective blends and offsets.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum EdgeSelect {
    /// Full strength everywhere (`mask = 1`).
    All,
    /// Full strength inside `[lo, hi]`, smoothstep-faded to zero across `fade` outside.
    Box { lo: [Length; 3], hi: [Length; 3], fade: Length },
    /// Full strength inside the sphere `(center, radius)`, smoothstep-faded across `fade` outside.
    Ball { center: [Length; 3], radius: Length, fade: Length },
    /// Full strength inside the capsule `(a, b, radius)`, smoothstep-faded across `fade` outside.
    Capsule { a: [Length; 3], b: [Length; 3], radius: Length, fade: Length },
}

/// Options for selective, variable-radius rounded and chamfered booleans (rule 83).
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct VariableBlendOpts<'s> {
    pub profile: RadiusProfile<'s>,
    pub select: EdgeSelect = EdgeSelect::All,
    pub name: Option<&'s str> = None,
}

/// Options for selective, variable-radius grow and erode (rule 83).
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct VariableOffsetOpts<'s> {
    pub profile: RadiusProfile<'s>,
    pub select: EdgeSelect = EdgeSelect::All,
    pub name: Option<&'s str> = None,
}

/// One oriented station along a 3-D surface curve for [`Graph::sweep_frames`].
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct SweepFrame {
    pub point: [Length; 3],
    pub tangent: [f64; 3],
    pub normal: [f64; 3],
    pub width: Length,
    pub depth: Length,
}

/// Cross-section shape for [`Graph::sweep_frames`].
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum SweepCrossSection {
    /// Circular (or stadium when `width != depth`).
    Circular,
    /// D-shaped half-round arch of `width` and `depth`.
    HalfRound,
    /// Smoothly filleted groove channel of `width` and `depth`.
    Channel,
    /// V-shaped triangular groove of `width` and `depth`.
    VGroove,
    /// Rectangular section of `width` and `depth` with corner radius `round`.
    Rectangular { round: Length },
}

/// Options for [`Graph::sweep_frames`] (rule 83).
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct SweepFramesOpts<'s> {
    pub frames: &'s [SweepFrame],
    pub section: SweepCrossSection = SweepCrossSection::Channel,
    pub closed: bool = false,
    pub smooth_join: Length = Length::ZERO,
    pub name: Option<&'s str> = None,
}

/// The fold, in nanometres, of a length to metres: the one fixed conversion.
pub(crate) fn m(nm: i64) -> f64 {
    i64_f64(nm) / 1e9
}

/// Two valid coordinates can differ by more than i64::MAX nanometres.
/// Subtract before converting to preserve small gaps far from the origin.
pub(crate) fn delta_m(end: i64, start: i64) -> f64 {
    let distance = crate::u64_f64(end.abs_diff(start)) / 1e9;
    if end < start { -distance } else { distance }
}

pub(crate) fn finite(b: &Aabb3) -> bool {
    let a = b.lo.to_array();
    let c = b.hi.to_array();
    a.iter().chain(c.iter()).all(|v| v.is_finite())
}

/// The box of a shape in its own frame.
fn shape_box(s: &Shape) -> Aabb3 {
    let cube = |x: f64, y: f64, z: f64| Aabb3::new(Vec3::new(-x, -y, -z), Vec3::new(x, y, z));
    match *s {
        Shape::HalfSpace => Aabb3::new(Vec3::splat(f64::NEG_INFINITY), Vec3::new(f64::INFINITY, f64::INFINITY, 0.0)),
        Shape::Sphere { r } => cube(m(r), m(r), m(r)),
        Shape::Box { half: [x, y, z], .. } => cube(m(x), m(y), m(z)),
        Shape::Cylinder { r, half_h } => cube(m(r), m(r), m(half_h)),
        Shape::Capsule { r, half_h } => cube(m(r), m(r), m(half_h) + m(r)),
        Shape::Cone { r0, r1, half_h } => cube(m(r0.max(r1)), m(r0.max(r1)), m(half_h)),
        Shape::Torus { big, small } => cube(m(big) + m(small), m(big) + m(small), m(small)),
        Shape::Ellipsoid { radii: [x, y, z] } | Shape::Superellipsoid { radii: [x, y, z], .. } => cube(m(x), m(y), m(z)),
        Shape::Gyroid { .. } => Aabb3::ALL,
    }
}

/// The margin a deformation's container is grown by: a point on the grown container's face
/// is at least this far from the solid.
pub(crate) fn margin_of(b: &Aabb3) -> f64 {
    (b.longest_side() / 64.0).max(1e-6)
}

/// For a twist, bend or taper of an operand with box `inner`: the container `C` of the result
/// (a box in the node's frame the solid lies in) and the stated Lipschitz factor of the map on
/// `C` grown by its margin. `None` when the map is not defined on that box.
pub(crate) fn deform(node: &Node, inner: &Aabb3) -> Option<(Aabb3, f64)> {
    if !finite(inner) || inner.is_empty() {
        return None;
    }
    let (lo, hi) = (inner.lo, inner.hi);
    match *node {
        Node::Twist { rate, .. } => {
            let rho = [lo.x.abs(), hi.x.abs()].iter().fold(0.0f64, |a, x| a.max(*x)).hypot_core([lo.y.abs(), hi.y.abs()].iter().fold(0.0f64, |a, y| a.max(*y)));
            let c = Aabb3::new(Vec3::new(-rho, -rho, lo.z), Vec3::new(rho, rho, hi.z));
            let cg = c.grow(margin_of(&c));
            let omega = Angle::<Plain>::microarcsec(rate).as_radians().abs();
            let a = omega * (cg.hi.x * cg.hi.x + cg.hi.y * cg.hi.y).sqrt_core();
            Some((c, a * 0.5 + (1.0 + a * a * 0.25).sqrt_core()))
        }
        Node::Bend { radius, .. } => {
            if radius <= 0 {
                return None;
            }
            let r = m(radius);
            let (rmin, rmax) = (r - hi.z, r - lo.z);
            let (tlo, thi) = (lo.x / r, hi.x / r);
            let quarter = core::f64::consts::FRAC_PI_2;
            if rmin <= 0.0 || tlo <= -quarter || thi >= quarter {
                return None;
            }
            let (s0, c0) = blaze_math::sin_cos(tlo);
            let (s1, c1) = blaze_math::sin_cos(thi);
            let xs = [rmin * s0, rmin * s1, rmax * s0, rmax * s1];
            let xlo = xs.iter().fold(f64::INFINITY, |a, x| a.min(*x));
            let xhi = xs.iter().fold(f64::NEG_INFINITY, |a, x| a.max(*x));
            let cmax = if tlo <= 0.0 && thi >= 0.0 { 1.0 } else { c0.max(c1) };
            let cmin = c0.min(c1);
            let c = Aabb3::new(Vec3::new(xlo, lo.y, r - rmax * cmax), Vec3::new(xhi, hi.y, r - rmin * cmin));
            let cg = c.grow(margin_of(&c));
            // The distance from the bend axis (x = 0, z = r) to the grown container.
            let dx = if cg.lo.x > 0.0 { cg.lo.x } else if cg.hi.x < 0.0 { -cg.hi.x } else { 0.0 };
            let dz = if cg.hi.z < r { r - cg.hi.z } else { 0.0 };
            let near = (dx * dx + dz * dz).sqrt_core();
            if !near.is_finite() || near < f64::MIN_POSITIVE {
                return None;
            }
            Some((c, (r / near).max(1.0)))
        }
        Node::Taper { top_ppm, .. } => {
            let top = i64_f64(top_ppm) / 1e6;
            let smin = top.min(1.0);
            if smin <= 0.0 {
                return None;
            }
            let xs = [lo.x, lo.x * top, hi.x, hi.x * top];
            let ys = [lo.y, lo.y * top, hi.y, hi.y * top];
            let mn = |v: &[f64; 4]| v.iter().fold(f64::INFINITY, |a, x| a.min(*x));
            let mx = |v: &[f64; 4]| v.iter().fold(f64::NEG_INFINITY, |a, x| a.max(*x));
            let c = Aabb3::new(Vec3::new(mn(&xs), mn(&ys), lo.z), Vec3::new(mx(&xs), mx(&ys), hi.z));
            let cg = c.grow(margin_of(&c));
            let span = hi.z - lo.z;
            if !span.is_finite() || span < f64::MIN_POSITIVE {
                return None;
            }
            let k = (top - 1.0) / span;
            let xx = cg.lo.x.abs().max(cg.hi.x.abs());
            let yy = cg.lo.y.abs().max(cg.hi.y.abs());
            let l = (1.0 + 2.0 / (smin * smin) + (xx * xx + yy * yy) * k * k / (smin * smin * smin * smin)).sqrt_core();
            Some((c, l))
        }
        Node::Empty
        | Node::Primitive { .. }
        | Node::Extrude { .. }
        | Node::Revolve { .. }
        | Node::Loft { .. }
        | Node::GuidedLoft { .. }
        | Node::Placed { .. }
        | Node::Scale { .. }
        | Node::Affine { .. }
        | Node::MirrorFold { .. }
        | Node::Repeat { .. }
        | Node::Boolean { .. }
        | Node::VariableBoolean { .. }
        | Node::Grow { .. }
        | Node::Erode { .. }
        | Node::VariableOffset { .. }
        | Node::Shell { .. }
        | Node::Detail { .. }
        | Node::Redistance { .. } => None,
    }
}

/// `sqrt` and `hypot` by blaze-math (deterministic), as methods for the box arithmetic above.
trait CoreSqrt {
    fn sqrt_core(self) -> f64;
    fn hypot_core(self, o: f64) -> f64;
}

impl CoreSqrt for f64 {
    fn sqrt_core(self) -> f64 {
        blaze_math::sqrt(self)
    }
    fn hypot_core(self, o: f64) -> f64 {
        blaze_math::hypot(self, o)
    }
}

/// Both multiplication and addition round each sample coordinate. Require
/// spacing greater than their combined worst-case adjacent rounding error.
pub(crate) fn grid_axis_valid(origin: f64, step: f64, count: f64) -> bool {
    let extent = (count - 1.0) * step;
    let end = origin + extent;
    let scale = origin.abs().max(end.abs()).max(extent.abs());
    origin.is_finite() && end.is_finite() && end > origin && (1.0 / step).is_finite()
        && step > 2.0 * f64::EPSILON * scale
}

/// Every stored range uses u32 for both the start and the exclusive end.
fn table_start(start: usize, len: usize, what: &'static str) -> Result<u32, CadError> {
    let full = || CadError::Full { what, most: u64::from(u32::MAX) };
    let end = start.checked_add(len).ok_or_else(full)?;
    let (Ok(start), Ok(_)) = (u32::try_from(start), u32::try_from(end)) else {
        return Err(full());
    };
    Ok(start)
}

fn boolean_tag(op: Boolean) -> u8 {
    match op {
        Boolean::Union => 0,
        Boolean::Intersect => 1,
        Boolean::Difference => 2,
    }
}

/// A Lipschitz factor in millionths, rounded up (what a node keys and the compiler divides by).
fn ppm_up(l: f64) -> i64 {
    trunc_i64(core::f64::math::ceil(l * 1e6))
}

/// A digest writer: little-endian integers and operand digests.
struct H(Hasher);

impl H {
    fn new(context: &str) -> H {
        H(Hasher::new_derive_key(context))
    }
    fn u8(&mut self, v: u8) {
        self.0.update(&[v]);
    }
    fn i64(&mut self, v: i64) {
        self.0.update(&v.to_le_bytes());
    }
    fn d(&mut self, d: &Digest) {
        self.0.update(d);
    }
    fn done(&self) -> Digest {
        self.0.finalize()
    }
}

/// Common node data contributes the same bytes to both detail levels.
struct NodeHashes {
    full: H,
    coarse: H,
}

impl NodeHashes {
    fn u8(&mut self, v: u8) {
        self.full.u8(v);
        self.coarse.u8(v);
    }
    fn i64(&mut self, v: i64) {
        self.full.i64(v);
        self.coarse.i64(v);
    }
    fn d(&mut self, digest: &Digest) {
        self.full.d(digest);
        self.coarse.d(digest);
    }
    fn place(&mut self, placement: &Placement) {
        for v in placement.key() {
            self.i64(v);
        }
    }
}

/// The context of every node digest. A change to what a digest covers changes the date.
const NODE_CONTEXT: &str = "blaze-cad-field 2026-11-20 node";
const PROFILE_CONTEXT: &str = "blaze-cad-field 2026-11-20 profile";

/// The canonical field graph (see the module).
pub struct Graph<'a, P: Planted<CadPlant> = NoPlant> {
    limits: Limits,
    plant: P,
    buffers: crate::Buffers<GraphBuffers<'a>>,
}

struct GraphBuffers<'a> {
    alloc: Alloc<'a>,
    by_digest: Map<Digest, NodeId>,
    profile_by_digest: Map<Digest, ProfileId>,
    names: Map<NodeId, Name>,
    grids: Map<NodeId, GridRec>,
    nodes: Vec<Rec>,
    profiles: Vec<ProfileRec>,
    /// Path rows, `SEG_WIDTH` values each.
    segs: Vec<f64>,
    /// Loft stations: height in nanometres and profile.
    stations: Vec<(i64, ProfileId)>,
    /// Quantized piecewise-cubic spline spans for [`Node::GuidedLoft`].
    spline_spans: Vec<SplineSpan>,
    /// Metadata records for [`Node::GuidedLoft`].
    guided_lofts: Vec<GuidedLoftRec>,
    /// Quantized variable-radius fields for [`Node::VariableBoolean`] and [`Node::VariableOffset`].
    var_fields: Vec<VarFieldRec>,
    /// Quantized `(at_nm, radius_nm)` stops for [`CanonProfile::Curve`].
    radius_stops: Vec<(i64, i64)>,
    grid_values: Vec<f64>,
}

impl<'a> DropWith<Alloc<'a>> for GraphBuffers<'a> {
    fn drop_with(self, alloc: Alloc<'a>) {
        self.by_digest.drop_with(alloc);
        self.profile_by_digest.drop_with(alloc);
        self.names.drop_with(alloc);
        self.grids.drop_with(alloc);
        self.nodes.drop_with(alloc);
        self.profiles.drop_with(alloc);
        self.segs.drop_with(alloc);
        self.stations.drop_with(alloc);
        self.spline_spans.drop_with(alloc);
        self.guided_lofts.drop_with(alloc);
        self.var_fields.drop_with(alloc);
        self.radius_stops.drop_with(alloc);
        self.grid_values.drop_with(alloc);
    }
}

impl<'a> Graph<'a, NoPlant> {
    /// An empty graph.
    pub fn new(opts: GraphOpts<'a>) -> Graph<'a, NoPlant> {
        Graph::planted(opts, NoPlant)
    }
}

impl<'a, P: Planted<CadPlant>> Graph<'a, P> {
    /// An empty graph whose builders consult `plant` (the controls' seam; shipped code passes
    /// [`NoPlant`] through [`Graph::new`]).
    pub fn planted(opts: GraphOpts<'a>, plant: P) -> Graph<'a, P> {
        let alloc = opts.alloc;
        let buffers = GraphBuffers {
            alloc,
            by_digest: Map::new(),
            profile_by_digest: Map::new(),
            names: Map::new(),
            grids: Map::new(),
            nodes: Vec::new(),
            profiles: Vec::new(),
            segs: Vec::new(),
            stations: Vec::new(),
            spline_spans: Vec::new(),
            guided_lofts: Vec::new(),
            var_fields: Vec::new(),
            radius_stops: Vec::new(),
            grid_values: Vec::new(),
        };
        Graph {
            limits: opts.limits,
            plant,
            buffers: blaze_own::LinearGuard::new(buffers, |buffers| {
                let alloc = buffers.alloc;
                buffers.drop_with(alloc);
            }),
        }
    }

    // ---- reading --------------------------------------------------------------------------

    /// How many nodes.
    pub fn len(&self) -> usize {
        self.buffers.nodes.len()
    }

    /// Whether there are none.
    pub fn is_empty(&self) -> bool {
        self.buffers.nodes.is_empty()
    }

    /// The limits it was made with.
    pub fn limits(&self) -> &Limits {
        &self.limits
    }

    /// The plant the graph was made with: the compiler consults the same one.
    pub(crate) fn plant(&self) -> P {
        self.plant
    }

    pub(crate) fn alloc(&self) -> Alloc<'a> {
        self.buffers.alloc
    }

    pub(crate) fn rec(&self, id: NodeId) -> &Rec {
        self.buffers.nodes.get(crate::idx(id.0)).unwrap_or(&Rec {
            node: Node::Empty, full: [0; 32], coarse: [0; 32], level: Level::Bound, aabb: Aabb3::EMPTY,
        })
    }

    pub(crate) fn has(&self, id: NodeId) -> bool {
        crate::idx(id.0) < self.buffers.nodes.len()
    }

    /// Checked lookup for indices that may be outside this graph.
    pub fn get_node(&self, id: NodeId) -> Option<&Node> {
        self.buffers.nodes.get(crate::idx(id.0)).map(|r| &r.node)
    }

    /// The node, or [`Node::Empty`] for an out-of-range index. Use [`Graph::get_node`]
    /// to distinguish an unknown index from a stored empty solid.
    pub fn node(&self, id: NodeId) -> &Node {
        &self.rec(id).node
    }

    /// The digest of the node with every detail.
    ///
    /// Returns an all-zero digest for an out-of-range index.
    pub fn digest(&self, id: NodeId) -> Digest {
        self.rec(id).full
    }

    /// The digest at `detail`: at [`Detail::Shape`] detail nodes are skipped.
    ///
    /// Returns an all-zero digest for an out-of-range index.
    pub fn digest_at(&self, id: NodeId, detail: Detail) -> Digest {
        match detail {
            Detail::Full => self.rec(id).full,
            Detail::Shape => self.rec(id).coarse,
        }
    }

    /// The level the node's field is at.
    ///
    /// Returns [`Level::Bound`] for an out-of-range index.
    pub fn level(&self, id: NodeId) -> Level {
        self.rec(id).level
    }

    /// The node's conservative box, in its own frame.
    ///
    /// Returns the empty box for an out-of-range index.
    pub fn aabb(&self, id: NodeId) -> Aabb3 {
        self.rec(id).aabb
    }

    /// The author's name, if one was given.
    pub fn name(&self, id: NodeId) -> Option<&Name> {
        self.buffers.names.get(&id)
    }

    fn checked_profile(&self, id: ProfileId) -> Result<&ProfileRec, CadError> {
        self.buffers.profiles.get(crate::idx(id.0)).ok_or(CadError::Foreign { id: id.0 })
    }

    pub(crate) fn profile_rec(&self, id: ProfileId) -> &ProfileRec {
        self.buffers.profiles.get(crate::idx(id.0)).unwrap_or(&ProfileRec {
            digest: [0; 32], level: Level::Bound, bounds: [0.0; 4], closed: Closed::Path { start: 0, len: 0 },
        })
    }

    pub(crate) fn seg_rows(&self, start: u32, len: u32) -> &[f64] {
        let start = crate::idx(start).saturating_mul(SEG_WIDTH);
        let len = crate::idx(len).saturating_mul(SEG_WIDTH);
        self.buffers.segs.get(start..start.saturating_add(len)).unwrap_or_default()
    }

    pub(crate) fn station(&self, i: u32) -> (i64, ProfileId) {
        self.buffers.stations.get(crate::idx(i)).copied().unwrap_or((0, ProfileId(u32::MAX)))
    }

    pub(crate) fn guided_loft_rec(&self, idx: u32) -> &GuidedLoftRec {
        self.buffers.guided_lofts.get(crate::idx(idx)).unwrap_or(&GuidedLoftRec {
            stations_start: 0, stations_len: 2, splines: [(0, 0); 5],
            s_min_pp12: [1_000_000_000_000; 2], continuity: LoftContinuity::Linear,
            cap_round: 0, lipschitz_ppm: 1_000_000, guarded: false,
        })
    }

    pub(crate) fn spline_slice(&self, slice: (u32, u32)) -> &[SplineSpan] {
        let (start, len) = (crate::idx(slice.0), crate::idx(slice.1));
        self.buffers.spline_spans.get(start..start.saturating_add(len)).unwrap_or_default()
    }

    pub(crate) fn var_field_rec(&self, idx: u32) -> &VarFieldRec {
        self.buffers.var_fields.get(crate::idx(idx)).unwrap_or(&VarFieldRec {
            profile: CanonProfile::Constant { r_nm: 0 }, select: CanonSelect::All, r_max_nm: 0, l_r_ppm: 0,
        })
    }

    pub(crate) fn radius_stops_slice(&self, start: u32, len: u32) -> &[(i64, i64)] {
        let (s, l) = (crate::idx(start), crate::idx(len));
        self.buffers.radius_stops.get(s..s.saturating_add(l)).unwrap_or_default()
    }

    pub(crate) fn grid(&self, id: NodeId) -> Option<(&GridRec, &[f64])> {
        let g = self.buffers.grids.get(&id)?;
        // attach_grid checked the product and cumulative end against u32::MAX.
        let n = g.dims.iter().try_fold(1usize, |n, &d| n.checked_mul(crate::idx(d)))?;
        let start = crate::idx(g.start);
        Some((g, self.buffers.grid_values.get(start..start.checked_add(n)?)?))
    }

    /// The node's placement and its unplaced geometry (PLACEMENT IS NOT GEOMETRY): a placed
    /// node gives its placement and operand, a primitive its frame and the same shape at the
    /// origin, any other node the identity and itself. `rotate(part)` changes only the first.
    pub fn split_placement<K: Ex>(&mut self, s: Solid<K>) -> Result<(Placement, Solid<K>), CadError> {
        let (p, id) = self.split(s.id)?;
        Ok((p, Solid::new(id)))
    }

    /// The placement [`Graph::split`] would take off, without interning anything.
    fn placement_of(&self, id: NodeId) -> Placement {
        match self.rec(id).node {
            Node::Placed { placement, .. } => placement,
            Node::Primitive { frame, .. } if !self.plant.has(CadPlant::FrameKeptInGeometry) => frame,
            Node::Empty
            | Node::Primitive { .. }
            | Node::Extrude { .. }
            | Node::Revolve { .. }
            | Node::Loft { .. }
            | Node::GuidedLoft { .. }
            | Node::Scale { .. }
            | Node::Affine { .. }
            | Node::MirrorFold { .. }
            | Node::Repeat { .. }
            | Node::Boolean { .. }
            | Node::VariableBoolean { .. }
            | Node::Grow { .. }
            | Node::Erode { .. }
            | Node::VariableOffset { .. }
            | Node::Shell { .. }
            | Node::Twist { .. }
            | Node::Bend { .. }
            | Node::Taper { .. }
            | Node::Detail { .. }
            | Node::Redistance { .. } => Placement::IDENTITY,
        }
    }

    fn split(&mut self, id: NodeId) -> Result<(Placement, NodeId), CadError> {
        self.check(id)?;
        match self.rec(id).node {
            Node::Placed { inner, placement } => Ok((placement, inner)),
            Node::Primitive { shape, frame } if !frame.is_identity() && !self.plant.has(CadPlant::FrameKeptInGeometry) => {
                let r = self.rec(id);
                let (level, aabb) = (r.level, shape_box(&shape));
                let inner = self.intern(Node::Primitive { shape, frame: Placement::IDENTITY }, level, aabb, None)?;
                Ok((frame, inner))
            }
            Node::Empty
            | Node::Primitive { .. }
            | Node::Extrude { .. }
            | Node::Revolve { .. }
            | Node::Loft { .. }
            | Node::GuidedLoft { .. }
            | Node::Scale { .. }
            | Node::Affine { .. }
            | Node::MirrorFold { .. }
            | Node::Repeat { .. }
            | Node::Boolean { .. }
            | Node::VariableBoolean { .. }
            | Node::Grow { .. }
            | Node::Erode { .. }
            | Node::VariableOffset { .. }
            | Node::Shell { .. }
            | Node::Twist { .. }
            | Node::Bend { .. }
            | Node::Taper { .. }
            | Node::Detail { .. }
            | Node::Redistance { .. } => Ok((Placement::IDENTITY, id)),
        }
    }

    fn check(&self, id: NodeId) -> Result<(), CadError> {
        if self.has(id) { Ok(()) } else { Err(CadError::Foreign { id: id.0 }) }
    }

    // ---- interning ------------------------------------------------------------------------

    fn digests(&self, node: &Node) -> (Digest, Digest) {
        let mut h = NodeHashes { full: H::new(NODE_CONTEXT), coarse: H::new(NODE_CONTEXT) };
        let kid = |h: &mut NodeHashes, id: NodeId| {
            let r = self.rec(id);
            h.full.d(&r.full);
            h.coarse.d(&r.coarse);
        };
        match *node {
            Node::Empty => h.u8(0),
            Node::Primitive { shape, frame } => {
                let (tag, key) = shape.key();
                h.u8(1);
                h.u8(tag);
                let mut n = shape.arity();
                if self.plant.has(CadPlant::DigestDropsParameter) && n > 0 {
                    n -= 1;
                }
                for v in key.iter().take(n) {
                    h.i64(*v);
                }
                h.place(&frame);
            }
            Node::Extrude { profile, half_h } => {
                h.u8(2);
                h.d(&self.profile_rec(profile).digest);
                h.i64(half_h);
            }
            Node::Revolve { profile, offset } => {
                h.u8(3);
                h.d(&self.profile_rec(profile).digest);
                h.i64(offset);
            }
            Node::Loft { start, len, lipschitz_ppm } => {
                h.u8(4);
                h.i64(i64::from(len));
                for i in start..start + len {
                    let (z, p) = self.station(i);
                    h.i64(z);
                    h.d(&self.profile_rec(p).digest);
                }
                h.i64(lipschitz_ppm);
            }
            Node::Placed { inner, placement } => {
                h.u8(5);
                h.place(&placement);
                kid(&mut h, inner);
            }
            Node::Scale { inner, factor_pp12 } => {
                h.u8(6);
                h.i64(factor_pp12);
                kid(&mut h, inner);
            }
            Node::Affine { inner, key, lipschitz_ppm } => {
                h.u8(7);
                for v in key {
                    h.i64(v);
                }
                h.i64(lipschitz_ppm);
                kid(&mut h, inner);
            }
            Node::MirrorFold { inner, axis } => {
                h.u8(8);
                h.u8(u8::try_from(axis.index()).unwrap_or_default());
                kid(&mut h, inner);
            }
            Node::Repeat { inner, axis, step, count, extent } => {
                h.u8(9);
                h.u8(u8::try_from(axis.index()).unwrap_or_default());
                h.i64(step);
                h.i64(i64::from(count));
                h.i64(extent);
                kid(&mut h, inner);
            }
            Node::Boolean { op, edge, a, b } => {
                h.u8(10);
                h.u8(boolean_tag(op));
                match edge {
                    Edge::Sharp => h.u8(0),
                    Edge::Round { r } => {
                        h.u8(1);
                        h.i64(r);
                    }
                    Edge::Chamfer { r } => {
                        h.u8(2);
                        h.i64(r);
                    }
                }
                kid(&mut h, a);
                kid(&mut h, b);
            }
            Node::Grow { inner, r } | Node::Erode { inner, r } | Node::Shell { inner, t: r } => {
                let tag = if matches!(node, Node::Grow { .. }) {
                    11
                } else if matches!(node, Node::Erode { .. }) {
                    12
                } else {
                    13
                };
                h.u8(tag);
                h.i64(r);
                kid(&mut h, inner);
            }
            Node::Twist { inner, rate, lipschitz_ppm } => {
                h.u8(14);
                h.i64(rate);
                h.i64(lipschitz_ppm);
                kid(&mut h, inner);
            }
            Node::Bend { inner, radius, lipschitz_ppm } => {
                h.u8(15);
                h.i64(radius);
                h.i64(lipschitz_ppm);
                kid(&mut h, inner);
            }
            Node::Taper { inner, top_ppm, z0, z1, lipschitz_ppm } => {
                h.u8(16);
                h.i64(top_ppm);
                h.i64(z0);
                h.i64(z1);
                h.i64(lipschitz_ppm);
                kid(&mut h, inner);
            }
            Node::Detail { inner, amp, period } => {
                // The coarse digest is the operand's: at `Detail::Shape` the relief is absent.
                h.full.u8(17);
                h.full.i64(amp);
                h.full.i64(period);
                let r = self.rec(inner);
                h.full.d(&r.full);
                return (h.full.done(), r.coarse);
            }
            Node::Redistance { inner } => {
                h.u8(18);
                kid(&mut h, inner);
            }
            Node::GuidedLoft { idx } => {
                let gl = self.guided_loft_rec(idx);
                h.u8(19);
                h.i64(i64::from(gl.stations_len));
                for i in gl.stations_start..gl.stations_start + gl.stations_len {
                    let (z, p) = self.station(i);
                    h.i64(z);
                    h.d(&self.profile_rec(p).digest);
                }
                for (start, len) in gl.splines {
                    h.i64(i64::from(len));
                    for sp in self.spline_slice((start, len)) {
                        h.i64(sp.z0_nm);
                        h.i64(sp.z1_nm);
                        for coeff in sp.c_pp12 {
                            h.i64(coeff);
                        }
                    }
                }
                for v in gl.s_min_pp12 {
                    h.i64(v);
                }
                h.u8(gl.continuity.tag());
                h.i64(gl.cap_round);
                h.i64(gl.lipschitz_ppm);
                h.u8(u8::from(gl.guarded));
            }
            Node::VariableBoolean { op, chamfer, a, b, field } => {
                let vf = *self.var_field_rec(field);
                h.u8(20);
                h.u8(boolean_tag(op));
                h.u8(u8::from(chamfer));
                self.hash_var_field(&mut h, &vf);
                kid(&mut h, a);
                kid(&mut h, b);
            }
            Node::VariableOffset { inner, erode, field } => {
                let vf = *self.var_field_rec(field);
                h.u8(21);
                h.u8(u8::from(erode));
                self.hash_var_field(&mut h, &vf);
                kid(&mut h, inner);
            }
        }
        (h.full.done(), h.coarse.done())
    }

    fn hash_var_field(&self, h: &mut NodeHashes, vf: &VarFieldRec) {
        match vf.profile {
            CanonProfile::Constant { r_nm } => {
                h.u8(0);
                h.i64(r_nm);
            }
            CanonProfile::Linear { from_nm, to_nm, r0_nm, r1_nm } => {
                h.u8(1);
                for v in from_nm {
                    h.i64(v);
                }
                for v in to_nm {
                    h.i64(v);
                }
                h.i64(r0_nm);
                h.i64(r1_nm);
            }
            CanonProfile::Curve { origin_nm, axis_pp12, start, len } => {
                h.u8(2);
                for v in origin_nm {
                    h.i64(v);
                }
                for v in axis_pp12 {
                    h.i64(v);
                }
                h.i64(i64::from(len));
                for &(at_nm, r_nm) in self.radius_stops_slice(start, len) {
                    h.i64(at_nm);
                    h.i64(r_nm);
                }
            }
        }
        match vf.select {
            CanonSelect::All => h.u8(0),
            CanonSelect::Box { lo_nm, hi_nm, fade_nm } => {
                h.u8(1);
                for v in lo_nm {
                    h.i64(v);
                }
                for v in hi_nm {
                    h.i64(v);
                }
                h.i64(fade_nm);
            }
            CanonSelect::Ball { center_nm, radius_nm, fade_nm } => {
                h.u8(2);
                for v in center_nm {
                    h.i64(v);
                }
                h.i64(radius_nm);
                h.i64(fade_nm);
            }
            CanonSelect::Capsule { a_nm, b_nm, radius_nm, fade_nm } => {
                h.u8(3);
                for v in a_nm {
                    h.i64(v);
                }
                for v in b_nm {
                    h.i64(v);
                }
                h.i64(radius_nm);
                h.i64(fade_nm);
            }
        }
        h.i64(vf.r_max_nm);
        h.i64(vf.l_r_ppm);
    }

    fn intern(&mut self, node: Node, level: Level, aabb: Aabb3, name: Option<&str>) -> Result<NodeId, CadError> {
        let (full, coarse) = self.digests(&node);
        let found = if self.plant.has(CadPlant::NoHashConsing) { None } else { self.buffers.by_digest.get(&full) };
        if let Some(id) = found {
            let id = *id;
            if let Some(n) = name {
                if self.buffers.names.get(&id).is_none() {
                    let _previous = with alloc = self.buffers.alloc { self.buffers.names.try_insert(id, Name::new(n)).map_err(|err| err.why)? };
                }
            }
            return Ok(id);
        }
        if wide(self.buffers.nodes.len()) >= u64::from(self.limits.most_nodes) {
            return Err(CadError::Full { what: "node", most: u64::from(self.limits.most_nodes) });
        }
        let id = NodeId(table_start(self.buffers.nodes.len(), 1, "node")?);
        with alloc = self.buffers.alloc {
            self.buffers.by_digest.try_reserve(1)?;
            if name.is_some() {
                self.buffers.names.try_reserve(1)?;
            }
        }
        with alloc = self.buffers.alloc { self.buffers.nodes.try_push(Rec { node, full, coarse, level, aabb }).map_err(|err| err.why)? };
        let _previous = with alloc = self.buffers.alloc { self.buffers.by_digest.try_insert(full, id).map_err(|err| err.why)? };
        if let Some(n) = name {
            let _previous = with alloc = self.buffers.alloc { self.buffers.names.try_insert(id, Name::new(n)).map_err(|err| err.why)? };
        }
        Ok(id)
    }

    /// `inner` placed by `p`, canonical: folded into a primitive's frame, composed with a
    /// placement, dropped when the identity.
    fn wrap(&mut self, inner: NodeId, p: Placement, name: Option<&str>) -> Result<NodeId, CadError> {
        if p.is_identity() {
            return Ok(inner);
        }
        let compose = |p: Placement, frame: &Placement| -> Result<Placement, CadError> {
            let shift = p.linear().apply(frame.shift_m()).to_array();
            let key = p.key();
            for (&v, &offset) in shift.iter().zip(key.iter().skip(9)) {
                if !crate::placement::fits_grid(v * 1e9) || snap_nm(v).checked_add(offset).is_none() {
                    return Err(CadError::argument(NodeKind::Place, name, "shift", Value::Ratio(v), "a representable composed translation"));
                }
            }
            let q = p.then_after(frame);
            let inverse = q.linear().transpose().apply(q.shift_m());
            for &v in inverse.to_array().iter() {
                if !crate::placement::fits_grid(-v * 1e9) {
                    return Err(CadError::argument(NodeKind::Place, name, "shift", Value::Ratio(-v), "a representable inverse translation"));
                }
            }
            Ok(q)
        };
        let r = *self.rec(inner);
        // Only this method creates Placed nodes, always over an unplaced operand.
        let (inner, p) = match r.node {
            Node::Empty => return Ok(inner),
            Node::Primitive { shape, frame } => {
                let frame = compose(p, &frame)?;
                let aabb = frame.apply_box(&shape_box(&shape));
                return self.intern(Node::Primitive { shape, frame }, r.level, aabb, name);
            }
            Node::Placed { inner: i, placement } => (i, compose(p, &placement)?),
            Node::Extrude { .. }
            | Node::Revolve { .. }
            | Node::Loft { .. }
            | Node::GuidedLoft { .. }
            | Node::Scale { .. }
            | Node::Affine { .. }
            | Node::MirrorFold { .. }
            | Node::Repeat { .. }
            | Node::Boolean { .. }
            | Node::VariableBoolean { .. }
            | Node::Grow { .. }
            | Node::Erode { .. }
            | Node::VariableOffset { .. }
            | Node::Shell { .. }
            | Node::Twist { .. }
            | Node::Bend { .. }
            | Node::Taper { .. }
            | Node::Detail { .. }
            | Node::Redistance { .. } => (inner, p),
        };
        if p.is_identity() {
            return Ok(inner);
        }
        let p = compose(p, &Placement::IDENTITY)?;
        let r = self.rec(inner);
        let aabb = p.apply_box(&r.aabb);
        self.intern(Node::Placed { inner, placement: p }, r.level, aabb, name)
    }

    // ---- primitives -----------------------------------------------------------------------

    fn primitive<K: Ex>(&mut self, shape: Shape, level: Level, name: Option<&str>) -> Result<Solid<K>, CadError> {
        let aabb = shape_box(&shape);
        Ok(Solid::new(self.intern(Node::Primitive { shape, frame: Placement::IDENTITY }, level, aabb, name)?))
    }

    /// The empty solid: the identity of union.
    pub fn empty(&mut self) -> Result<Solid<Exact>, CadError> {
        Ok(Solid::new(self.intern(Node::Empty, Level::Exact, Aabb3::EMPTY, None)?))
    }

    /// `z <= 0`.
    pub fn half_space(&mut self, o: HalfSpaceOpts<'_>) -> Result<Solid<Exact>, CadError> {
        self.primitive(Shape::HalfSpace, Level::Exact, o.name)
    }

    /// A sphere.
    pub fn sphere(&mut self, o: SphereOpts<'_>) -> Result<Solid<Exact>, CadError> {
        let r = positive(NodeKind::Sphere, o.name, "radius", o.radius)?;
        self.primitive(Shape::Sphere { r }, Level::Exact, o.name)
    }

    /// A box (rounded when `round > 0`).
    pub fn cuboid(&mut self, o: BoxOpts<'_>) -> Result<Solid<Exact>, CadError> {
        let k = NodeKind::Box;
        let [x, y, z] = o.size;
        let half = [
            positive(k, o.name, "size x", x)? / 2,
            positive(k, o.name, "size y", y)? / 2,
            positive(k, o.name, "size z", z)? / 2,
        ];
        let [hx, hy, hz] = half;
        let round = o.round.as_nm();
        let most = hx.min(hy).min(hz);
        if round < 0 || round > most {
            return Err(CadError::argument(k, o.name, "round", Value::Length(o.round), "from zero to half the smallest side"));
        }
        self.primitive(Shape::Box { half, round }, Level::Exact, o.name)
    }

    /// A cylinder.
    pub fn cylinder(&mut self, o: CylinderOpts<'_>) -> Result<Solid<Exact>, CadError> {
        let r = positive(NodeKind::Cylinder, o.name, "radius", o.radius)?;
        let h = positive(NodeKind::Cylinder, o.name, "height", o.height)?;
        self.primitive(Shape::Cylinder { r, half_h: h / 2 }, Level::Exact, o.name)
    }

    /// A capsule.
    pub fn capsule(&mut self, o: CapsuleOpts<'_>) -> Result<Solid<Exact>, CadError> {
        let r = positive(NodeKind::Capsule, o.name, "radius", o.radius)?;
        let l = o.length.as_nm();
        if l < 0 {
            return Err(CadError::argument(NodeKind::Capsule, o.name, "length", Value::Length(o.length), "zero (a sphere) or more"));
        }
        self.primitive(Shape::Capsule { r, half_h: l / 2 }, Level::Exact, o.name)
    }

    /// A cone or frustum.
    pub fn cone(&mut self, o: ConeOpts<'_>) -> Result<Solid<Exact>, CadError> {
        let k = NodeKind::Cone;
        let h = positive(k, o.name, "height", o.height)?;
        if h < 2 {
            return Err(CadError::argument(k, o.name, "height", Value::Length(o.height), "at least 2 nm for a nonzero half-height"));
        }
        let (r0, r1) = (o.bottom.as_nm(), o.top.as_nm());
        if r0 < 0 || r1 < 0 || (r0 == 0 && r1 == 0) {
            let bad = if r0 < 0 || (r0 == 0 && r1 == 0) { o.bottom } else { o.top };
            return Err(CadError::argument(k, o.name, "radius", Value::Length(bad), "both radii zero or more, one above zero"));
        }
        self.primitive(Shape::Cone { r0, r1, half_h: h / 2 }, Level::Exact, o.name)
    }

    /// A torus.
    pub fn torus(&mut self, o: TorusOpts<'_>) -> Result<Solid<Exact>, CadError> {
        let big = positive(NodeKind::Torus, o.name, "major radius", o.major)?;
        let small = positive(NodeKind::Torus, o.name, "minor radius", o.minor)?;
        self.primitive(Shape::Torus { big, small }, Level::Exact, o.name)
    }

    fn radii(kind: NodeKind, name: Option<&str>, r: [Length; 3]) -> Result<[i64; 3], CadError> {
        let [x, y, z] = r;
        Ok([
            positive(kind, name, "radius x", x)?,
            positive(kind, name, "radius y", y)?,
            positive(kind, name, "radius z", z)?,
        ])
    }

    /// An ellipsoid: a bound, `(|p / r| - 1) min(r)` (1-Lipschitz, zero on the surface).
    pub fn ellipsoid(&mut self, o: EllipsoidOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let k = NodeKind::Ellipsoid;
        let radii = Self::radii(k, o.name, o.radii)?;
        let level = if self.plant.has(CadPlant::EllipsoidExact) { Level::Exact } else { Level::Bound };
        self.primitive(Shape::Ellipsoid { radii }, level, o.name)
    }

    /// A superellipsoid: a bound, `(|p / r|_e - 1) min(r) / L_e`.
    pub fn superellipsoid(&mut self, o: SuperellipsoidOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let k = NodeKind::Superellipsoid;
        let radii = Self::radii(k, o.name, o.radii)?;
        if !(o.exponent >= 1.0 && o.exponent <= 1000.0) {
            return Err(CadError::argument(k, o.name, "exponent", Value::Ratio(o.exponent), "from 1 (an octahedron) to 1000"));
        }
        let e_ppm = trunc_i64(core::f64::math::round(o.exponent * 1e6));
        self.primitive(Shape::Superellipsoid { radii, e_ppm }, Level::Bound, o.name)
    }

    /// A triply periodic minimal surface (TPMS) gyroid sheet: a 1-Lipschitz bound,
    /// `|sin(kx)cos(ky) + sin(ky)cos(kz) + sin(kz)cos(kx)| / (k sqrt(3)) - thickness / 2`
    /// where `k = 2 pi / period` (`||grad g|| <= k sqrt(3)` everywhere by Cauchy-Schwarz).
    pub fn gyroid(&mut self, o: GyroidOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let k = NodeKind::Gyroid;
        let period = positive(k, o.name, "period", o.period)?;
        let thickness = positive(k, o.name, "thickness", o.thickness)?;
        self.primitive(Shape::Gyroid { period, thickness }, Level::Bound, o.name)
    }

    // ---- profiles and what takes them ---------------------------------------------------

    fn add_profile(&mut self, p: &Profile<'_>, name: Option<&str>) -> Result<(ProfileId, Level), CadError> {
        let start = self.buffers.segs.len() / SEG_WIDTH;
        let most = self.limits.most_profile_points;
        let alloc = self.buffers.alloc;
        let mut key_extra = with alloc = alloc { crate::work_vec::<i64>(0)? };
        let segs = &mut self.buffers.segs;
        let reduced = profile::reduce(
            p,
            name,
            most,
            |s| {
                table_start(segs.len() / SEG_WIDTH, 1, "profile segment")?;
                with alloc = alloc { segs.try_extend_from_slice(&s.to_row())? };
                Ok(())
            },
            |k| with alloc = alloc { key_extra.try_push(k).map_err(|err| CadError::Alloc(err.why)) },
        );
        let (red, closed) = match reduced {
            Ok(v) => v,
            Err(e) => {
                self.buffers.segs.truncate(start * SEG_WIDTH);
                return Err(e);
            }
        };
        let mut h = H::new(PROFILE_CONTEXT);
        use profile::ProfileTag;
        h.u8(match red.tag {
            ProfileTag::Circle => 1,
            ProfileTag::Rect => 2,
            ProfileTag::RoundedRect => 3,
            ProfileTag::Polygon => 4,
            ProfileTag::Path => 5,
            ProfileTag::Superellipse => 6,
            ProfileTag::Naca4 => 7,
            ProfileTag::Bezier => 8,
        });
        for v in red.key {
            h.i64(v);
        }
        for v in key_extra.iter() {
            h.i64(*v);
        }
        let digest = h.done();
        if let Some(id) = self.buffers.profile_by_digest.get(&digest).copied() {
            self.buffers.segs.truncate(start * SEG_WIDTH);
            return Ok((id, self.profile_rec(id).level));
        }
        // Reserve both indexes before publishing the new row. Duplicate and
        // malformed profiles never need space for another index entry.
        let reserved = with alloc = alloc {
            match self.buffers.profiles.try_reserve(1) {
                Ok(()) => self.buffers.profile_by_digest.try_reserve(1),
                Err(error) => Err(error),
            }
        };
        if let Err(error) = reserved {
            self.buffers.segs.truncate(start * SEG_WIDTH);
            return Err(CadError::Alloc(error));
        }
        let len = self.buffers.segs.len() / SEG_WIDTH - start;
        let id = ProfileId(match table_start(self.buffers.profiles.len(), 1, "profile") {
            Ok(id) => id,
            Err(e) => {
                self.buffers.segs.truncate(start * SEG_WIDTH);
                return Err(e);
            }
        });
        let closed = match closed {
            Some(form) => form,
            None => Closed::Path {
                start: table_start(start, len, "profile segment")?,
                len: table_start(len, 0, "profile segment")?,
            },
        };
        with alloc = self.buffers.alloc { self.buffers.profiles.try_push(ProfileRec { digest, level: red.level, bounds: red.bounds, closed }).map_err(|err| err.why)? };
        let _previous = with alloc = self.buffers.alloc { self.buffers.profile_by_digest.try_insert(digest, id).map_err(|err| err.why)? };
        Ok((id, red.level))
    }

    /// An exact profile (every form but the superellipse).
    pub fn profile(&mut self, o: ProfileOpts<'_>) -> Result<Prof<Exact>, CadError> {
        if let Profile::Superellipse { exponent, .. } = o.profile {
            return Err(CadError::argument(NodeKind::Profile, o.name, "profile", Value::Ratio(exponent), "an exact profile; a superellipse is a bound, made by `superellipse_profile`"));
        }
        let (id, _) = self.add_profile(&o.profile, o.name)?;
        Ok(Prof { id, level: PhantomData })
    }

    /// Any profile, as a bound.
    pub fn superellipse_profile(&mut self, o: ProfileOpts<'_>) -> Result<Prof<Bound>, CadError> {
        let (id, _) = self.add_profile(&o.profile, o.name)?;
        Ok(Prof { id, level: PhantomData })
    }

    /// `profile` extruded along `z`, centred: exact for an exact profile.
    pub fn extrude<K: Ex>(&mut self, profile: Prof<K>, o: ExtrudeOpts<'_>) -> Result<Solid<K>, CadError> {
        let h = positive(NodeKind::Extrude, o.name, "height", o.height)?;
        let p = *self.checked_profile(profile.id)?;
        let [x0, y0, x1, y1] = p.bounds;
        let half = m(h / 2);
        let aabb = Aabb3::new(Vec3::new(x0, y0, -half), Vec3::new(x1, y1, half));
        Ok(Solid::new(self.intern(Node::Extrude { profile: profile.id, half_h: h / 2 }, p.level, aabb, o.name)?))
    }

    fn revolve_node(&mut self, profile: ProfileId, offset: i64, kind: NodeKind, name: Option<&str>) -> Result<NodeId, CadError> {
        let p = *self.checked_profile(profile)?;
        let [x0, y0, x1, y1] = p.bounds;
        if x0 + m(offset) < 0.0 {
            return Err(CadError::argument(kind, name, "profile", Value::Length(Length::nm(snap_nm(x0))), "a profile on the positive side of the axis (its least x plus the radius at or above zero)"));
        }
        let r = m(offset) + x0.abs().max(x1.abs());
        let aabb = Aabb3::new(Vec3::new(-r, -r, y0), Vec3::new(r, r, y1));
        self.intern(Node::Revolve { profile, offset }, p.level, aabb, name)
    }

    /// `profile` revolved a whole turn about `z` (its `x` the distance from the axis): exact
    /// for an exact profile on the positive side.
    pub fn revolve<K: Ex>(&mut self, profile: Prof<K>, o: RevolveOpts<'_>) -> Result<Solid<K>, CadError> {
        Ok(Solid::new(self.revolve_node(profile.id, 0, NodeKind::Revolve, o.name)?))
    }

    /// The wedge between the `+x` axis and the direction at `angle` counterclockwise, about
    /// `z`: two half-spaces, intersected (at most half a turn) or joined.
    fn wedge(&mut self, angle: Angle, kind: NodeKind, name: Option<&str>) -> Result<NodeId, CadError> {
        let turn = Angle::<Plain>::PER_TURN;
        let a = angle.as_microarcsec();
        if a <= 0 || a > turn {
            return Err(CadError::argument(kind, name, "angle", Value::Angle(angle), "above zero, at most a whole turn"));
        }
        let (s, c) = sin_cos_angle(a);
        let half = |g: &mut Self, n: Vec3| -> Result<NodeId, CadError> {
            let frame = match Placement::along(n, Vec3::ZERO) {
                Some(f) => f,
                None => Placement::IDENTITY,
            };
            let h = g.intern(Node::Primitive { shape: Shape::HalfSpace, frame: Placement::IDENTITY }, Level::Exact, shape_box(&Shape::HalfSpace), None)?;
            g.wrap(h, frame, None)
        };
        let h1 = half(self, Vec3::new(0.0, -1.0, 0.0))?;
        let h2 = half(self, Vec3::new(-s, c, 0.0))?;
        let op = if 2 * a <= turn { Boolean::Intersect } else { Boolean::Union };
        self.boolean(op, Edge::Sharp, h1, h2, None)
    }

    /// `profile` revolved through `angle` (a bound: the whole revolution cut by a wedge).
    pub fn revolve_part<K: Ex>(&mut self, profile: Prof<K>, o: RevolvePartOpts<'_>) -> Result<Solid<Bound>, CadError> {
        if o.angle.as_microarcsec() == Angle::<Plain>::PER_TURN {
            return Ok(Solid::new(self.revolve_node(profile.id, 0, NodeKind::Revolve, o.name)?));
        }
        let full = self.revolve_node(profile.id, 0, NodeKind::Revolve, None)?;
        let w = self.wedge(o.angle, NodeKind::Revolve, o.name)?;
        Ok(Solid::new(self.boolean(Boolean::Intersect, Edge::Sharp, full, w, o.name)?))
    }

    /// `profile` swept along the arc of `radius` about `z` from `+x` through `angle`: the
    /// profile's `x` is the offset from the arc outwards, its `y` is `z`.
    pub fn sweep_arc<K: Ex>(&mut self, profile: Prof<K>, o: SweepArcOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let r = positive(NodeKind::SweepArc, o.name, "radius", o.radius)?;
        let full = self.revolve_node(profile.id, r, NodeKind::SweepArc, None)?;
        if o.angle.as_microarcsec() == Angle::<Plain>::PER_TURN {
            if let Some(n) = o.name {
                if self.buffers.names.get(&full).is_none() {
                    let _previous = with alloc = self.buffers.alloc { self.buffers.names.try_insert(full, Name::new(n)).map_err(|err| err.why)? };
                }
            }
            return Ok(Solid::new(full));
        }
        let w = self.wedge(o.angle, NodeKind::SweepArc, o.name)?;
        Ok(Solid::new(self.boolean(Boolean::Intersect, Edge::Sharp, full, w, o.name)?))
    }

    /// `profile` swept along a polyline: one extrusion a segment, each cut at its joints by
    /// the bisecting planes (mitres). Joints turn at most a quarter turn.
    pub fn sweep_polyline<K: Ex>(&mut self, profile: Prof<K>, o: SweepPolylineOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let kind = NodeKind::SweepPolyline;
        let pts = o.points;
        let bad = |arg, value, accepted| CadError::argument(kind, o.name, arg, value, accepted);
        if pts.len() < 2 {
            return Err(bad("points", Value::Count(wide(pts.len())), "at least 2"));
        }
        if wide(pts.len()) > u64::from(self.limits.most_copies) {
            return Err(bad("points", Value::Count(wide(pts.len())), "at most Limits::most_copies"));
        }
        let p = *self.checked_profile(profile.id)?;
        let reach = p.bounds.iter().fold(0.0f64, |a, v| a.max(v.abs()));
        let point = |[x, y, z]: [Length; 3]| Vec3::new(x.as_m(), y.as_m(), z.as_m());
        let mut layer = with alloc = self.buffers.alloc { crate::work_vec::<NodeId>(pts.len() - 1)? };
        for (i, (&start, &end)) in pts.iter().zip(pts.iter().skip(1)).enumerate() {
            let (a, b) = (point(start), point(end));
            let d = b - a;
            let len = d.length();
            let Some(dir) = d.normalized() else {
                return Err(bad("points", Value::Count(wide(i)), "consecutive points apart"));
            };
            // Mitre at each interior end: the segment runs `reach` past it, cut by the bisector.
            let (mut cut_start, mut cut_end) = (None, None);
            let (mut ext0, mut ext1) = (0.0, 0.0);
            if let Some(&previous) = i.checked_sub(1).and_then(|j| pts.get(j)) {
                let prev = (a - point(previous)).normalized()
                    .ok_or_else(|| bad("points", Value::Count(wide(i)), "consecutive points apart"))?;
                if prev.dot(dir) < -1e-12 {
                    return Err(bad("joint", Value::Count(wide(i)), "a turn of at most a quarter turn"));
                }
                // The cut keeps the side ahead of the bisector at `a`.
                if let Some(n) = (prev + dir).normalized() {
                    cut_start = Some((a, -n));
                }
                ext0 = reach;
            }
            if let Some(&following) = pts.get(i + 2) {
                let next = (point(following) - b).normalized()
                    .ok_or_else(|| bad("points", Value::Count(wide(i)), "consecutive points apart"))?;
                if next.dot(dir) < -1e-12 {
                    return Err(bad("joint", Value::Count(wide(i) + 1), "a turn of at most a quarter turn"));
                }
                if let Some(n) = (dir + next).normalized() {
                    cut_end = Some((b, n));
                }
                ext1 = reach;
            }
            let half = len * 0.5 + (ext0 + ext1) * 0.5;
            let centre = a + dir * ((len + ext1 - ext0) * 0.5);
            let half_nm = snap_nm(half);
            let Some(height) = half_nm.max(1).checked_mul(2) else {
                return Err(bad("points", Value::Count(wide(i)), "a segment including mitres fitting in a Length"));
            };
            let piece = self.extrude(profile, ExtrudeOpts { height: Length::nm(height), name: None })?;
            let frame = Placement::along(dir, centre)
                .ok_or_else(|| bad("points", Value::Count(wide(i)), "a representable segment frame"))?;
            let mut seg = self.wrap(piece.id, frame, None)?;
            for (pt, n) in [cut_start, cut_end].into_iter().flatten() {
                let h = self.intern(Node::Primitive { shape: Shape::HalfSpace, frame: Placement::IDENTITY }, Level::Exact, shape_box(&Shape::HalfSpace), None)?;
                let frame = Placement::along(n, pt)
                    .ok_or_else(|| bad("points", Value::Count(wide(i)), "a representable segment frame"))?;
                let h = self.wrap(h, frame, None)?;
                seg = self.boolean(Boolean::Intersect, Edge::Sharp, seg, h, None)?;
            }
            with alloc = self.buffers.alloc { layer.try_push(seg).map_err(|err| err.why)? };
        }
        let id = self.balanced_boolean(Boolean::Union, Edge::Sharp, &mut layer, o.name)?;
        Ok(Solid::new(id))
    }

    /// A loft through stations: between two stations the field is the linear blend of their
    /// profiles' fields in height, divided by `sqrt(1 + k^2)` with `k` the most any two
    /// neighbouring profiles' fields can differ per unit height (their boxes' diameter over the
    /// gap); cut to the first and last heights. A bound.
    pub fn loft(&mut self, o: LoftOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let kind = NodeKind::Loft;
        let st = o.stations;
        let bad = |arg, value, accepted| CadError::argument(kind, o.name, arg, value, accepted);
        let (first, last) = match st {
            [first, .., last] if wide(st.len()) <= u64::from(self.limits.most_stations) => (first, last),
            [..] => return Err(bad("stations", Value::Count(wide(st.len())), "2 to Limits::most_stations")),
        };
        let mut k: f64 = 0.0;
        let mut previous = self.checked_profile(first.profile.id)?.bounds;
        let [mut lx, mut ly, mut hx, mut hy] = previous;
        for (prev, s) in st.iter().zip(st.iter().skip(1)) {
            let [px, py, qx, qy] = self.checked_profile(s.profile.id)?.bounds;
            let gap = delta_m(s.z.as_nm(), prev.z.as_nm());
            if gap <= 0.0 || s.z.as_m() <= prev.z.as_m() {
                return Err(bad("station height", Value::Length(s.z), "heights strictly increasing"));
            }
            let [ax, ay, bx, by] = previous;
            let diam = blaze_math::hypot(qx.max(bx) - px.min(ax), qy.max(by) - py.min(ay));
            k = k.max(diam / gap);
            previous = [px, py, qx, qy];
            lx = lx.min(px);
            ly = ly.min(py);
            hx = hx.max(qx);
            hy = hy.max(qy);
        }
        let l = blaze_math::sqrt(1.0 + k * k);
        if !crate::placement::fits_grid(l * 1e6) {
            return Err(bad("stations", Value::Ratio(l), "a representable Lipschitz bound"));
        }
        let start = table_start(self.buffers.stations.len(), st.len(), "loft station")?;
        with alloc = self.buffers.alloc { self.buffers.stations.try_reserve(st.len())? };
        for s in st {
            with alloc = self.buffers.alloc { self.buffers.stations.try_push((s.z.as_nm(), s.profile.id)).map_err(|err| err.why)? };
        }
        let aabb = Aabb3::new(Vec3::new(lx, ly, first.z.as_m()), Vec3::new(hx, hy, last.z.as_m()));
        let node = Node::Loft { start, len: table_start(st.len(), 0, "loft station")?, lipschitz_ppm: ppm_up(l) };
        let before = self.buffers.nodes.len();
        let id = self.intern(node, Level::Bound, aabb, o.name);
        if self.buffers.nodes.len() == before {
            // Already present: its stations are the earlier copy's; drop these.
            self.buffers.stations.truncate(crate::idx(start));
        }
        Ok(Solid::new(id?))
    }

    // ---- maps -----------------------------------------------------------------------------

    /// `s` placed by `p` (a rigid map, maybe mirroring): keeps its level.
    pub fn place<K: Ex>(&mut self, s: Solid<K>, p: Placement) -> Result<Solid<K>, CadError> {
        self.check(s.id)?;
        Ok(Solid::new(self.wrap(s.id, p, None)?))
    }

    /// `s` scaled about the origin by `factor`: keeps its level.
    pub fn scale<K: Ex>(&mut self, s: Solid<K>, o: ScaleOpts<'_>) -> Result<Solid<K>, CadError> {
        self.check(s.id)?;
        if !(o.factor > 1e-6 && o.factor < 1e6) {
            return Err(CadError::argument(NodeKind::Scale, o.name, "factor", Value::Ratio(o.factor), "from 10^-6 to 10^6"));
        }
        let pp12 = trunc_i64(core::f64::math::round(o.factor * 1e12));
        Ok(Solid::new(self.scale_node(s.id, pp12, o.name)?))
    }

    fn scale_node(&mut self, id: NodeId, pp12: i64, name: Option<&str>) -> Result<NodeId, CadError> {
        if pp12 == 1_000_000_000_000 {
            return Ok(id);
        }
        let (p, inner) = self.split(id)?;
        let r = *self.rec(inner);
        let scaled_shift = p.shift_m() * (i64_f64(pp12) / 1e12);
        if !scaled_shift.to_array().iter().all(|v| crate::placement::fits_grid(*v * 1e9)) {
            return Err(CadError::argument(NodeKind::Scale, name, "shift", Value::Ratio(i64_f64(pp12) / 1e12), "a representable scaled shift"));
        }
        let mut base = r.aabb;
        let mut factor = pp12;
        let node = match r.node {
            Node::Empty => return Ok(inner),
            Node::Scale { inner: i, factor_pp12 } => {
                let f = (i128::from(factor_pp12) * i128::from(pp12) + 500_000_000_000) / 1_000_000_000_000;
                let invalid = || CadError::argument(NodeKind::Scale, name, "combined factor",
                    Value::Ratio(i64_f64(factor_pp12) * i64_f64(pp12) / 1e24), "a positive scale representable in trillionths");
                let Ok(f) = i64::try_from(f) else { return Err(invalid()) };
                if f <= 0 {
                    return Err(invalid());
                }
                base = self.rec(i).aabb;
                factor = f;
                if f == 1_000_000_000_000 {
                    return self.wrap(i, p.with_shift_scaled(i64_f64(pp12) / 1e12), name);
                }
                Node::Scale { inner: i, factor_pp12: f }
            }
            Node::Primitive { .. }
            | Node::Extrude { .. }
            | Node::Revolve { .. }
            | Node::Loft { .. }
            | Node::GuidedLoft { .. }
            | Node::Placed { .. }
            | Node::Affine { .. }
            | Node::MirrorFold { .. }
            | Node::Repeat { .. }
            | Node::Boolean { .. }
            | Node::VariableBoolean { .. }
            | Node::Grow { .. }
            | Node::Erode { .. }
            | Node::VariableOffset { .. }
            | Node::Shell { .. }
            | Node::Twist { .. }
            | Node::Bend { .. }
            | Node::Taper { .. }
            | Node::Detail { .. }
            | Node::Redistance { .. } => Node::Scale { inner, factor_pp12: pp12 },
        };
        let f = i64_f64(pp12) / 1e12;
        let combined = i64_f64(factor) / 1e12;
        // Do not round an empty intersection into a point. Keep exact zeros on
        // mirror planes and round other products outward, including underflow.
        let aabb = if base.is_empty() {
            Aabb3::EMPTY
        } else {
            let lo = base.lo.to_array().map(|x| if x == 0.0 { x } else { blaze_math::next_down(x * combined) });
            let hi = base.hi.to_array().map(|x| if x == 0.0 { x } else { blaze_math::next_up(x * combined) });
            Aabb3::new(Vec3::from_array(lo), Vec3::from_array(hi))
        };
        let id = self.intern(node, r.level, aabb, name)?;
        self.wrap(id, p.with_shift_scaled(f), None)
    }

    /// `s` under a general affine map: a bound, divided by the inverse's Frobenius norm.
    pub fn affine<K: Ex>(&mut self, s: Solid<K>, o: AffineOpts<'_>) -> Result<Solid<Bound>, CadError> {
        self.check(s.id)?;
        let grid = |v: f64| trunc_i64(core::f64::math::round(v * (1.0 / crate::placement::LINEAR_GRID)));
        let mut key = [0i64; 12];
        let mut rows = [[0.0; 3]; 3];
        let mut entries = key.iter_mut();
        for (row, input) in rows.iter_mut().zip(o.linear.rows) {
            for (cell, v) in row.iter_mut().zip(input) {
                if !crate::placement::fits_grid(v / crate::placement::LINEAR_GRID) {
                    return Err(CadError::argument(NodeKind::Affine, o.name, "linear", Value::Ratio(v), "a finite entry on the linear grid"));
                }
                let g = grid(v);
                *entries.next().ok_or(CadError::Full { what: "affine key", most: 12 })? = g;
                *cell = i64_f64(g) * crate::placement::LINEAR_GRID;
            }
        }
        for (slot, l) in entries.zip(o.shift) {
            *slot = l.as_nm();
        }
        let shift = Vec3::from_array(o.shift.map(|v| v.as_m()));
        let Ok(a) = Affine3::general(Mat3::new(rows), shift) else {
            return Err(CadError::argument(NodeKind::Affine, o.name, "linear", Value::Ratio(Mat3::new(rows).det()), "an invertible matrix (determinant away from zero)"));
        };
        let r = *self.rec(s.id);
        let aabb = a.apply_box(&r.aabb);
        let l = a.lipschitz_of_inverse();
        if !crate::placement::fits_grid(l * 1e6) {
            return Err(CadError::argument(NodeKind::Affine, o.name, "linear", Value::Ratio(l), "a representable inverse Lipschitz bound"));
        }
        let node = Node::Affine { inner: s.id, key, lipschitz_ppm: ppm_up(l.max(1.0)) };
        Ok(Solid::new(self.intern(node, Level::Bound, aabb, o.name)?))
    }

    /// `s` and its mirror image across the plane through the origin normal to `axis`, as one
    /// fold: `s` must lie on one side (else [`CadError::Overlap`]). Keeps the level.
    pub fn mirror<K: Ex>(&mut self, s: Solid<K>, o: MirrorOpts<'_>) -> Result<Solid<K>, CadError> {
        self.check(s.id)?;
        let r = *self.rec(s.id);
        let i = o.axis.index();
        let axis_error = CadError::Full { what: "mirror axis", most: 3 };
        let lo = *r.aabb.lo.to_array().get(i).ok_or(axis_error)?;
        let hi = *r.aabb.hi.to_array().get(i).ok_or(axis_error)?;
        let inner = if lo >= 0.0 {
            s.id
        } else if hi <= 0.0 {
            self.wrap(s.id, Placement::mirror(o.axis), None)?
        } else {
            return Err(CadError::Overlap {
                kind: NodeKind::Mirror,
                name: o.name.map(Name::new),
                extent: Length::nm(snap_nm(hi - lo)),
                room: Length::ZERO,
            });
        };
        let ib = self.rec(inner).aabb;
        let mut lo2 = ib.lo.to_array();
        *lo2.get_mut(i).ok_or(axis_error)? = -*ib.hi.to_array().get(i).ok_or(axis_error)?;
        let aabb = Aabb3::new(Vec3::from_array(lo2), ib.hi);
        Ok(Solid::new(self.intern(Node::MirrorFold { inner, axis: o.axis }, r.level, aabb, o.name)?))
    }

    /// `count` copies along `axis`, `step` apart. The operand must lie within half a step of
    /// the origin along the axis ([`CadError::Overlap`] otherwise). `Inside` from an exact or
    /// inside-exact operand (see `level.rs`).
    pub fn linear_repeat<K: Ex>(&mut self, s: Solid<K>, o: RepeatOpts<'_>) -> Result<Solid<K::Repeated>, CadError> {
        self.check(s.id)?;
        let kind = NodeKind::LinearRepeat;
        let step = positive(kind, o.name, "step", o.step)?;
        if o.count == 0 || o.count > self.limits.most_copies {
            return Err(CadError::argument(kind, o.name, "count", Value::Count(u64::from(o.count)), "1 to Limits::most_copies"));
        }
        if o.count == 1 {
            return Ok(Solid::new(s.id));
        }
        let r = *self.rec(s.id);
        if !finite(&r.aabb) {
            return Err(CadError::Unbounded { kind, name: o.name.map(Name::new), what: "the operand" });
        }
        let i = o.axis.index();
        let axis_error = CadError::Full { what: "repeat axis", most: 3 };
        let lo = *r.aabb.lo.to_array().get(i).ok_or(axis_error)?;
        let mut hi = r.aabb.hi.to_array();
        let end = hi.get_mut(i).ok_or(axis_error)?;
        let w = lo.abs().max(end.abs());
        let width = core::f64::math::ceil(w * 1e9);
        let w_nm = if crate::placement::fits_grid(width) { trunc_i64(width) } else { i64::MAX };
        let extent = w_nm.saturating_mul(2);
        if extent >= step {
            return Err(CadError::Overlap { kind, name: o.name.map(Name::new), extent: Length::nm(extent), room: o.step });
        }
        *end += m(step) * f64::from(o.count - 1);
        let aabb = Aabb3::new(r.aabb.lo, Vec3::from_array(hi));
        let node = Node::Repeat { inner: s.id, axis: o.axis, step, count: o.count, extent: w_nm };
        Ok(Solid::new(self.intern(node, r.level.repeated(), aabb, o.name)?))
    }

    /// `count` copies turned evenly about `z`: a union of placed copies (each turn a whole
    /// number of micro-arcseconds: exact when `count` divides 1,296,000,000,000).
    pub fn circular_repeat<K: Join<K>>(&mut self, s: Solid<K>, o: CircularOpts<'_>) -> Result<Solid<K::Union>, CadError> {
        self.check(s.id)?;
        if o.count == 0 || o.count > self.limits.most_copies {
            return Err(CadError::argument(NodeKind::CircularRepeat, o.name, "count", Value::Count(u64::from(o.count)), "1 to Limits::most_copies"));
        }
        // Keep the two reduction layers within 6 MiB even with raised graph limits.
        const MAX_COPIES: u32 = 1 << 20;
        if o.count > MAX_COPIES {
            return Err(CadError::Full { what: "circular repeat copy", most: u64::from(MAX_COPIES) });
        }
        let turn = i128::from(Angle::<Plain>::PER_TURN);
        let mut layer = with alloc = self.buffers.alloc { crate::work_vec::<NodeId>(crate::idx(o.count))? };
        for k in 0..o.count {
            let a = (turn * i128::from(k) + i128::from(o.count) / 2) / i128::from(o.count);
            let Ok(angle) = i64::try_from(a) else {
                return Err(CadError::Full { what: "repeat angle", most: i64::MAX.unsigned_abs() });
            };
            let p = Placement::rotation(Axis::Z, Angle::microarcsec(angle));
            let copy = self.wrap(s.id, p, None)?;
            with alloc = self.buffers.alloc { layer.try_push(copy).map_err(|err| err.why)? };
        }
        // A balanced tree of unions: depth log2(count).
        let id = self.balanced_boolean(Boolean::Union, Edge::Sharp, &mut layer, o.name)?;
        Ok(Solid::new(id))
    }

    // ---- booleans -------------------------------------------------------------------------

    /// Reduces a non-empty `layer` into a balanced binary tree of depth `ceil(log2(len))`,
    /// reusing two arena buffers across levels.
    fn balanced_boolean(&mut self, op: Boolean, edge: Edge, layer: &mut Vec<NodeId>, name: Option<&str>) -> Result<NodeId, CadError> {
        let len = layer.len();
        let mut next = with alloc = self.buffers.alloc { crate::work_vec::<NodeId>(len / 2 + len % 2)? };
        while layer.len() > 1 {
            next.clear();
            let final_merge = layer.len() == 2;
            for pair in layer.chunks(2) {
                let id = if let &[left, right] = pair {
                    self.boolean(op, edge, left, right, if final_merge { name } else { None })?
                } else {
                    *pair.first().ok_or(CadError::Foreign { id: u32::MAX })?
                };
                with alloc = self.buffers.alloc { next.try_push(id).map_err(|err| err.why)? };
            }
            blaze_own::swap_linear(layer, &mut next);
        }
        let id = *layer.first().ok_or(CadError::Foreign { id: u32::MAX })?;
        if let Some(n) = name {
            if self.buffers.names.get(&id).is_none() {
                let _previous = with alloc = self.buffers.alloc { self.buffers.names.try_insert(id, Name::new(n)).map_err(|err| err.why)? };
            }
        }
        Ok(id)
    }

    fn boolean_all<K: Ex>(&mut self, op: Boolean, edge: Edge, kind: NodeKind, solids: &[Solid<K>], name: Option<&str>) -> Result<NodeId, CadError> {
        if solids.is_empty() {
            return Err(CadError::argument(kind, name, "solids", Value::Count(0), "at least 1 solid"));
        }
        // Repeated operands can reduce to one node. Only interned nodes count
        // against most_nodes, and work_vec caps the initial allocation.
        let mut layer = with alloc = self.buffers.alloc { crate::work_vec::<NodeId>(solids.len())? };
        for s in solids {
            self.check(s.id)?;
            with alloc = self.buffers.alloc { layer.try_push(s.id).map_err(|err| err.why)? };
        }
        self.balanced_boolean(op, edge, &mut layer, name)
    }

    fn boolean(&mut self, op: Boolean, edge: Edge, a: NodeId, b: NodeId, name: Option<&str>) -> Result<NodeId, CadError> {
        self.check(a)?;
        self.check(b)?;
        let (ea, eb) = (matches!(self.rec(a).node, Node::Empty), matches!(self.rec(b).node, Node::Empty));
        match op {
            Boolean::Union if ea => return Ok(b),
            Boolean::Union if eb => return Ok(a),
            Boolean::Intersect if ea || eb => return Ok(if ea { a } else { b }),
            Boolean::Difference if ea || eb => return Ok(a),
            Boolean::Union | Boolean::Intersect | Boolean::Difference => {}
        }
        if a == b && op != Boolean::Difference && edge == Edge::Sharp {
            return Ok(a);
        }
        // Hoist a placement both operands share (split only then: splitting interns the
        // unplaced form, which a boolean of differently placed parts never needs).
        let (place, mut a, mut b) = if self.placement_of(a) == self.placement_of(b) && !self.placement_of(a).is_identity() {
            let (pa, ia) = self.split(a)?;
            let (_, ib) = self.split(b)?;
            (pa, ia, ib)
        } else {
            (Placement::IDENTITY, a, b)
        };
        if op.commutes() && !self.plant.has(CadPlant::OperandsUnordered) && self.rec(b).full < self.rec(a).full {
            core::mem::swap(&mut a, &mut b);
        }
        let (ra, rb) = (*self.rec(a), *self.rec(b));
        let level = match (op, edge) {
            (Boolean::Union, Edge::Sharp) => ra.level.union(rb.level),
            (Boolean::Intersect, Edge::Sharp) => ra.level.intersect(rb.level),
            (Boolean::Difference, Edge::Sharp) => ra.level.intersect(rb.level.complement()),
            (Boolean::Union | Boolean::Intersect | Boolean::Difference, Edge::Round { .. } | Edge::Chamfer { .. }) => Level::Bound,
        };
        let grow = match edge {
            Edge::Sharp => 0.0,
            Edge::Round { r } => m(r) * 0.25,
            Edge::Chamfer { r } => m(r),
        };
        let aabb = match op {
            Boolean::Union => ra.aabb.union(&rb.aabb).grow(grow),
            Boolean::Intersect => ra.aabb.intersect(&rb.aabb),
            Boolean::Difference => ra.aabb,
        };
        let id = self.intern(Node::Boolean { op, edge, a, b }, level, aabb, if place.is_identity() { name } else { None })?;
        self.wrap(id, place, if place.is_identity() { None } else { name })
    }

    /// Union of two solids with a sharp edge.
    pub fn union<A: Join<B>, B: Ex>(&mut self, a: Solid<A>, b: Solid<B>) -> Result<Solid<A::Union>, CadError> {
        Ok(Solid::new(self.boolean(Boolean::Union, Edge::Sharp, a.id, b.id, None)?))
    }

    /// Balanced binary tree of union operations, preserving level.
    /// Returns [`CadError::Argument`] when `solids` is empty.
    pub fn union_all<K: Join<K>>(&mut self, solids: &[Solid<K>]) -> Result<Solid<K::Union>, CadError> {
        Ok(Solid::new(self.boolean_all(Boolean::Union, Edge::Sharp, NodeKind::Union, solids, None)?))
    }

    /// Intersection of two solids with a sharp edge.
    pub fn intersect<A: Join<B>, B: Ex>(&mut self, a: Solid<A>, b: Solid<B>) -> Result<Solid<A::Intersect>, CadError> {
        Ok(Solid::new(self.boolean(Boolean::Intersect, Edge::Sharp, a.id, b.id, None)?))
    }

    /// Balanced binary tree of intersection operations, preserving level.
    /// Returns [`CadError::Argument`] when `solids` is empty.
    pub fn intersect_all<K: Join<K>>(&mut self, solids: &[Solid<K>]) -> Result<Solid<K::Intersect>, CadError> {
        Ok(Solid::new(self.boolean_all(Boolean::Intersect, Edge::Sharp, NodeKind::Intersect, solids, None)?))
    }

    /// Difference of two solids with a sharp edge.
    pub fn difference<A: Join<B::Complement>, B: Ex>(&mut self, a: Solid<A>, b: Solid<B>) -> Result<Solid<A::Intersect>, CadError> {
        Ok(Solid::new(self.boolean(Boolean::Difference, Edge::Sharp, a.id, b.id, None)?))
    }

    fn blend_edge(chamfer: bool, o: &BlendOpts<'_>) -> Result<(NodeKind, Edge), CadError> {
        let kind = if chamfer { NodeKind::ChamferBoolean } else { NodeKind::SmoothBoolean };
        let r = positive(kind, o.name, "radius", o.radius)?;
        let edge = if chamfer { Edge::Chamfer { r } } else { Edge::Round { r } };
        Ok((kind, edge))
    }

    /// Union with a constant rounded fillet (quadratic blend).
    pub fn round_union<A: Ex, B: Ex>(&mut self, a: Solid<A>, b: Solid<B>, o: BlendOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let (_, edge) = Self::blend_edge(false, &o)?;
        Ok(Solid::new(self.boolean(Boolean::Union, edge, a.id, b.id, o.name)?))
    }

    /// Union with a selective, spatially varying rounded fillet (quadratic blend).
    pub fn variable_round_union<A: Ex, B: Ex>(&mut self, a: Solid<A>, b: Solid<B>, o: VariableBlendOpts<'_>) -> Result<Solid<Bound>, CadError> {
        self.variable_boolean(Boolean::Union, false, a, b, o)
    }

    /// Balanced binary tree of union operations with a rounded fillet (quadratic blend) at every join.
    pub fn round_union_all<K: Ex>(&mut self, solids: &[Solid<K>], o: BlendOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let (kind, edge) = Self::blend_edge(false, &o)?;
        Ok(Solid::new(self.boolean_all(Boolean::Union, edge, kind, solids, o.name)?))
    }

    /// Intersection with a constant rounded fillet (quadratic blend).
    pub fn round_intersect<A: Ex, B: Ex>(&mut self, a: Solid<A>, b: Solid<B>, o: BlendOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let (_, edge) = Self::blend_edge(false, &o)?;
        Ok(Solid::new(self.boolean(Boolean::Intersect, edge, a.id, b.id, o.name)?))
    }

    /// Intersection with a selective, spatially varying rounded fillet (quadratic blend).
    pub fn variable_round_intersect<A: Ex, B: Ex>(&mut self, a: Solid<A>, b: Solid<B>, o: VariableBlendOpts<'_>) -> Result<Solid<Bound>, CadError> {
        self.variable_boolean(Boolean::Intersect, false, a, b, o)
    }

    /// Balanced binary tree of intersection operations with a rounded fillet (quadratic blend) at every join.
    pub fn round_intersect_all<K: Ex>(&mut self, solids: &[Solid<K>], o: BlendOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let (kind, edge) = Self::blend_edge(false, &o)?;
        Ok(Solid::new(self.boolean_all(Boolean::Intersect, edge, kind, solids, o.name)?))
    }

    /// Difference with a constant rounded fillet (quadratic blend).
    pub fn round_difference<A: Ex, B: Ex>(&mut self, a: Solid<A>, b: Solid<B>, o: BlendOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let (_, edge) = Self::blend_edge(false, &o)?;
        Ok(Solid::new(self.boolean(Boolean::Difference, edge, a.id, b.id, o.name)?))
    }

    /// Difference with a selective, spatially varying rounded fillet (quadratic blend).
    pub fn variable_round_difference<A: Ex, B: Ex>(&mut self, a: Solid<A>, b: Solid<B>, o: VariableBlendOpts<'_>) -> Result<Solid<Bound>, CadError> {
        self.variable_boolean(Boolean::Difference, false, a, b, o)
    }

    /// Union with a constant chamfer.
    pub fn chamfer_union<A: Ex, B: Ex>(&mut self, a: Solid<A>, b: Solid<B>, o: BlendOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let (_, edge) = Self::blend_edge(true, &o)?;
        Ok(Solid::new(self.boolean(Boolean::Union, edge, a.id, b.id, o.name)?))
    }

    /// Union with a selective, spatially varying chamfer.
    pub fn variable_chamfer_union<A: Ex, B: Ex>(&mut self, a: Solid<A>, b: Solid<B>, o: VariableBlendOpts<'_>) -> Result<Solid<Bound>, CadError> {
        self.variable_boolean(Boolean::Union, true, a, b, o)
    }

    /// Balanced binary tree of union operations with a chamfer at every join.
    pub fn chamfer_union_all<K: Ex>(&mut self, solids: &[Solid<K>], o: BlendOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let (kind, edge) = Self::blend_edge(true, &o)?;
        Ok(Solid::new(self.boolean_all(Boolean::Union, edge, kind, solids, o.name)?))
    }

    /// Intersection with a constant chamfer.
    pub fn chamfer_intersect<A: Ex, B: Ex>(&mut self, a: Solid<A>, b: Solid<B>, o: BlendOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let (_, edge) = Self::blend_edge(true, &o)?;
        Ok(Solid::new(self.boolean(Boolean::Intersect, edge, a.id, b.id, o.name)?))
    }

    /// Intersection with a selective, spatially varying chamfer.
    pub fn variable_chamfer_intersect<A: Ex, B: Ex>(&mut self, a: Solid<A>, b: Solid<B>, o: VariableBlendOpts<'_>) -> Result<Solid<Bound>, CadError> {
        self.variable_boolean(Boolean::Intersect, true, a, b, o)
    }

    /// Balanced binary tree of intersection operations with a chamfer at every join.
    pub fn chamfer_intersect_all<K: Ex>(&mut self, solids: &[Solid<K>], o: BlendOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let (kind, edge) = Self::blend_edge(true, &o)?;
        Ok(Solid::new(self.boolean_all(Boolean::Intersect, edge, kind, solids, o.name)?))
    }

    /// Difference with a constant chamfer.
    pub fn chamfer_difference<A: Ex, B: Ex>(&mut self, a: Solid<A>, b: Solid<B>, o: BlendOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let (_, edge) = Self::blend_edge(true, &o)?;
        Ok(Solid::new(self.boolean(Boolean::Difference, edge, a.id, b.id, o.name)?))
    }

    /// Difference with a selective, spatially varying chamfer.
    pub fn variable_chamfer_difference<A: Ex, B: Ex>(&mut self, a: Solid<A>, b: Solid<B>, o: VariableBlendOpts<'_>) -> Result<Solid<Bound>, CadError> {
        self.variable_boolean(Boolean::Difference, true, a, b, o)
    }

    // ---- offsets --------------------------------------------------------------------------

    /// A unary node that commutes with placement: built on the unplaced operand, placed above.
    fn hoisted(&mut self, id: NodeId, name: Option<&str>, make: impl FnOnce(&Self, NodeId) -> (Node, Level, Aabb3)) -> Result<NodeId, CadError> {
        self.check(id)?;
        let (p, inner) = self.split(id)?;
        let (node, level, aabb) = make(self, inner);
        let named = if p.is_identity() { name } else { None };
        let id = self.intern(node, level, aabb, named)?;
        self.wrap(id, p, if p.is_identity() { None } else { name })
    }

    fn offset(&mut self, id: NodeId, by: Length, erode: bool, name: Option<&str>) -> Result<NodeId, CadError> {
        let kind = if erode { NodeKind::Erode } else { NodeKind::Grow };
        let r = by.as_nm();
        if r < 0 {
            return Err(CadError::argument(kind, name, "by", Value::Length(by), "zero or more (grow and erode are separate)"));
        }
        if r == 0 {
            self.check(id)?;
            return Ok(id);
        }
        self.hoisted(id, name, |g, inner| {
            let ri = *g.rec(inner);
            // Fold only representable sums. Larger offsets remain separate nodes.
            if erode {
                if let Node::Erode { inner: i, r: r0 } = ri.node {
                    if let Some(sum) = r0.checked_add(r) {
                        return (Node::Erode { inner: i, r: sum }, Level::Inside, ri.aabb);
                    }
                }
                (Node::Erode { inner, r }, Level::Inside, ri.aabb)
            } else {
                if let Node::Grow { inner: i, r: r0 } = ri.node {
                    if let Some(sum) = r0.checked_add(r) {
                        return (Node::Grow { inner: i, r: sum }, Level::Outside, ri.aabb.grow(m(r)));
                    }
                }
                (Node::Grow { inner, r }, Level::Outside, ri.aabb.grow(m(r)))
            }
        })
    }

    /// Grow by `by`: exact outside, from a field exact outside.
    pub fn grow<K: AtLeastOutside>(&mut self, s: Solid<K>, o: OffsetOpts<'_>) -> Result<Solid<Outside>, CadError> {
        Ok(Solid::new(self.offset(s.id, o.by, false, o.name)?))
    }

    /// Erode by `by`: exact inside, from a field exact inside.
    pub fn erode<K: AtLeastInside>(&mut self, s: Solid<K>, o: OffsetOpts<'_>) -> Result<Solid<Inside>, CadError> {
        Ok(Solid::new(self.offset(s.id, o.by, true, o.name)?))
    }

    /// A wall of `thickness` inside the surface of an exact solid: exact outside the wall.
    pub fn shell(&mut self, s: Solid<Exact>, o: ShellOpts<'_>) -> Result<Solid<Outside>, CadError> {
        let t = positive(NodeKind::Shell, o.name, "thickness", o.thickness)?;
        Ok(Solid::new(self.hoisted(s.id, o.name, |g, inner| (Node::Shell { inner, t }, Level::Outside, g.rec(inner).aabb))?))
    }

    /// The exact distance of `s`'s solid: a grid the mesher solves ([`Graph::attach_grid`]).
    pub fn redistance<K: Ex>(&mut self, s: Solid<K>) -> Result<Solid<Exact>, CadError> {
        Ok(Solid::new(self.hoisted(s.id, None, |g, inner| (Node::Redistance { inner }, Level::Exact, g.rec(inner).aabb))?))
    }

    /// Every edge rounded by `radius`: erode, redistance, grow. Compiles once the mesher has
    /// attached the redistance node's grid.
    pub fn round_edges<K: AtLeastInside>(&mut self, s: Solid<K>, o: RoundOpts<'_>) -> Result<Solid<Outside>, CadError> {
        positive(NodeKind::RoundEdges, o.name, "radius", o.radius)?;
        let e = self.erode(s, OffsetOpts { by: o.radius, name: None })?;
        let r = self.redistance(e)?;
        self.grow(r, OffsetOpts { by: o.radius, name: o.name })
    }

    /// Attaches the solved grid of a redistance node.
    pub fn attach_grid(&mut self, s: Solid<Exact>, o: GridOpts<'_>) -> Result<(), CadError> {
        self.check(s.id)?;
        let (_, inner) = self.split(s.id)?;
        let bad = |arg, value, accepted| CadError::argument(NodeKind::Redistance, o.name, arg, value, accepted);
        if !matches!(self.rec(inner).node, Node::Redistance { .. }) {
            return Err(bad("node", Value::Count(u64::from(inner.0)), "a redistance node"));
        }
        let n = o.dims.iter().try_fold(1u64, |n, d| n.checked_mul(u64::from(*d)))
            .ok_or(CadError::Full { what: "grid value", most: u64::from(self.limits.most_grid_values) })?;
        if o.dims.iter().any(|d| *d < 2) || n != wide(o.values.len()) || n > u64::from(self.limits.most_grid_values) {
            return Err(bad("dims", Value::Count(n), "at least 2 a side, as many values as points, within Limits::most_grid_values"));
        }
        let step = positive(NodeKind::Redistance, o.name, "step", o.step)?;
        if o.band.as_nm() < 0 {
            return Err(bad("band", Value::Length(o.band), "zero or more"));
        }
        let origin = o.origin.map(|v| v.as_m());
        if !o.dims.iter().zip(origin).all(|(&d, a)| grid_axis_valid(a, m(step), f64::from(d))) {
            return Err(bad("step", Value::Length(o.step), "distinct representable grid coordinates"));
        }
        if o.values.iter().any(|v| !v.is_finite()) {
            return Err(bad("values", Value::Count(n), "finite values"));
        }
        let start = table_start(self.buffers.grid_values.len(), o.values.len(), "grid value")?;
        with alloc = self.buffers.alloc {
            self.buffers.grids.try_reserve(1)?;
            self.buffers.grid_values.try_extend_from_slice(o.values)?;
        }
        let g = GridRec {
            origin,
            step: m(step),
            dims: o.dims,
            band: o.band.as_m(),
            start,
        };
        let _previous = with alloc = self.buffers.alloc { self.buffers.grids.try_insert(inner, g).map_err(|err| err.why)? };
        Ok(())
    }

    // ---- deformations ---------------------------------------------------------------------

    fn deformed(&mut self, kind: NodeKind, id: NodeId, node: Node, name: Option<&str>, accepted: &'static str) -> Result<NodeId, CadError> {
        self.check(id)?;
        let r = *self.rec(id);
        if !finite(&r.aabb) {
            return Err(CadError::Unbounded { kind, name: name.map(Name::new), what: "the operand" });
        }
        let Some((c, l)) = deform(&node, &r.aabb) else {
            return Err(CadError::argument(kind, name, "operand's extent", Value::Level(r.level), accepted));
        };
        if !crate::placement::fits_grid(l * 1e6) {
            return Err(CadError::argument(kind, name, "operand's extent", Value::Ratio(l), "a representable Lipschitz bound"));
        }
        let node = match node {
            Node::Twist { inner, rate, .. } => Node::Twist { inner, rate, lipschitz_ppm: ppm_up(l) },
            Node::Bend { inner, radius, .. } => Node::Bend { inner, radius, lipschitz_ppm: ppm_up(l) },
            Node::Taper { inner, top_ppm, z0, z1, .. } => Node::Taper { inner, top_ppm, z0, z1, lipschitz_ppm: ppm_up(l) },
            Node::Empty
            | Node::Primitive { .. }
            | Node::Extrude { .. }
            | Node::Revolve { .. }
            | Node::Loft { .. }
            | Node::GuidedLoft { .. }
            | Node::Placed { .. }
            | Node::Scale { .. }
            | Node::Affine { .. }
            | Node::MirrorFold { .. }
            | Node::Repeat { .. }
            | Node::Boolean { .. }
            | Node::VariableBoolean { .. }
            | Node::Grow { .. }
            | Node::Erode { .. }
            | Node::VariableOffset { .. }
            | Node::Shell { .. }
            | Node::Detail { .. }
            | Node::Redistance { .. } => return Err(CadError::argument(kind, name, "node", Value::Level(r.level), accepted)),
        };
        self.intern(node, Level::Bound, c, name)
    }

    /// The `xy` plane turned by `per_metre` per metre of `z` (a bound).
    pub fn twist<K: Ex>(&mut self, s: Solid<K>, o: TwistOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let node = Node::Twist { inner: s.id, rate: o.per_metre.as_microarcsec(), lipschitz_ppm: 0 };
        if o.per_metre.as_microarcsec() == 0 {
            self.check(s.id)?;
            return Ok(Solid::new(s.id));
        }
        Ok(Solid::new(self.deformed(NodeKind::Twist, s.id, node, o.name, "a bounded operand")?))
    }

    /// Bent about the axis parallel to `y` at height `radius` (a bound). The operand's `x`
    /// extent becomes arc length: it must stay within a quarter turn each side, and its `z`
    /// below `radius`.
    pub fn bend<K: Ex>(&mut self, s: Solid<K>, o: BendOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let r = positive(NodeKind::Bend, o.name, "radius", o.radius)?;
        let node = Node::Bend { inner: s.id, radius: r, lipschitz_ppm: 0 };
        Ok(Solid::new(self.deformed(NodeKind::Bend, s.id, node, o.name, "x within a quarter turn of arc each side, z below the radius")?))
    }

    /// `xy` scaled from 1 at the operand's bottom to `top_scale` at its top (a bound).
    pub fn taper<K: Ex>(&mut self, s: Solid<K>, o: TaperOpts<'_>) -> Result<Solid<Bound>, CadError> {
        self.check(s.id)?;
        if !(o.top_scale > 0.0 && o.top_scale < 1e6) {
            return Err(CadError::argument(NodeKind::Taper, o.name, "top_scale", Value::Ratio(o.top_scale), "above zero, below 10^6"));
        }
        let top_ppm = trunc_i64(core::f64::math::round(o.top_scale * 1e6));
        if top_ppm == 1_000_000 {
            return Ok(Solid::new(s.id));
        }
        let b = self.rec(s.id).aabb;
        if !finite(&b) {
            return Err(CadError::Unbounded { kind: NodeKind::Taper, name: o.name.map(Name::new), what: "the operand" });
        }
        let lo = core::f64::math::floor(b.lo.z * 1e9);
        let hi = core::f64::math::ceil(b.hi.z * 1e9);
        if !crate::placement::fits_grid(lo) || !crate::placement::fits_grid(hi) || m(trunc_i64(lo)) >= m(trunc_i64(hi)) {
            return Err(CadError::argument(NodeKind::Taper, o.name, "height", Value::Ratio(b.hi.z - b.lo.z), "distinct representable taper endpoints"));
        }
        let node = Node::Taper { inner: s.id, top_ppm, z0: trunc_i64(lo), z1: trunc_i64(hi), lipschitz_ppm: 0 };
        Ok(Solid::new(self.deformed(NodeKind::Taper, s.id, node, o.name, "a bounded operand")?))
    }

    /// A periodic relief `amplitude sin(kx) sin(ky) sin(kz)`, `k = 2 pi / period`, present at
    /// [`Detail::Full`] only: `(f + A P) / (1 + A k sqrt 3)` (a bound; needs a 1-Lipschitz
    /// operand).
    pub fn detail<K: Lipschitz>(&mut self, s: Solid<K>, o: DetailOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let amp = positive(NodeKind::Detail, o.name, "amplitude", o.amplitude)?;
        let period = positive(NodeKind::Detail, o.name, "period", o.period)?;
        Ok(Solid::new(self.hoisted(s.id, o.name, |g, inner| {
            let r = g.rec(inner);
            (Node::Detail { inner, amp, period }, Level::Bound, r.aabb.grow(m(amp)))
        })?))
    }

    // ---- rail-guided lofts ----------------------------------------------------------------

    /// A rail-guided loft through `o.stations` with smooth C2 cubic spline rails for width
    /// (`side_rail`), height (`ridge_rail`), center (`center_x_rail`, `center_y_rail`), and
    /// station `twist`, plus configurable cross-section blend continuity (`Linear`, `SmoothC1`,
    /// `CurvatureC2`) and optional end-cap rounding (`cap_round`).
    ///
    /// When `side_rail` is provided, its value at `z` sets the loft's outer X half-width
    /// relative to station 0's X half-extent (`sx(z) = side_rail(z) / ref_hx`); similarly
    /// `ridge_rail` sets the outer Y half-height (`sy(z) = ridge_rail(z) / ref_hy`). When a
    /// rail is `None`, the corresponding `GuidedStation` field (`scale[0]`, `scale[1]`,
    /// `center[0]`, `center[1]`, `twist`) is interpolated across stations by a C2 natural
    /// cubic spline.
    pub fn guided_loft(&mut self, o: GuidedLoftOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let kind = NodeKind::GuidedLoft;
        let st = o.stations;
        let alloc = self.buffers.alloc;
        let most_stations = self.limits.most_stations;
        let bad = |arg, value, accepted| CadError::argument(kind, o.name, arg, value, accepted);
        let (first, last) = match st {
            [first, .., last] if wide(st.len()) <= u64::from(most_stations) => (first, last),
            [..] => return Err(bad("stations", Value::Count(wide(st.len())), "2 to Limits::most_stations")),
        };
        let mut previous = None;
        for s in st {
            self.checked_profile(s.profile.id)?;
            let [sx, sy] = s.scale;
            if !(sx > 0.0 && sx.is_finite()) {
                return Err(bad("station scale x", Value::Ratio(sx), "a finite scale above zero"));
            }
            if !(sy > 0.0 && sy.is_finite()) {
                return Err(bad("station scale y", Value::Ratio(sy), "a finite scale above zero"));
            }
            if previous.is_some_and(|z| s.z.as_m() <= z) {
                return Err(bad("station height", Value::Length(s.z), "heights strictly increasing"));
            }
            previous = Some(s.z.as_m());
        }
        let z0_nm = first.z.as_nm();
        let zn_nm = last.z.as_nm();
        let cap_nm = o.cap_round.as_nm();
        if cap_nm < 0 || 2 * i128::from(cap_nm) > i128::from(zn_nm) - i128::from(z0_nm) {
            return Err(bad("cap_round", Value::Length(o.cap_round), "from zero to half the loft height"));
        }

        let stations_start = table_start(self.buffers.stations.len(), st.len(), "loft station")?;
        with alloc = self.buffers.alloc { self.buffers.stations.try_reserve(st.len())? };
        let idx = table_start(self.buffers.guided_lofts.len(), 1, "guided loft")?;
        let [x0, y0, x1, y1] = self.profile_rec(first.profile.id).bounds;
        let ref_hx = 0.5 * (x1 - x0);
        let ref_hy = 0.5 * (y1 - y0);
        if o.side_rail.is_some() && !(ref_hx > 0.0) {
            return Err(bad("side_rail", Value::Ratio(ref_hx), "station 0 with positive X half-extent"));
        }
        if o.ridge_rail.is_some() && !(ref_hy > 0.0) {
            return Err(bad("ridge_rail", Value::Ratio(ref_hy), "station 0 with positive Y half-extent"));
        }

        with alloc = self.buffers.alloc { self.buffers.guided_lofts.try_reserve(1)? };
        let spans_start = self.buffers.spline_spans.len();
        let build_rail = |rail: GuideRail<'_>,
                          arg: &'static str,
                          require_positive: bool,
                          inv_scale: f64,
                          default_val: f64,
                          out: &mut Vec<SplineSpan>|
         -> Result<(u32, u32), CadError> {
            let pts = rail.points;
            if pts.len() < 2 || wide(pts.len()) > u64::from(most_stations) {
                return Err(bad(arg, Value::Count(wide(pts.len())), "2 to Limits::most_stations rail points"));
            }
            let mut zs = with alloc = alloc { crate::work_vec::<i64>(pts.len())? };
            let mut ys = with alloc = alloc { crate::work_vec::<f64>(pts.len())? };
            let mut ts = with alloc = alloc { crate::work_vec::<Option<f64>>(pts.len())? };
            for pt in pts {
                let zn = pt.z.as_nm();
                if zs.last().is_some_and(|&prev| m(zn) <= m(prev)) {
                    return Err(bad(arg, Value::Length(pt.z), "rail heights strictly increasing"));
                }
                if require_positive && pt.value.as_nm() <= 0 {
                    return Err(bad(arg, Value::Length(pt.value), "rail values above zero"));
                }
                if let Some(tg) = pt.tangent {
                    if !tg.is_finite() {
                        return Err(bad(arg, Value::Ratio(tg), "finite rail tangents"));
                    }
                }
                with alloc = alloc { zs.try_push(zn).map_err(|err| err.why)? };
                with alloc = alloc { ys.try_push(pt.value.as_m() * inv_scale).map_err(|err| err.why)? };
                with alloc = alloc { ts.try_push(pt.tangent.map(|tg| tg * inv_scale)).map_err(|err| err.why)? };
            }
            with alloc = alloc { solve_cubic_spline(&zs, &ys, &ts, default_val, out, kind, o.name, arg) }
        };

        let build_station_spline = |extract: fn(&GuidedStation) -> f64,
                                    arg: &'static str,
                                    default_val: f64,
                                    out: &mut Vec<SplineSpan>|
         -> Result<(u32, u32), CadError> {
            let mut zs = with alloc = alloc { crate::work_vec::<i64>(st.len())? };
            let mut ys = with alloc = alloc { crate::work_vec::<f64>(st.len())? };
            let mut ts = with alloc = alloc { crate::work_vec::<Option<f64>>(st.len())? };
            for s in st {
                with alloc = alloc { zs.try_push(s.z.as_nm()).map_err(|err| err.why)? };
                with alloc = alloc { ys.try_push(extract(s)).map_err(|err| err.why)? };
                with alloc = alloc { ts.try_push(None).map_err(|err| err.why)? };
            }
            with alloc = alloc { solve_cubic_spline(&zs, &ys, &ts, default_val, out, kind, o.name, arg) }
        };

        let splines_res: Result<[(u32, u32); 5], CadError> = (|| {
            let sx = match o.side_rail {
                Some(r) => build_rail(r, "side_rail", true, 1.0 / ref_hx, 1.0, &mut self.buffers.spline_spans)?,
                None => build_station_spline(|s| { let [x, _] = s.scale; x }, "station scale x", 1.0, &mut self.buffers.spline_spans)?,
            };
            let sy = match o.ridge_rail {
                Some(r) => build_rail(r, "ridge_rail", true, 1.0 / ref_hy, 1.0, &mut self.buffers.spline_spans)?,
                None => build_station_spline(|s| { let [_, y] = s.scale; y }, "station scale y", 1.0, &mut self.buffers.spline_spans)?,
            };
            let cx = match o.center_x_rail {
                Some(r) => build_rail(r, "center_x_rail", false, 1.0, 0.0, &mut self.buffers.spline_spans)?,
                None => build_station_spline(|s| { let [x, _] = s.center; x.as_m() }, "station center x", 0.0, &mut self.buffers.spline_spans)?,
            };
            let cy = match o.center_y_rail {
                Some(r) => build_rail(r, "center_y_rail", false, 1.0, 0.0, &mut self.buffers.spline_spans)?,
                None => build_station_spline(|s| { let [_, y] = s.center; y.as_m() }, "station center y", 0.0, &mut self.buffers.spline_spans)?,
            };
            let tw = build_station_spline(|s| s.twist.as_radians(), "station twist", 0.0, &mut self.buffers.spline_spans)?;
            Ok([sx, sy, cx, cy, tw])
        })();

        let splines = match splines_res {
            Ok(sp) => sp,
            Err(e) => {
                self.buffers.spline_spans.truncate(spans_start);
                return Err(e);
            }
        };

        let z0 = m(z0_nm);
        let zn = m(zn_nm);
        let [sx, sy, cx, cy, twist] = splines.map(|range| self.spline_slice(range));
        let (sx_min, sx_max, sx_dmax) = spline_range_on(sx, 1.0, z0, zn);
        let (sy_min, sy_max, sy_dmax) = spline_range_on(sy, 1.0, z0, zn);
        let (cx_min, cx_max, cx_dmax) = spline_range_on(cx, 0.0, z0, zn);
        let (cy_min, cy_max, cy_dmax) = spline_range_on(cy, 0.0, z0, zn);
        let (_, _, tw_dmax) = spline_range_on(twist, 0.0, z0, zn);

        if !(sx_min > 1e-9 && crate::placement::fits_grid(sx_min * 1e12) && sx_max.is_finite()) {
            self.buffers.spline_spans.truncate(spans_start);
            return Err(bad("side_rail", Value::Ratio(sx_min), "strictly positive X scale across the loft"));
        }
        if !(sy_min > 1e-9 && crate::placement::fits_grid(sy_min * 1e12) && sy_max.is_finite()) {
            self.buffers.spline_spans.truncate(spans_start);
            return Err(bad("ridge_rail", Value::Ratio(sy_min), "strictly positive Y scale across the loft"));
        }

        // Tight conservative AABB across all station spans from exact cubic extrema.
        let mut aabb = Aabb3::EMPTY;
        let mut k_blend: f64 = 0.0;
        let mut r_prof_max: f64 = 0.0;
        let w_slope = o.continuity.max_slope();
        for s in st {
            let [x0, y0, x1, y1] = self.profile_rec(s.profile.id).bounds;
            let px = x0.abs().max(x1.abs());
            let py = y0.abs().max(y1.abs());
            r_prof_max = r_prof_max.max(blaze_math::hypot(px, py));
        }
        for (a, b) in st.iter().zip(st.iter().skip(1)) {
            let za_nm = a.z.as_nm();
            let zb_nm = b.z.as_nm();
            let (za, zb) = (m(za_nm), m(zb_nm));
            let [ax0, ay0, ax1, ay1] = self.profile_rec(a.profile.id).bounds;
            let [bx0, by0, bx1, by1] = self.profile_rec(b.profile.id).bounds;
            let (px0, py0) = (ax0.min(bx0), ay0.min(by0));
            let (px1, py1) = (ax1.max(bx1), ay1.max(by1));
            let diam = blaze_math::hypot(px1 - px0, py1 - py0);
            k_blend = k_blend.max(w_slope * diam / delta_m(zb_nm, za_nm));

            let (sxa, sxb, _) = spline_range_on(sx, 1.0, za, zb);
            let (sya, syb, _) = spline_range_on(sy, 1.0, za, zb);
            let (cxa, cxb, _) = spline_range_on(cx, 0.0, za, zb);
            let (cya, cyb, _) = spline_range_on(cy, 0.0, za, zb);
            let (ta, tb, _) = spline_range_on(twist, 0.0, za, zb);

            let lx0 = (px0 * sxa).min(px0 * sxb);
            let lx1 = (px1 * sxa).max(px1 * sxb);
            let ly0 = (py0 * sya).min(py0 * syb);
            let ly1 = (py1 * sya).max(py1 * syb);
            let (rx0, ry0, rx1, ry1) = if ta == 0.0 && tb == 0.0 {
                (lx0, ly0, lx1, ly1)
            } else if (tb - ta).abs() <= 1e-12 {
                let (sn, cs) = blaze_math::sin_cos(ta);
                let mut xlo = f64::INFINITY;
                let mut ylo = f64::INFINITY;
                let mut xhi = f64::NEG_INFINITY;
                let mut yhi = f64::NEG_INFINITY;
                for x in [lx0, lx1] {
                    for y in [ly0, ly1] {
                        let rx = x * cs - y * sn;
                        let ry = x * sn + y * cs;
                        xlo = xlo.min(rx);
                        xhi = xhi.max(rx);
                        ylo = ylo.min(ry);
                        yhi = yhi.max(ry);
                    }
                }
                (xlo, ylo, xhi, yhi)
            } else {
                let mx = lx0.abs().max(lx1.abs());
                let my = ly0.abs().max(ly1.abs());
                let rho = blaze_math::hypot(mx, my);
                (-rho, -rho, rho, rho)
            };
            let span_box = Aabb3::new(Vec3::new(rx0 + cxa, ry0 + cya, za), Vec3::new(rx1 + cxb, ry1 + cyb, zb));
            aabb = aabb.union(&span_box);
        }

        // Sound analytical Lipschitz bound on `cg = aabb.grow(margin_of(&aabb))`.
        let guarded = sx_dmax > 0.0 || sy_dmax > 0.0 || cx_dmax > 0.0 || cy_dmax > 0.0 || tw_dmax > 0.0;
        let m_min = sx_min.min(sy_min);
        let m_max = sx_max.min(sy_max);
        let m_dmax = sx_dmax.max(sy_dmax);
        let c_dmax = blaze_math::hypot(cx_dmax, cy_dmax);
        let cg = aabb.grow(margin_of(&aabb));
        let dx_max = (cg.lo.x - cx_max).abs().max((cg.hi.x - cx_min).abs());
        let dy_max = (cg.lo.y - cy_max).abs().max((cg.hi.y - cy_min).abs());
        let r_max = blaze_math::hypot(dx_max, dy_max);
        let d_max = r_max / m_min + r_prof_max;
        let scale_rel = (sx_dmax / sx_min).max(sy_dmax / sy_min);
        let k_z = m_dmax * d_max + c_dmax + (tw_dmax + scale_rel) * r_max + m_max * k_blend;
        let lip = blaze_math::sqrt(1.0 + k_z * k_z);
        if !(lip.is_finite() && lip < 1e12) {
            self.buffers.spline_spans.truncate(spans_start);
            return Err(bad("stations", Value::Ratio(lip), "a finite Lipschitz bound"));
        }

        let s_min_pp12 = [
            trunc_i64(core::f64::math::floor(sx_min * 1e12)).max(1),
            trunc_i64(core::f64::math::floor(sy_min * 1e12)).max(1),
        ];

        for s in st {
            with alloc = self.buffers.alloc { self.buffers.stations.try_push((s.z.as_nm(), s.profile.id)).map_err(|err| err.why)? };
        }
        let record = GuidedLoftRec {
            stations_start,
            stations_len: table_start(st.len(), 0, "loft station")?,
            splines,
            s_min_pp12,
            continuity: o.continuity,
            cap_round: cap_nm,
            lipschitz_ppm: ppm_up(lip),
            guarded,
        };
        with alloc = self.buffers.alloc { self.buffers.guided_lofts.try_push(record).map_err(|err| err.why)? };
        let before = self.buffers.nodes.len();
        let id = self.intern(Node::GuidedLoft { idx }, Level::Bound, aabb, o.name);
        if self.buffers.nodes.len() == before {
            self.buffers.stations.truncate(crate::idx(stations_start));
            self.buffers.spline_spans.truncate(spans_start);
            self.buffers.guided_lofts.truncate(crate::idx(idx));
        }
        Ok(Solid::new(id?))
    }

    // ---- selective, variable-radius blends & offsets --------------------------------------

    fn build_var_field(
        &mut self,
        kind: NodeKind,
        name: Option<&str>,
        profile: RadiusProfile<'_>,
        select: EdgeSelect,
    ) -> Result<(u32, i64, usize), CadError> {
        let bad = |arg, value, accepted| CadError::argument(kind, name, arg, value, accepted);
        let idx = table_start(self.buffers.var_fields.len(), 1, "variable field")?;
        with alloc = self.buffers.alloc { self.buffers.var_fields.try_reserve(1)? };
        let stops_start = self.buffers.radius_stops.len();
        let (canon_prof, r_max_nm, l_prof) = match profile {
            RadiusProfile::Constant(r) => {
                let r_nm = r.as_nm();
                if r_nm < 0 {
                    return Err(bad("profile radius", Value::Length(r), "zero or more"));
                }
                (CanonProfile::Constant { r_nm }, r_nm, 0.0)
            }
            RadiusProfile::Linear { from, to, r0, r1 } => {
                let (r0_nm, r1_nm) = (r0.as_nm(), r1.as_nm());
                if r0_nm < 0 {
                    return Err(bad("r0", Value::Length(r0), "zero or more"));
                }
                if r1_nm < 0 {
                    return Err(bad("r1", Value::Length(r1), "zero or more"));
                }
                let from_nm = from.map(|v| v.as_nm());
                let to_nm = to.map(|v| v.as_nm());
                let [x0, y0, z0] = from_nm;
                let [x1, y1, z1] = to_nm;
                let dx = delta_m(x1, x0);
                let dy = delta_m(y1, y0);
                let dz = delta_m(z1, z0);
                let len = blaze_math::sqrt(dx * dx + dy * dy + dz * dz);
                if !(len > 0.0 && len.is_finite()) {
                    return Err(bad("to", Value::Length(Length::ZERO), "`from` and `to` must differ"));
                }
                let l_p = (m(r1_nm) - m(r0_nm)).abs() / len;
                (CanonProfile::Linear { from_nm, to_nm, r0_nm, r1_nm }, r0_nm.max(r1_nm), l_p)
            }
            RadiusProfile::Curve { origin, axis, stops } => {
                if let Some(&invalid) = axis.iter().find(|v| !v.is_finite()) {
                    return Err(bad("axis", Value::Ratio(invalid), "a finite non-zero axis"));
                }
                let [x, y, z] = axis;
                let alen = blaze_math::sqrt(x * x + y * y + z * z);
                if !(alen > 0.0 && alen.is_finite()) {
                    return Err(bad("axis", Value::Ratio(alen), "a non-zero axis"));
                }
                let axis_pp12 = axis.map(|v| trunc_i64(core::f64::math::round((v / alen) * 1e12)));
                if stops.len() < 2 || wide(stops.len()) > u64::from(self.limits.most_stations) {
                    return Err(bad("stops", Value::Count(wide(stops.len())), "2 to Limits::most_stations"));
                }
                let start = table_start(stops_start, stops.len(), "radius stop")?;
                with alloc = self.buffers.alloc { self.buffers.radius_stops.try_reserve(stops.len())? };
                let len = table_start(stops.len(), 0, "radius stop")?;
                let mut r_max_nm = 0i64;
                let mut l_p = 0.0f64;
                let origin_nm = origin.map(|v| v.as_nm());
                for (i, s) in stops.iter().enumerate() {
                    let at_nm = s.at.as_nm();
                    let r_nm = s.radius.as_nm();
                    if r_nm < 0 {
                        self.buffers.radius_stops.truncate(stops_start);
                        return Err(bad("stop radius", Value::Length(s.radius), "zero or more"));
                    }
                    if let Some(prev) = i.checked_sub(1).and_then(|j| stops.get(j)) {
                        let gap = delta_m(at_nm, prev.at.as_nm());
                        if gap <= 0.0 || m(at_nm) <= m(prev.at.as_nm()) {
                            self.buffers.radius_stops.truncate(stops_start);
                            return Err(bad("stop position", Value::Length(s.at), "strictly increasing stop positions"));
                        }
                        l_p = l_p.max(1.5 * (m(r_nm) - m(prev.radius.as_nm())).abs() / gap);
                    }
                    r_max_nm = r_max_nm.max(r_nm);
                    with alloc = self.buffers.alloc { self.buffers.radius_stops.try_push((at_nm, r_nm)).map_err(|err| err.why)? };
                }
                (
                    CanonProfile::Curve { origin_nm, axis_pp12, start, len },
                    r_max_nm,
                    l_p,
                )
            }
        };

        const MIN_FADE_NM: i64 = 1_000;
        let check_fade = |fade: Length| -> Result<i64, CadError> {
            let f = fade.as_nm();
            if f < MIN_FADE_NM {
                Err(bad("fade", Value::Length(fade), "at least 1000 nm (1 micrometre)"))
            } else {
                Ok(f)
            }
        };

        let select_res: Result<(CanonSelect, f64), CadError> = match select {
            EdgeSelect::All => Ok((CanonSelect::All, 0.0)),
            EdgeSelect::Box { lo, hi, fade } => {
                let lo_nm = lo.map(|v| v.as_nm());
                let hi_nm = hi.map(|v| v.as_nm());
                for (low, high) in lo.into_iter().zip(hi_nm) {
                    if low.as_nm() > high {
                        self.buffers.radius_stops.truncate(stops_start);
                        return Err(bad("select box", Value::Length(low), "lo <= hi on every axis"));
                    }
                }
                match check_fade(fade) {
                    Ok(fade_nm) => Ok((CanonSelect::Box { lo_nm, hi_nm, fade_nm }, 1.5 / m(fade_nm))),
                    Err(e) => Err(e),
                }
            }
            EdgeSelect::Ball { center, radius, fade } => match positive(kind, name, "select radius", radius) {
                Ok(radius_nm) => match check_fade(fade) {
                    Ok(fade_nm) => {
                        let center_nm = center.map(|v| v.as_nm());
                        Ok((CanonSelect::Ball { center_nm, radius_nm, fade_nm }, 1.5 / m(fade_nm)))
                    }
                    Err(e) => Err(e),
                },
                Err(e) => Err(e),
            },
            EdgeSelect::Capsule { a, b, radius, fade } => {
                let radius_nm = radius.as_nm();
                if radius_nm < 0 {
                    self.buffers.radius_stops.truncate(stops_start);
                    return Err(bad("select radius", Value::Length(radius), "zero or more"));
                }
                match check_fade(fade) {
                    Ok(fade_nm) => {
                        let a_nm = a.map(|v| v.as_nm());
                        let b_nm = b.map(|v| v.as_nm());
                        Ok((CanonSelect::Capsule { a_nm, b_nm, radius_nm, fade_nm }, 1.5 / m(fade_nm)))
                    }
                    Err(e) => Err(e),
                }
            }
        };

        let (canon_sel, l_mask) = match select_res {
            Ok(v) => v,
            Err(e) => {
                self.buffers.radius_stops.truncate(stops_start);
                return Err(e);
            }
        };

        let l_r = l_prof + m(r_max_nm) * l_mask;
        if !(l_r.is_finite() && l_r < 1e12) {
            self.buffers.radius_stops.truncate(stops_start);
            return Err(bad("profile", Value::Ratio(l_r), "a finite radius gradient"));
        }
        let record = VarFieldRec {
            profile: canon_prof,
            select: canon_sel,
            r_max_nm,
            l_r_ppm: ppm_up(l_r),
        };
        with alloc = self.buffers.alloc { self.buffers.var_fields.try_push(record).map_err(|err| err.why)? };
        Ok((idx, r_max_nm, stops_start))
    }

    fn variable_boolean<A: Ex, B: Ex>(
        &mut self,
        op: Boolean,
        chamfer: bool,
        a: Solid<A>,
        b: Solid<B>,
        o: VariableBlendOpts<'_>,
    ) -> Result<Solid<Bound>, CadError> {
        self.check(a.id)?;
        self.check(b.id)?;
        let kind = if chamfer { NodeKind::VariableChamferBoolean } else { NodeKind::VariableSmoothBoolean };
        let (field, r_max_nm, stops_start) = self.build_var_field(kind, o.name, o.profile, o.select)?;
        let (mut a_id, mut b_id) = (a.id, b.id);
        let (ea, eb) = (matches!(self.rec(a_id).node, Node::Empty), matches!(self.rec(b_id).node, Node::Empty));
        let trivial = match op {
            Boolean::Union if ea => Some(b_id),
            Boolean::Union if eb => Some(a_id),
            Boolean::Intersect if ea || eb => Some(if ea { a_id } else { b_id }),
            Boolean::Difference if ea || eb => Some(a_id),
            Boolean::Union | Boolean::Intersect | Boolean::Difference => None,
        };
        if let Some(id) = trivial {
            self.buffers.var_fields.truncate(crate::idx(field));
            self.buffers.radius_stops.truncate(stops_start);
            return Ok(Solid::new(id));
        }
        if op.commutes() && !self.plant.has(CadPlant::OperandsUnordered) && self.rec(b_id).full < self.rec(a_id).full {
            core::mem::swap(&mut a_id, &mut b_id);
        }
        let (ra, rb) = (*self.rec(a_id), *self.rec(b_id));
        let grow = if chamfer { m(r_max_nm) } else { m(r_max_nm) * 0.25 };
        let aabb = match op {
            Boolean::Union => ra.aabb.union(&rb.aabb).grow(grow),
            Boolean::Intersect => ra.aabb.intersect(&rb.aabb),
            Boolean::Difference => ra.aabb,
        };
        let before = self.buffers.nodes.len();
        let id = self.intern(Node::VariableBoolean { op, chamfer, a: a_id, b: b_id, field }, Level::Bound, aabb, o.name);
        if self.buffers.nodes.len() == before {
            self.buffers.var_fields.truncate(crate::idx(field));
            self.buffers.radius_stops.truncate(stops_start);
        }
        Ok(Solid::new(id?))
    }

    fn variable_offset<K: Ex>(&mut self, s: Solid<K>, erode: bool, o: VariableOffsetOpts<'_>) -> Result<Solid<Bound>, CadError> {
        self.check(s.id)?;
        let kind = if erode { NodeKind::VariableErode } else { NodeKind::VariableGrow };
        let (field, r_max_nm, stops_start) = self.build_var_field(kind, o.name, o.profile, o.select)?;
        if matches!(self.rec(s.id).node, Node::Empty) {
            self.buffers.var_fields.truncate(crate::idx(field));
            self.buffers.radius_stops.truncate(stops_start);
            return Ok(Solid::new(s.id));
        }
        let r = *self.rec(s.id);
        let aabb = if erode { r.aabb } else { r.aabb.grow(m(r_max_nm)) };
        let before = self.buffers.nodes.len();
        let id = self.intern(Node::VariableOffset { inner: s.id, erode, field }, Level::Bound, aabb, o.name);
        if self.buffers.nodes.len() == before {
            self.buffers.var_fields.truncate(crate::idx(field));
            self.buffers.radius_stops.truncate(stops_start);
        }
        Ok(Solid::new(id?))
    }

    /// Selective, spatially varying inward offset: `(inner(p) + r(p)) / (1 + L_r)` where
    /// `r(p) = profile(p) * mask(p)`.
    pub fn variable_erode<K: Ex>(&mut self, s: Solid<K>, o: VariableOffsetOpts<'_>) -> Result<Solid<Bound>, CadError> {
        self.variable_offset(s, true, o)
    }

    /// Selective, spatially varying outward offset: `(inner(p) - r(p)) / (1 + L_r)` where
    /// `r(p) = profile(p) * mask(p)`.
    pub fn variable_grow<K: Ex>(&mut self, s: Solid<K>, o: VariableOffsetOpts<'_>) -> Result<Solid<Bound>, CadError> {
        self.variable_offset(s, false, o)
    }

    // ---- surface curve frame sweep --------------------------------------------------------

    fn sweep_section_profile(&mut self, section: SweepCrossSection, w_nm: i64, d_nm: i64) -> Result<Prof<Exact>, CadError> {
        match section {
            SweepCrossSection::Circular => {
                if w_nm == d_nm {
                    self.profile(ProfileOpts { profile: Profile::Circle { radius: Length::nm((w_nm / 2).max(1)) }, name: None })
                } else {
                    self.profile(ProfileOpts {
                        profile: Profile::RoundedRect {
                            width: Length::nm(w_nm),
                            height: Length::nm(d_nm),
                            radius: Length::nm(w_nm.min(d_nm) / 2),
                        },
                        name: None,
                    })
                }
            }
            SweepCrossSection::Channel => {
                let r = w_nm.min(d_nm) / 4;
                self.profile(ProfileOpts {
                    profile: Profile::RoundedRect { width: Length::nm(w_nm), height: Length::nm(d_nm), radius: Length::nm(r) },
                    name: None,
                })
            }
            SweepCrossSection::Rectangular { round } => {
                let r = round.as_nm();
                if r == 0 {
                    self.profile(ProfileOpts {
                        profile: Profile::Rect { width: Length::nm(w_nm), height: Length::nm(d_nm) },
                        name: None,
                    })
                } else {
                    self.profile(ProfileOpts {
                        profile: Profile::RoundedRect { width: Length::nm(w_nm), height: Length::nm(d_nm), radius: round },
                        name: None,
                    })
                }
            }
            SweepCrossSection::VGroove => {
                let hw = w_nm / 2;
                let hd = d_nm / 2;
                let pts: [Point2; 3] = [
                    [Length::ZERO, Length::nm(-hd)],
                    [Length::nm(hw), Length::nm(hd)],
                    [Length::nm(-hw), Length::nm(hd)],
                ];
                self.profile(ProfileOpts { profile: Profile::Polygon { points: &pts }, name: None })
            }
            SweepCrossSection::HalfRound => {
                let hw = 0.5 * m(w_nm);
                let dm = m(d_nm);
                let mut pts: [Point2; 13] = [[Length::ZERO; 2]; 13];
                for (k, slot) in pts.iter_mut().enumerate() {
                    let th = core::f64::consts::PI * crate::u64_f64(wide(k)) / 12.0;
                    let (s, c) = blaze_math::sin_cos(th);
                    *slot = [
                        Length::nm(snap_nm(hw * c)),
                        Length::nm(snap_nm(-0.5 * dm + dm * s)),
                    ];
                }
                self.profile(ProfileOpts { profile: Profile::Polygon { points: &pts }, name: None })
            }
        }
    }

    /// Sweeps a variable-size cross-section along an oriented 3-D surface curve (`frames`),
    /// orienting each segment along `(binormal = normal x tangent, normal, tangent)`, linearly
    /// interpolating `width` and `depth` between consecutive frames, and joining segments in a
    /// balanced union (or smooth union when `smooth_join > 0`).
    pub fn sweep_frames(&mut self, o: SweepFramesOpts<'_>) -> Result<Solid<Bound>, CadError> {
        let kind = NodeKind::SweepFrames;
        let frames = o.frames;
        let bad = |arg, value, accepted| CadError::argument(kind, o.name, arg, value, accepted);
        let min_frames = if o.closed { 3usize } else { 2usize };
        if frames.len() < min_frames || wide(frames.len()) > u64::from(self.limits.most_copies) {
            return Err(bad(
                "frames",
                Value::Count(wide(frames.len())),
                if o.closed { "3 to Limits::most_copies for a closed sweep" } else { "2 to Limits::most_copies" },
            ));
        }
        let join_nm = o.smooth_join.as_nm();
        if join_nm < 0 {
            return Err(bad("smooth_join", Value::Length(o.smooth_join), "zero or more"));
        }
        if let SweepCrossSection::Rectangular { round } = o.section {
            if round.as_nm() < 0 {
                return Err(bad("round", Value::Length(round), "zero or more"));
            }
        }
        for (i, fr) in frames.iter().enumerate() {
            let w_nm = positive(kind, o.name, "width", fr.width)?;
            let d_nm = positive(kind, o.name, "depth", fr.depth)?;
            if let SweepCrossSection::Rectangular { round } = o.section {
                if round.as_nm() > w_nm.min(d_nm) / 2 {
                    return Err(bad("round", Value::Length(round), "at most half of min(width, depth) at every frame"));
                }
            }
            if !fr.tangent.iter().all(|v| v.is_finite()) {
                return Err(bad("tangent", Value::Count(wide(i)), "a finite non-zero tangent"));
            }
            if !fr.normal.iter().all(|v| v.is_finite()) {
                return Err(bad("normal", Value::Count(wide(i)), "a finite non-zero normal"));
            }
            let tv = Vec3::from_array(fr.tangent);
            let nv = Vec3::from_array(fr.normal);
            let Some(tn) = tv.normalized() else {
                return Err(bad("tangent", Value::Count(wide(i)), "a non-zero tangent"));
            };
            let Some(nn) = nv.normalized() else {
                return Err(bad("normal", Value::Count(wide(i)), "a non-zero normal"));
            };
            if nn.cross(tn).length() <= 1e-9 {
                return Err(bad("normal", Value::Count(wide(i)), "normal not parallel to tangent"));
            }
        }

        let n = frames.len();
        let seg_count = if o.closed { n } else { n - 1 };
        let mut layer = with alloc = self.buffers.alloc { crate::work_vec::<NodeId>(seg_count)? };
        let pt_v = |[x, y, z]: [Length; 3]| Vec3::new(x.as_m(), y.as_m(), z.as_m());

        let following = frames.iter().skip(1).chain(frames.first());
        for (i, (f0, f1)) in frames.iter().zip(following).take(seg_count).enumerate() {
            let (a, b) = (pt_v(f0.point), pt_v(f1.point));
            let d = b - a;
            let seg_len = d.length();
            let Some(z_axis) = d.normalized() else {
                return Err(bad("frames", Value::Count(wide(i)), "consecutive frame points apart"));
            };
            if seg_len * 1e9 >= i64_f64(i64::MAX) {
                return Err(bad("frames", Value::Count(wide(i)), "a segment fitting in a Length"));
            }
            let l_nm = snap_nm(seg_len);
            if l_nm <= 0 {
                return Err(bad("frames", Value::Count(wide(i)), "consecutive frame points at least 1 nm apart"));
            }
            let frame_error = || bad("normal", Value::Count(wide(i)), "a normal defining a transverse segment axis");
            let n0 = Vec3::from_array(f0.normal).normalized().ok_or_else(frame_error)?;
            let n1 = Vec3::from_array(f1.normal).normalized().ok_or_else(frame_error)?;
            let sum = n0 + n1;
            let y_raw = sum - z_axis * sum.dot(z_axis);
            let y_axis = y_raw
                .normalized()
                .or_else(|| (n0 - z_axis * n0.dot(z_axis)).normalized())
                .ok_or_else(frame_error)?;
            let x_axis = y_axis.cross(z_axis).normalized().ok_or_else(frame_error)?;

            let (w0, d0) = (f0.width.as_nm(), f0.depth.as_nm());
            let (w1, d1) = (f1.width.as_nm(), f1.depth.as_nm());
            let p0 = self.sweep_section_profile(o.section, w0, d0)?;
            let p1 = self.sweep_section_profile(o.section, w1, d1)?;

            let ext0_nm = if o.closed || i > 0 { snap_nm(0.15 * m(w0.min(d0))) } else { 0 };
            let ext1_nm = if o.closed || i + 1 < seg_count { snap_nm(0.15 * m(w1.min(d1))) } else { 0 };

            let Some(end_nm) = l_nm.checked_add(ext1_nm) else {
                return Err(bad("frames", Value::Count(wide(i)), "an extended segment end fitting in a Length"));
            };
            let seg = if p0.id() == p1.id() {
                let Some(total_nm) = end_nm.checked_add(ext0_nm) else {
                    return Err(bad("frames", Value::Count(wide(i)), "an extended segment fitting in a Length"));
                };
                let piece = self.extrude(p0, ExtrudeOpts { height: Length::nm(total_nm.max(2)), name: None })?;
                let center = a + z_axis * (0.5 * m(end_nm - ext0_nm));
                if !center.to_array().iter().all(|v| crate::placement::fits_grid(*v * 1e9)) {
                    return Err(bad("frames", Value::Count(wide(i)), "a representable segment center"));
                }
                let frame = Placement::from_axes(x_axis, y_axis, z_axis, center);
                self.wrap(piece.id, frame, None)?
            } else {
                let st_buf = [
                    Station { z: Length::nm(-ext0_nm), profile: p0 },
                    Station { z: Length::ZERO, profile: p0 },
                    Station { z: Length::nm(l_nm), profile: p1 },
                    Station { z: Length::nm(end_nm), profile: p1 },
                ];
                let start = usize::from(ext0_nm == 0);
                let end = 3 + usize::from(ext1_nm > 0);
                let stations = st_buf.get(start..end).ok_or(CadError::Full { what: "sweep station", most: 4 })?;
                let piece = self.loft(LoftOpts { stations, name: None })?;
                let frame = Placement::from_axes(x_axis, y_axis, z_axis, a);
                self.wrap(piece.id, frame, None)?
            };
            with alloc = self.buffers.alloc { layer.try_push(seg).map_err(|err| err.why)? };
        }

        let edge = if join_nm > 0 { Edge::Round { r: join_nm } } else { Edge::Sharp };
        let id = self.balanced_boolean(Boolean::Union, edge, &mut layer, o.name)?;
        Ok(Solid::new(id))
    }
}

// ---- cubic spline solver & exact cubic range analysis -----------------------------------------

fn quant_pp12(v: f64, kind: NodeKind, name: Option<&str>, arg: &'static str) -> Result<i64, CadError> {
    if !(v.is_finite() && v.abs() < 4e6) {
        return Err(CadError::argument(kind, name, arg, Value::Ratio(v), "a finite value within +-4e6"));
    }
    Ok(trunc_i64(core::f64::math::round(v * 1e12)))
}

/// Solves a C2 natural / clamped / mixed-tangent cubic spline through `(zs_nm[i], ys[i])` with
/// optional slopes `tangents[i] = dy/dz` using the exact O(n) Thomas tridiagonal solver,
/// quantizes each span to `10^-12` integer coefficients with exact C0 endpoint continuity, and
/// appends spans to `out`. Returns `(start, 0)` when the curve is identically `default_val`.
fn solve_cubic_spline(
    zs_nm: &[i64],
    ys: &[f64],
    tangents: &[Option<f64>],
    default_val: f64,
    out: &mut Vec<SplineSpan>,
    kind: NodeKind,
    name: Option<&str>,
    arg: &'static str,
) -> Result<(u32, u32), CadError> using alloc: Alloc<'_> {
    let n = zs_nm.len();
    let malformed = || CadError::argument(kind, name, arg, Value::Count(wide(n)), "at least two matching spline samples");
    let [first, .., last] = zs_nm else { return Err(malformed()) };
    if n != ys.len() || n != tangents.len() {
        return Err(malformed());
    }
    let start = table_start(out.len(), n - 1, "spline span")?;
    let def_q = quant_pp12(default_val, kind, name, arg)?;
    let y0_q = quant_pp12(*ys.first().ok_or_else(malformed)?, kind, name, arg)?;
    let mut all_const = true;
    for (&y, &t) in ys.iter().zip(tangents.iter()) {
        let yq = quant_pp12(y, kind, name, arg)?;
        if yq != y0_q {
            all_const = false;
            break;
        }
        if let Some(tg) = t {
            if quant_pp12(tg, kind, name, arg)? != 0 {
                all_const = false;
                break;
            }
        }
    }
    if all_const {
        if y0_q == def_q {
            return Ok((start, 0));
        }
        out.try_push(SplineSpan { z0_nm: *first, z1_nm: *last, c_pp12: [y0_q, 0, 0, 0] }).map_err(|err| err.why)?;
        return Ok((start, 1));
    }

    // Thomas elimination. Store just the reduced diagonal, upper diagonal
    // and right-hand side, then reuse the latter for the solved slopes.
    let mut rows = crate::work_vec::<(f64, f64, f64)>(n)?;
    let interval = |i: usize| -> Result<(f64, f64), CadError> {
        let (&za, &zb) = zs_nm.get(i).zip(zs_nm.get(i + 1)).ok_or_else(malformed)?;
        let (&ya, &yb) = ys.get(i).zip(ys.get(i + 1)).ok_or_else(malformed)?;
        Ok((delta_m(zb, za), yb - ya))
    };
    for (i, &tangent) in tangents.iter().enumerate() {
        let (a, mut b, c, mut rhs) = if let Some(tg) = tangent {
            (0.0, 1.0, 0.0, tg)
        } else if i == 0 {
            let (h, dy) = interval(0)?;
            (0.0, 2.0, 1.0, 3.0 * dy / h)
        } else if i == n - 1 {
            let (h, dy) = interval(i - 1)?;
            (1.0, 2.0, 0.0, 3.0 * dy / h)
        } else {
            let (h0, dy0) = interval(i - 1)?;
            let (h1, dy1) = interval(i)?;
            let inv0 = 1.0 / h0;
            let inv1 = 1.0 / h1;
            (inv0, 2.0 * (inv0 + inv1), inv1, 3.0 * (dy0 * inv0 * inv0 + dy1 * inv1 * inv1))
        };
        if let Some(&(prev_b, prev_c, prev_rhs)) = rows.last() {
            let w = a / prev_b;
            b -= w * prev_c;
            rhs -= w * prev_rhs;
        }
        rows.try_push((b, c, rhs)).map_err(|err| err.why)?;
    }

    let mut next = None;
    for (b, c, rhs) in rows.iter_mut().rev() {
        if let Some(slope) = next {
            *rhs -= *c * slope;
        }
        *rhs /= *b;
        next = Some(*rhs);
    }

    let overflow = || CadError::argument(kind, name, arg, Value::Ratio(f64::INFINITY), "spline coefficients within +-9e6");

    let samples = zs_nm.iter().zip(ys).zip(rows.iter());
    for (((&z0_nm, &ya), left), ((&z1_nm, &yb), right)) in samples.clone().zip(samples.skip(1)) {
        let h = delta_m(z1_nm, z0_nm);
        let y0 = quant_pp12(ya, kind, name, arg)?;
        let y1 = quant_pp12(yb, kind, name, arg)?;
        let m0 = quant_pp12(h * left.2, kind, name, arg)?;
        let m1 = quant_pp12(h * right.2, kind, name, arg)?;
        let dy = i128::from(y1) - i128::from(y0);
        let c2_128 = 3 * dy - 2 * i128::from(m0) - i128::from(m1);
        let c3_128 = -2 * dy + i128::from(m0) + i128::from(m1);
        let (Ok(c2), Ok(c3)) = (i64::try_from(c2_128), i64::try_from(c3_128)) else {
            return Err(overflow());
        };
        out.try_push(SplineSpan { z0_nm, z1_nm, c_pp12: [y0, m0, c2, c3] }).map_err(|err| err.why)?;
    }
    Ok((start, table_start(n - 1, 0, "spline span")?))
}

fn span_coeffs(s: &SplineSpan) -> [f64; 4] {
    s.c_pp12.map(|v| i64_f64(v) / 1e12)
}

fn eval_cubic(c: &[f64; 4], u: f64) -> f64 {
    let [a, b, d, e] = *c;
    a + u * (b + u * (d + u * e))
}

fn eval_cubic_du(c: &[f64; 4], u: f64) -> f64 {
    let [_, b, d, e] = *c;
    b + u * (2.0 * d + 3.0 * e * u)
}

/// Exact `(min_val, max_val, max_abs_deriv)` of a piecewise cubic spline over `[lo_z, hi_z]` (metres).
fn spline_range_on(spans: &[SplineSpan], default_val: f64, lo_z: f64, hi_z: f64) -> (f64, f64, f64) {
    let Some((first_span, last_span)) = spans.first().zip(spans.last()) else {
        return (default_val, default_val, 0.0);
    };
    let mut vmin = f64::INFINITY;
    let mut vmax = f64::NEG_INFINITY;
    let mut dmax: f64 = 0.0;
    let mut touch = |v: f64| {
        vmin = vmin.min(v);
        vmax = vmax.max(v);
    };
    let rz0 = m(first_span.z0_nm);
    let rzn = m(last_span.z1_nm);
    if lo_z <= rz0 {
        let c = span_coeffs(first_span);
        touch(eval_cubic(&c, 0.0));
    }
    if hi_z >= rzn {
        let c = span_coeffs(last_span);
        touch(eval_cubic(&c, 1.0));
    }
    // Sorted disjoint spans. Across all adjacent station intervals each
    // span is visited only for its intersections, including shared ends.
    let first = spans.partition_point(|sp| m(sp.z1_nm) < lo_z);
    for sp in spans.iter().skip(first) {
        let za = m(sp.z0_nm);
        let zb = m(sp.z1_nm);
        if za > hi_z {
            break;
        }
        let h = zb - za;
        let u0 = ((lo_z.max(za) - za) / h).clamp(0.0, 1.0);
        let u1 = ((hi_z.min(zb) - za) / h).clamp(0.0, 1.0);
        let c = span_coeffs(sp);
        touch(eval_cubic(&c, u0));
        touch(eval_cubic(&c, u1));
        let [_, linear, quadratic, cubic] = c;
        if cubic.abs() > 1e-18 {
            let disc = quadratic * quadratic - 3.0 * linear * cubic;
            if disc >= 0.0 {
                let sd = blaze_math::sqrt(disc);
                let denom = 3.0 * cubic;
                for r in [(-quadratic - sd) / denom, (-quadratic + sd) / denom] {
                    if r > u0 && r < u1 {
                        touch(eval_cubic(&c, r));
                    }
                }
            }
        } else if quadratic.abs() > 1e-18 {
            let r = -linear / (2.0 * quadratic);
            if r > u0 && r < u1 {
                touch(eval_cubic(&c, r));
            }
        }
        let inv_h = 1.0 / h;
        dmax = dmax.max(eval_cubic_du(&c, u0).abs() * inv_h);
        dmax = dmax.max(eval_cubic_du(&c, u1).abs() * inv_h);
        if cubic.abs() > 1e-18 {
            let u_star = -quadratic / (3.0 * cubic);
            if u_star > u0 && u_star < u1 {
                dmax = dmax.max(eval_cubic_du(&c, u_star).abs() * inv_h);
            }
        }
    }
    (vmin, vmax, dmax)
}
