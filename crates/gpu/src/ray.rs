//! Inline ray queries (docs/future/gpu/raytracing.md): both one-shot opaque queries
//! ([`Tlas::trace`], [`Tlas::occluded`]) and full iterative inline [`RayQuery`] supporting
//! non-opaque triangle alpha testing, procedural AABB intersections, face culling, and
//! early termination.
//!
//! On the host, [`Tlas::from_triangles`] and [`Tlas::from_geometry`] construct a slice-backed
//! acceleration structure (zero heap allocations) that executes exact Möller–Trumbore
//! ray-triangle and slab ray-AABB intersection on CPU.

use crate::math::abs;
use crate::vec::{Vec2, Vec3, vec2};
use core::marker::PhantomData;
use core::ops::{BitAnd, BitOr, Deref};

/// Ray traversal flags (matching SPIR-V / DXR / Metal / WGSL ray query flags).
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq)]
pub struct RayFlags(pub u32);

impl RayFlags {
    pub const NONE: Self = Self(0);
    /// Treat every triangle as opaque: auto-commit without surfacing a candidate.
    pub const FORCE_OPAQUE: Self = Self(0x01);
    /// Treat every triangle as non-opaque: surface every hit as a [`Candidate::Triangle`].
    pub const FORCE_NO_OPAQUE: Self = Self(0x02);
    /// Stop traversal as soon as any intersection is committed (shadow rays).
    pub const TERMINATE_ON_FIRST_HIT: Self = Self(0x04);
    /// Ignore intersections with back-facing triangles.
    pub const CULL_BACK_FACING: Self = Self(0x10);
    /// Ignore intersections with front-facing triangles.
    pub const CULL_FRONT_FACING: Self = Self(0x20);

    #[inline]
    pub const fn bits(self) -> u32 {
        self.0
    }

    #[inline]
    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }
}

impl BitOr for RayFlags {
    type Output = Self;
    #[inline]
    fn bitor(self, rhs: Self) -> Self {
        Self(self.0 | rhs.0)
    }
}

impl BitAnd for RayFlags {
    type Output = Self;
    #[inline]
    fn bitand(self, rhs: Self) -> Self {
        Self(self.0 & rhs.0)
    }
}

/// A triangle stored in a host-side [`Tlas`].
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct Triangle {
    pub v0: Vec3,
    pub v1: Vec3,
    pub v2: Vec3,
    pub instance_index: u32,
    pub instance_custom_index: u32,
    pub geometry_index: u32,
    pub primitive_index: u32,
    /// 8-bit visibility mask tested against the query's mask (`(u32::from(tri.mask) & mask) != 0`).
    pub mask: u8,
    /// Whether this triangle is opaque by default (overridden by `FORCE_OPAQUE` / `FORCE_NO_OPAQUE`).
    pub opaque: bool,
}

impl Triangle {
    /// Creates an opaque triangle with visibility mask `0xFF` and zero indices.
    #[inline]
    pub const fn new(v0: Vec3, v1: Vec3, v2: Vec3) -> Self {
        Self {
            v0,
            v1,
            v2,
            instance_index: 0,
            instance_custom_index: 0,
            geometry_index: 0,
            primitive_index: 0,
            mask: 0xFF,
            opaque: true,
        }
    }

    #[inline]
    pub const fn with_instance(mut self, instance_index: u32, instance_custom_index: u32) -> Self {
        self.instance_index = instance_index;
        self.instance_custom_index = instance_custom_index;
        self
    }

    #[inline]
    pub const fn with_geometry(mut self, geometry_index: u32, primitive_index: u32) -> Self {
        self.geometry_index = geometry_index;
        self.primitive_index = primitive_index;
        self
    }

    #[inline]
    pub const fn with_mask(mut self, mask: u8) -> Self {
        self.mask = mask;
        self
    }

    #[inline]
    pub const fn with_opaque(mut self, opaque: bool) -> Self {
        self.opaque = opaque;
        self
    }
}

/// An axis-aligned bounding box for procedural ray-query candidates.
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct ProceduralAabb {
    pub min: Vec3,
    pub max: Vec3,
    pub instance_index: u32,
    pub instance_custom_index: u32,
    pub geometry_index: u32,
    pub primitive_index: u32,
    pub mask: u8,
}

impl ProceduralAabb {
    #[inline]
    pub const fn new(min: Vec3, max: Vec3) -> Self {
        Self {
            min,
            max,
            instance_index: 0,
            instance_custom_index: 0,
            geometry_index: 0,
            primitive_index: 0,
            mask: 0xFF,
        }
    }

    #[inline]
    pub const fn with_instance(mut self, instance_index: u32, instance_custom_index: u32) -> Self {
        self.instance_index = instance_index;
        self.instance_custom_index = instance_custom_index;
        self
    }

    #[inline]
    pub const fn with_geometry(mut self, geometry_index: u32, primitive_index: u32) -> Self {
        self.geometry_index = geometry_index;
        self.primitive_index = primitive_index;
        self
    }

    #[inline]
    pub const fn with_mask(mut self, mask: u8) -> Self {
        self.mask = mask;
        self
    }
}

/// A top-level acceleration structure (`instance_acceleration_structure` in MSL), bound in the
/// buffer table. On the host, construct one with [`Tlas::from_triangles`] or
/// [`Tlas::from_geometry`].
pub struct Tlas {
    tris_ptr: *const Triangle,
    tris_len: usize,
    aabbs_ptr: *const ProceduralAabb,
    aabbs_len: usize,
}

/// Lifetime-bound host handle owning a slice-backed [`Tlas`].
pub struct HostTlas<'a> {
    inner: Tlas,
    _borrow: PhantomData<(&'a [Triangle], &'a [ProceduralAabb])>,
}

// SAFETY: Both pointer/length pairs come from shared slices of Sync geometry
// kept borrowed by PhantomData for the lifetime of the handle.
unsafe impl Send for HostTlas<'_> {}
// SAFETY: Sharing the handle permits only immutable reads of those same Sync slices.
unsafe impl Sync for HostTlas<'_> {}

impl Deref for HostTlas<'_> {
    type Target = Tlas;
    #[inline]
    fn deref(&self) -> &Tlas {
        &self.inner
    }
}

/// A ray: from `origin` along `dir`, between `tmin` and `tmax` of `dir`'s length.
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct Ray {
    pub origin: Vec3,
    pub dir: Vec3,
    pub tmin: f32,
    pub tmax: f32,
}

/// A triangle (or committed procedural) intersection hit.
#[derive(Copy, Clone, Debug, PartialEq)]
pub struct Hit {
    /// How far along the ray, in units of its `dir` (committed hit distance).
    pub t: f32,
    /// The instance's index in the TLAS (`CommittedInstanceIndex`).
    pub instance_index: u32,
    /// The instance's own 24-bit value (`CommittedInstanceID`).
    pub instance_custom_index: u32,
    /// The geometry's index in the instance's BLAS (`CommittedGeometryIndex`).
    pub geometry_index: u32,
    /// The primitive's index in its geometry (`CommittedPrimitiveIndex`).
    pub primitive_index: u32,
    /// The hit's barycentrics on the triangle: the weights of its second and third vertices
    /// (`Vec2::default()` for procedural commits).
    pub barycentrics: Vec2,
    /// Whether the ray met the triangle's front.
    pub front_face: bool,
}

/// A candidate intersection paused for shader inspection during [`RayQuery::proceed`].
#[derive(Copy, Clone, Debug, PartialEq)]
pub enum Candidate {
    /// A non-opaque triangle candidate; call [`RayQuery::commit`] to accept it.
    Triangle(Hit),
    /// A procedural AABB hit; perform custom intersection and call [`RayQuery::commit_at`] if hit.
    Procedural {
        instance_index: u32,
        instance_custom_index: u32,
        geometry_index: u32,
        primitive_index: u32,
        tmin: f32,
        tmax: f32,
    },
}

/// naga's committed intersection kind of a triangle (`RayQueryIntersection::Triangle`).
const TRIANGLE_KIND: u32 = 1;

/// A query's committed intersection, as the device backend lowers it.
#[derive(Copy, Clone, Debug)]
struct Committed {
    kind: u32,
    t: f32,
    instance_custom_index: u32,
    instance_index: u32,
    geometry_index: u32,
    primitive_index: u32,
    barycentrics: Vec2,
    front_face: bool,
}

/// Flat POD hardware ray-intersection result returned by [`Tlas::trace_closest`].
///
/// Mirrors the built-in `struct RtHit` emitted automatically by `gpu::emit::emit_msl` when an
/// entry point binds a `&Tlas`, so the exact same Rust shader code runs on CPU and Apple Silicon
/// hardware ray-tracing cores.
#[repr(C)]
#[derive(Copy, Clone, Debug, Default, PartialEq)]
pub struct RtHit {
    /// Non-zero (`1`) if a triangle was hit, `0` on miss.
    pub hit: u32,
    /// Distance `t` along the ray (`t_max` on miss).
    pub t: f32,
    /// Hardware TLAS instance index (`res.instance_id`).
    pub instance_id: u32,
    /// Triangle index within the BLAS (`res.primitive_id`).
    pub primitive_id: u32,
    /// Triangle barycentric coordinates `(u, v)` (`w = 1 - u - v`).
    pub bary: Vec2,
}

impl Tlas {
    /// Builds a slice-backed host TLAS from triangles (zero heap allocations).
    #[inline]
    pub fn from_triangles(triangles: &[Triangle]) -> HostTlas<'_> {
        Self::from_geometry(triangles, &[])
    }

    /// Builds a slice-backed host TLAS from triangles and procedural AABBs (zero heap allocations).
    #[inline]
    pub fn from_geometry<'a>(triangles: &'a [Triangle], procedural: &'a [ProceduralAabb]) -> HostTlas<'a> {
        HostTlas {
            inner: Tlas {
                tris_ptr: triangles.as_ptr(),
                tris_len: triangles.len(),
                aabbs_ptr: procedural.as_ptr(),
                aabbs_len: procedural.len(),
            },
            _borrow: PhantomData,
        }
    }

    #[inline]
    pub(crate) fn triangles(&self) -> &[Triangle] {
        // SAFETY: from_geometry copied the pointer and length of one initialized,
        // aligned slice. The borrow of its guard outlives the returned slice.
        unsafe { core::slice::from_raw_parts(self.tris_ptr, self.tris_len) }
    }

    #[inline]
    pub(crate) fn procedural_aabbs(&self) -> &[ProceduralAabb] {
        // SAFETY: from_geometry copied both fields from one borrowed AABB slice,
        // retaining its aligned pointer even when empty. The guard keeps it live.
        unsafe { core::slice::from_raw_parts(self.aabbs_ptr, self.aabbs_len) }
    }

    /// The closest triangle `ray` meets among the instances whose mask shares a bit with `mask`
    /// (the low 8 bits count), or `None`: an opaque inline ray query traced and
    /// proceeded to its end.
    #[inline]
    pub fn trace(&self, ray: Ray, mask: u32) -> Option<Hit> {
        let c = self.query(ray, RayFlags::FORCE_OPAQUE.bits(), mask);
        if c.kind == TRIANGLE_KIND {
            Some(Hit {
                t: c.t,
                instance_index: c.instance_index,
                instance_custom_index: c.instance_custom_index,
                geometry_index: c.geometry_index,
                primitive_index: c.primitive_index,
                barycentrics: c.barycentrics,
                front_face: c.front_face,
            })
        } else {
            None
        }
    }

    /// Whether `ray` meets any triangle among the instances `mask` selects, the search ended at
    /// the first: a shadow ray (`RAY_FLAG_ACCEPT_FIRST_HIT_AND_END_SEARCH`).
    #[inline]
    pub fn occluded(&self, ray: Ray, mask: u32) -> bool {
        let flags = (RayFlags::FORCE_OPAQUE | RayFlags::TERMINATE_ON_FIRST_HIT).bits();
        self.query(ray, flags, mask).kind != 0
    }

    /// Shader-native closest-hit opaque triangle query (`origin`, `dir`, `[t_min, t_max]`, `mask`).
    ///
    /// Executes on CPU via [`Tlas::trace`] and lowers directly to Apple Silicon hardware
    /// `metal::raytracing::intersector<triangle_data, instancing>` on GPU.
    #[inline]
    pub fn trace_closest(
        &self,
        origin: Vec3,
        dir: Vec3,
        t_min: f32,
        t_max: f32,
        mask: u32,
    ) -> RtHit {
        match self.trace(Ray { origin, tmin: t_min, dir, tmax: t_max }, mask) {
            Some(h) => RtHit {
                hit: 1,
                t: h.t,
                instance_id: h.instance_index,
                primitive_id: h.primitive_index,
                bary: h.barycentrics,
            },
            None => RtHit {
                hit: 0,
                t: t_max,
                instance_id: 0,
                primitive_id: 0,
                bary: vec2(0.0, 0.0),
            },
        }
    }

    /// Shader-native any-hit opaque shadow query (`origin`, `dir`, `[t_min, t_max]`, `mask`).
    ///
    /// Executes on CPU via [`Tlas::occluded`] and lowers directly to hardware
    /// `accept_any_intersection(true)` on GPU.
    #[inline]
    pub fn trace_occluded(
        &self,
        origin: Vec3,
        dir: Vec3,
        t_min: f32,
        t_max: f32,
        mask: u32,
    ) -> bool {
        self.occluded(Ray { origin, tmin: t_min, dir, tmax: t_max }, mask)
    }

    /// The one query the device backend lowers: initialized with `flags` and `mask`, proceeded to
    /// its end, its committed intersection read. On the host, executes [`RayQuery`] over CPU slices.
    #[inline(never)]
    fn query(&self, ray: Ray, flags: u32, mask: u32) -> Committed {
        let mut q = RayQuery::with_mask(self, ray, RayFlags(flags), mask);
        while q.proceed().is_some() {}
        match q.committed() {
            Some(h) => Committed {
                kind: TRIANGLE_KIND,
                t: h.t,
                instance_custom_index: h.instance_custom_index,
                instance_index: h.instance_index,
                geometry_index: h.geometry_index,
                primitive_index: h.primitive_index,
                barycentrics: h.barycentrics,
                front_face: h.front_face,
            },
            None => Committed {
                kind: 0,
                t: ray.tmax,
                instance_custom_index: 0,
                instance_index: 0,
                geometry_index: 0,
                primitive_index: 0,
                barycentrics: Vec2::default(),
                front_face: false,
            },
        }
    }
}

#[derive(Copy, Clone, PartialEq, Eq)]
enum Traversal {
    Triangles,
    Procedural,
    Done,
}

/// Full inline ray query state machine executing over a [`Tlas`].
pub struct RayQuery<'a> {
    tlas: &'a Tlas,
    cursor: usize,
    ray: Ray,
    flags: RayFlags,
    pending: Option<Candidate>,
    committed: Option<Hit>,
    mask: u8,
    phase: Traversal,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<RayQuery<'static>>() == 120);

impl<'a> RayQuery<'a> {
    /// Starts a new inline ray query with default visibility mask `0xFF`.
    #[inline]
    pub fn new(tlas: &'a Tlas, ray: Ray, flags: RayFlags) -> Self {
        Self::with_mask(tlas, ray, flags, 0xFF)
    }

    /// Starts a new inline ray query with an explicit 8-bit instance mask.
    #[inline]
    pub fn with_mask(tlas: &'a Tlas, ray: Ray, flags: RayFlags, mask: u32) -> Self {
        // Infinite range endpoints are valid, but unordered bounds and
        // non-finite coordinates cannot describe a traversal.
        let valid = ray.tmin <= ray.tmax
            && ray.origin.x.is_finite()
            && ray.origin.y.is_finite()
            && ray.origin.z.is_finite()
            && ray.dir.x.is_finite()
            && ray.dir.y.is_finite()
            && ray.dir.z.is_finite()
            && (ray.dir.x != 0.0 || ray.dir.y != 0.0 || ray.dir.z != 0.0);
        let [mask, ..] = mask.to_le_bytes();
        Self {
            tlas,
            ray,
            flags,
            mask,
            cursor: 0,
            phase: if valid { Traversal::Triangles } else { Traversal::Done },
            pending: None,
            committed: None,
        }
    }

    #[inline]
    fn tmax(&self) -> f32 {
        self.committed.as_ref().map_or(self.ray.tmax, |hit| hit.t)
    }

    /// Advances traversal until either a non-opaque / procedural [`Candidate`] needs shader
    /// inspection (`Some(candidate)`) or traversal completes (`None`).
    pub fn proceed(&mut self) -> Option<Candidate> {
        self.pending = None;
        if self.phase == Traversal::Done {
            return None;
        }
        let tris = self.tlas.triangles();
        let force_opaque = self.flags.contains(RayFlags::FORCE_OPAQUE);
        let force_no_opaque = self.flags.contains(RayFlags::FORCE_NO_OPAQUE);
        let terminate_first = self.flags.contains(RayFlags::TERMINATE_ON_FIRST_HIT);
        let cull_back = self.flags.contains(RayFlags::CULL_BACK_FACING);
        let cull_front = self.flags.contains(RayFlags::CULL_FRONT_FACING);

        while self.phase == Traversal::Triangles {
            let Some(tri) = tris.get(self.cursor) else {
                self.phase = Traversal::Procedural;
                self.cursor = 0;
                break;
            };
            self.cursor += 1;
            if (tri.mask & self.mask) == 0 {
                continue;
            }
            let Some((t, bary, front_face)) =
                intersect_triangle(self.ray.origin, self.ray.dir, self.ray.tmin, self.tmax(), tri)
            else {
                continue;
            };
            if (cull_back && !front_face) || (cull_front && front_face) {
                continue;
            }
            let hit = Hit {
                t,
                instance_index: tri.instance_index,
                instance_custom_index: tri.instance_custom_index,
                geometry_index: tri.geometry_index,
                primitive_index: tri.primitive_index,
                barycentrics: bary,
                front_face,
            };
            let is_opaque = force_opaque || (tri.opaque && !force_no_opaque);
            if is_opaque {
                self.committed = Some(hit);
                if terminate_first {
                    self.phase = Traversal::Done;
                    return None;
                }
            } else {
                let cand = Candidate::Triangle(hit);
                self.pending = Some(cand);
                return Some(cand);
            }
        }

        let aabbs = self.tlas.procedural_aabbs();
        while let Some(aabb) = aabbs.get(self.cursor) {
            self.cursor += 1;
            if (aabb.mask & self.mask) == 0 {
                continue;
            }
            if let Some((t_enter, t_exit)) =
                intersect_aabb(self.ray.origin, self.ray.dir, self.ray.tmin, self.tmax(), aabb)
            {
                let cand = Candidate::Procedural {
                    instance_index: aabb.instance_index,
                    instance_custom_index: aabb.instance_custom_index,
                    geometry_index: aabb.geometry_index,
                    primitive_index: aabb.primitive_index,
                    tmin: t_enter,
                    tmax: t_exit,
                };
                self.pending = Some(cand);
                return Some(cand);
            }
        }

        self.phase = Traversal::Done;
        None
    }

    /// Commits the current [`Candidate::Triangle`] candidate returned by [`Self::proceed`].
    pub fn commit(&mut self) {
        if let Some(Candidate::Triangle(hit)) = self.pending {
            if !(hit.t >= self.ray.tmin && hit.t <= self.tmax()) {
                return;
            }
            self.committed = Some(hit);
            if self.flags.contains(RayFlags::TERMINATE_ON_FIRST_HIT) {
                self.phase = Traversal::Done;
            }
        }
    }

    /// Commits a finite hit inside the current [`Candidate::Procedural`] interval.
    pub fn commit_at(&mut self, t: f32) {
        if let Some(Candidate::Procedural {
            instance_index,
            instance_custom_index,
            geometry_index,
            primitive_index,
            tmin,
            tmax,
        }) = self.pending {
            if self.phase == Traversal::Done || !t.is_finite() || t < tmin || t > tmax || t > self.tmax() {
                return;
            }
            self.committed = Some(Hit {
                t,
                instance_index,
                instance_custom_index,
                geometry_index,
                primitive_index,
                barycentrics: Vec2::default(),
                front_face: true,
            });
            if self.flags.contains(RayFlags::TERMINATE_ON_FIRST_HIT) {
                self.phase = Traversal::Done;
            }
        }
    }

    /// The closest committed hit so far, if any.
    #[inline]
    pub const fn committed(&self) -> Option<Hit> {
        self.committed
    }
}

/// Möller–Trumbore ray-triangle intersection returning `(t, barycentrics(u, v), front_face)`.
fn intersect_triangle(
    origin: Vec3,
    dir: Vec3,
    tmin: f32,
    tmax: f32,
    tri: &Triangle,
) -> Option<(f32, Vec2, bool)> {
    const EPS: f32 = 1e-8;
    let e1 = tri.v1 - tri.v0;
    let e2 = tri.v2 - tri.v0;
    let pvec = dir.cross(e2);
    let det = e1.dot(pvec);
    if !det.is_finite() || abs(det) < EPS {
        return None;
    }
    let front_face = det > 0.0;
    let inv_det = 1.0 / det;
    let tvec = origin - tri.v0;
    let u = tvec.dot(pvec) * inv_det;
    if !(0.0..=1.0).contains(&u) {
        return None;
    }
    let qvec = tvec.cross(e1);
    let v = dir.dot(qvec) * inv_det;
    if !(v >= 0.0 && u + v <= 1.0) {
        return None;
    }
    let t = e2.dot(qvec) * inv_det;
    if !t.is_finite() || t < tmin || t > tmax {
        return None;
    }
    Some((t, vec2(u, v), front_face))
}

/// Slab ray-AABB intersection returning `(t_enter, t_exit)` clamped to `[tmin, tmax]`.
fn intersect_aabb(
    origin: Vec3,
    dir: Vec3,
    mut tmin: f32,
    mut tmax: f32,
    aabb: &ProceduralAabb,
) -> Option<(f32, f32)> {
    let axes = [
        (origin.x, dir.x, aabb.min.x, aabb.max.x),
        (origin.y, dir.y, aabb.min.y, aabb.max.y),
        (origin.z, dir.z, aabb.min.z, aabb.max.z),
    ];
    for (o, d, bmin, bmax) in axes {
        if !bmin.is_finite() || !bmax.is_finite() || bmin > bmax {
            return None;
        }
        if d == 0.0 {
            if o < bmin || o > bmax {
                return None;
            }
        } else {
            // Direct division keeps a slab boundary at zero even when the
            // reciprocal of a tiny, nonzero direction would overflow.
            let mut t0 = (bmin - o) / d;
            let mut t1 = (bmax - o) / d;
            if t0 > t1 {
                core::mem::swap(&mut t0, &mut t1);
            }
            if t0 > tmin {
                tmin = t0;
            }
            if t1 < tmax {
                tmax = t1;
            }
            if tmin > tmax {
                return None;
            }
        }
    }
    Some((tmin, tmax))
}

impl crate::entry::Param for &Tlas {
    const KIND: crate::entry::Kind = crate::entry::Kind::Tlas;
}
