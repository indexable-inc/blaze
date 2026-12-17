//! SOTA parametric garment CAD, 2D pattern drafting, deterministic continuum shell physics,
//! unified body + Blaze-CAD solid collision, Blender-free tailoring details, smooth 57-joint
//! skinning, automated clearance/fit checks, studio preview rendering, and skinned binary glTF 2.0
//! export — all in `#![no_std]` sans-IO Rust with zero third-party dependencies.
//!
//! # Architecture
//!
//! | module | role |
//! |---|---|
//! | [`fabric`] | Calibrated SI textile mechanics (`g/m²`, warp/weft/shear `N/m`, dihedral bending `N·m`, thickness, friction) |
//! | [`pattern`] | 2D curvilinear Coons pattern IR, seams, pins, elastics, 2D-attached pockets & hardware, [`seam_ease_check`], [`export_pattern_svg`] |
//! | [`mesh2d`] | Deterministic alternating-diagonal Coons triangulator with exact 1-to-1 seam vertex matching and 1:1 flat-pattern metric UVs |
//! | [`collider`] | Deterministic triangle BVH collider with angle-weighted pseudonormals, smooth modesty bridge, and native `blaze-cad-field::Tape` rigid CAD solid composition |
//! | [`solver`] | Two-stage deterministic XPBD continuum membrane + Bridson/Bergou isometric dihedral bending + topological seam welding + spatial-hash self-collision |
//! | [`detail`] | Flat-felled seam trench relief, rim-aware solidify, parametric 3D pockets/flaps/plackets along outer surface normals (zero shrinkwrap origami!), rigid hardware mounting |
//! | [`skin`] | Smooth surface-projected 57-joint skin weight transfer with Laplacian smoothing, occluded inner-layer culling, [`body_clearance_check`], [`pose_fit_check`] |
//! | [`gltf_io`] | Pure `#![no_std]` sans-IO binary `.glb` reader & deterministic skinned `.glb` writer |
//! | [`preview`] | Instant studio PNG previews via `blaze-cad-picture::render_mesh_scene` + `blaze-cad-out::png` |

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes, default_field_values)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, Vec, cap};

// Bound generated mesh columns and solver passes before growing scratch storage.
const MAX_ELEMENTS: usize = 1 << 22;
const MAX_ITERATIONS: usize = 4096;

/// Failure to allocate working storage or to validate cloth geometry and its inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClothError {
    Allocation(AllocFailure),
    Invalid(&'static str),
}

impl From<AllocFailure> for ClothError {
    fn from(error: AllocFailure) -> Self {
        Self::Allocation(error)
    }
}

/// TryFromIntError carries only the fact of overflow. Keep the field-specific diagnostic.
#[inline]
fn checked_int<T, E>(value: impl TryInto<T, Error = core::num::TryFromIntError>, overflow: E) -> Result<T, E> {
    match value.try_into() {
        Ok(n) => Ok(n),
        Err(_) => Err(overflow),
    }
}

/// Keep a single teardown grant for a group of output columns.
type Storage<'a, T> = LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>;

fn owned<'a, T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> Storage<'a, T> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] pair: (T, Alloc<'_>)) {
        let (value, grant) = pair;
        value.drop_with(grant);
    }
    LinearGuard::new((value, alloc), release)
}

/// Keep the grant live for cleanup even when a fallible operation returns early.
/// Nested scratch columns each release their own elements and backing storage.
struct Scratch<'a, T>(Storage<'a, cap::Vec<T>>);

impl<'a, T> Scratch<'a, T> {
    fn new(grant: Alloc<'a>) -> Self {
        Self(owned(cap::Vec::new(), grant))
    }

    /// Transfer the completed column to its caller without copying its backing storage.
    fn into_vec(self) -> cap::Vec<T> {
        LinearGuard::dismiss(self.0).0
    }

    fn as_slice(&self) -> &[T] {
        self.0.0.as_slice()
    }

    fn clear(&mut self) {
        self.0.0.clear();
    }

    fn truncate(&mut self, len: usize) {
        self.0.0.truncate(len);
    }

    fn pop(&mut self) -> Option<T> {
        self.0.0.pop()
    }

    fn dedup(&mut self)
    where
        T: Copy + PartialEq,
    {
        self.0.0.dedup();
    }

    fn try_reserve_exact(&mut self, additional: usize) -> Result<(), AllocFailure> {
        let (values, grant) = &mut *self.0;
        with alloc = *grant { values.try_reserve_exact(additional) }
    }

    fn try_extend_from_slice(&mut self, src: &[T]) -> Result<(), AllocFailure>
    where
        T: Clone,
    {
        let (values, grant) = &mut *self.0;
        with alloc = *grant { values.try_extend_from_slice(src) }
    }
}

impl<T> core::ops::Deref for Scratch<'_, T> {
    type Target = [T];

    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl<T> core::ops::DerefMut for Scratch<'_, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.0.0.as_mut_slice()
    }
}

/// Shared fallible writes to public output columns and scoped scratch columns.
trait Push<T> {
    fn append_one(&mut self, value: T) -> Result<(), AllocFailure>;
}

impl<T> Push<T> for Scratch<'_, T> {
    #[inline]
    fn append_one(&mut self, value: T) -> Result<(), AllocFailure> {
        let (values, grant) = &mut *self.0;
        push_in(values, value, *grant)
    }
}

impl<T> Push<T> for Vec<T, Alloc<'_>> {
    #[inline]
    fn append_one(&mut self, value: T) -> Result<(), AllocFailure> {
        self.try_push(value).map_err(|e| e.why)
    }
}

#[inline]
fn push_in<T>(v: &mut cap::Vec<T>, value: T, alloc: Alloc<'_>) -> Result<(), AllocFailure> {
    with alloc = alloc { v.try_push(value).map_err(|refused| refused.why) }
}

#[inline]
fn push<T>(v: &mut impl Push<T>, x: T) -> Result<(), AllocFailure> {
    v.append_one(x)
}

#[inline]
fn at<T: Copy>(column: &[T], index: usize) -> Result<T, ClothError> {
    column.get(index).copied().ok_or(ClothError::Invalid("cloth column index out of bounds"))
}

#[inline]
fn at_mut<T>(column: &mut [T], index: usize) -> Result<&mut T, ClothError> {
    column.get_mut(index).ok_or(ClothError::Invalid("cloth column index out of bounds"))
}

#[inline]
fn narrow_f32(value: f64) -> f32 {
    let [rounded, _, _] = blaze_cad_mesh::geom::narrow([value, 0.0, 0.0]);
    rounded
}

/// Truncate the binary significand toward zero. Saturate overflow and map NaN to zero.
#[inline]
fn trunc_i64(value: f64) -> i64 {
    let bits = value.to_bits();
    let exponent = (bits >> 52) & 0x7ff;
    if exponent < 1023 || value.is_nan() {
        return 0;
    }
    if exponent >= 1086 {
        return if value.is_sign_negative() { i64::MIN } else { i64::MAX };
    }
    // The leading bit moves from bit 52 to bit 0..=62.
    let mantissa = (bits & ((1_u64 << 52) - 1)) | (1_u64 << 52);
    let magnitude = if exponent < 1075 { mantissa >> (1075 - exponent) } else { mantissa << (exponent - 1075) };
    let whole = i64::try_from(magnitude).unwrap_or(i64::MAX);
    if value.is_sign_negative() { -whole } else { whole }
}

/// Byte sink shared by the SVG and glTF writers. Preserve the first allocation error.
struct BytePut<B> {
    buf: B,
    failed: Option<AllocFailure>,
}

impl<'a> BytePut<Vec<u8, Alloc<'a>>> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self { buf: Vec::new_in(alloc), failed: None }
    }
}

impl<'a> BytePut<Scratch<'a, u8>> {
    fn scratch(alloc: Alloc<'a>) -> Self {
        Self { buf: Scratch::new(alloc), failed: None }
    }
}

impl<B: Push<u8>> BytePut<B> {
    fn push_str(&mut self, s: &str) {
        if self.failed.is_some() {
            return;
        }
        for &b in s.as_bytes() {
            if let Err(e) = push(&mut self.buf, b) {
                self.failed = Some(e);
                return;
            }
        }
    }
}

impl<B: Push<u8>> blaze_text::Put for BytePut<B> {
    fn put_str(&mut self, text: &str) {
        self.push_str(text);
    }
}

pub mod cad_gear;
pub mod collider;
pub mod detail;
pub mod fabric;
pub mod gltf_io;
pub mod grain;
pub mod inspect;
pub mod ipc;
pub mod mesh2d;
pub mod pattern;
pub mod pose_sweep;
pub mod preview;
pub mod psd;
pub mod remesh;
pub mod skin;
pub mod sloper;
pub mod solver;
pub mod subdiv;

#[cfg(test)]
mod tests;

pub use cad_gear::{
    CHEST_BEACON_DEFAULT, COBRA_BUCKLE_DEFAULT, COLLAR_CLASP_DEFAULT, CadGearError, append_cad_solid_to_garment,
    build_chest_beacon_dual_tapes, build_chest_beacon_tape, build_chest_beacon_tape_at,
    build_cobra_buckle_dual_tapes, build_cobra_buckle_tape, build_cobra_buckle_tape_at,
    build_collar_clasp_dual_tapes, build_collar_clasp_tape, build_collar_clasp_tape_at,
};
pub use collider::{ContactQuery, MeshCollider, UnifiedCollider};
pub use detail::{GarmentMesh, PanelKind, PanelMeta};
pub use fabric::Fabric;
pub use gltf_io::{
    GltfIoError, JointDef, LoadedGlb, LoadedPanelEntry, LoadedPanelMap, MorphTarget, read_glb_panel_metadata,
    read_glb_skeleton_mesh, write_skinned_glb, write_skinned_glb_with_morphs,
};
pub use grain::{
    FabricGrain, GrainPlant, KneeGatherOpts, PanelStrainSummary, StrainReport, TriangleStrain, measure_cloth_strain,
    measure_cloth_strain_planted, relax_compression_zones, set_garment_texture_uv_transform,
};
pub use inspect::{PanelClickReport, PanelHit, inspect_garment_ray};
pub use ipc::{IpcOpts, IpcStats, barrier_energy, barrier_grad, barrier_hess, project_ipc_barriers};
pub use mesh2d::{
    ClothMesh, InternalStitch, Mesh2DError, PanelSlice, build_cloth_mesh, recompute_normals, sample_panel_frame,
};
pub use pattern::{
    Curve2D, ElasticSpec, HardwareKind, HardwareMount, InternalSeamSpec, PanelSpec, PatternSet, PinSpec,
    SeamEaseFinding, SeamSpec, Side, SubEdge, SurfacePatchSpec, Wrap3D, export_pattern_svg, seam_ease_check,
};
pub use pose_sweep::{
    DEFAULT_SWEEP_MOTIONS, JointRot, MotionSweepSummary, PoseSweepHit, PoseSweepOpts, PoseSweepPlant, PoseSweepReport,
    SweepFailureKind, SweepMotion, pose_body_at, pose_body_with_rots, pose_sweep_check, pose_sweep_check_planted,
};
pub use preview::{PreviewError, StudioAngle, render_studio_preview_png};
pub use psd::{
    CanonicalPose, PsdReport, compute_psd_corrective_deltas, pose_body_canonical, verify_posed_collar_clearance,
};
pub use remesh::{RemeshOpts, RemeshReport, adaptive_refine_cloth, flip_fold_edges};
pub use skin::{
    ClearanceFinding, GarmentIntegrityFinding, GarmentIntegrityOpts, GarmentIntegrityReport, PosedMannequin,
    SkinnedWeights, body_clearance_check, cull_occluded_inner_layer, find_joint_pos, merge_skinned_mannequin,
    pose_body_for_drape, pose_fit_check, transfer_skin_weights, unskin_garment_to_bind, verify_garment_integrity,
};
pub use sloper::{BodySlice, BodySloper};
pub use solver::{SeamAlignmentFinding, SimReport, SolverOpts, seam_alignment_check, simulate_garment};
pub use subdiv::subdivide_cloth_loop;
