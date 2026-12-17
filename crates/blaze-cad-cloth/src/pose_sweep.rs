//! Multi-motion articulated Pose-Sweep Checker (`pose_sweep_check`).
//!
//! Runs a skinned garment through realistic gameplay motions (`Sitting`, `Reaching`, `Walking`,
//! `Crouching`, `DeepSquat`, `RifleAim`) frame-by-frame using exact world-space pivot rotations
//! matching `psd.rs` (`glTF Y-up, -Z front, -X left`) and flags the **exact first frame** where:
//! 1. **Body penetration** occurs (`SweepFailureKind::BodyPenetration`),
//! 2. **An inner layer or rim lining breaks out through an outer shell**
//!    (`SweepFailureKind::LayerBreakthrough`), or
//! 3. **A surface-mounted pocket or flap pulls away from its host pattern panel** beyond its
//!    bind-pose rest anchor distance (`SweepFailureKind::PocketPullAway`).

#![blaze::sans_io]

use blaze_int::idx;
use blaze_math::{Vec3, sin};
use blaze_own::planted::{NoPlant, Planted, Plants};
use blaze_own::{Alloc, DropWith, cap::Vec};
use blaze_units::Length;

use crate::collider::MeshCollider;
use crate::detail::{GarmentMesh, PanelKind, finite_point};
use crate::gltf_io::LoadedGlb;
use crate::ipc::contact_point_valid;
use crate::skin::{PoseMode, PosedMannequin, SkinnedWeights, check_skin, checked_length, lbs_point, pose_joints, valid_mesh};
use crate::{ClothError, Scratch, push};
use crate::ClothError::Invalid;

/// Standard default motion set swept by [`PoseSweepOpts`].
pub const DEFAULT_SWEEP_MOTIONS: &[SweepMotion] = &[
    SweepMotion::Sitting,
    SweepMotion::Reaching,
    SweepMotion::Walking,
    SweepMotion::Crouching,
];

/// Articulated motion trajectory swept during [`pose_sweep_check`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SweepMotion {
    Sitting,
    Reaching,
    Walking,
    Crouching,
    DeepSquat,
    RifleAim,
}

impl SweepMotion {
    /// Human-readable canonical identifier for this motion sweep.
    pub const fn name(&self) -> &'static str {
        match self {
            Self::Sitting => "sitting",
            Self::Reaching => "reaching",
            Self::Walking => "walking",
            Self::Crouching => "crouching",
            Self::DeepSquat => "deep_squat",
            Self::RifleAim => "rifle_aim",
        }
    }
}

/// One world-space pivot rotation applied to a named skeleton joint and all of its descendants.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct JointRot {
    pub joint: &'static str,
    pub axis: [f64; 3],
    pub angle_rad: f64,
}

/// Planted-bug control enum proving [`pose_sweep_check`] catches every defect class.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PoseSweepPlant {
    None,
    IgnoreBodyPenetration,
    IgnoreLayerBreakthrough,
    IgnorePocketPullAway,
}

impl Plants for PoseSweepPlant {}

/// Options controlling [`pose_sweep_check`].
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct PoseSweepOpts<'a, 's, 'm> {
    pub motions: &'m [SweepMotion] = DEFAULT_SWEEP_MOTIONS,
    pub frames_per_motion: u32 = 8,
    pub min_body_clearance: Length = Length::ZERO,
    pub max_lining_breakthrough: Length = Length::nm(500_000),
    pub max_pocket_pull_away: Length = Length::nm(2_500_000),
    pub alloc: Alloc<'a>,
    pub scratch: Alloc<'s>,
}

/// Exact physical failure mode detected on a swept frame.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum SweepFailureKind {
    BodyPenetration {
        depth: Length,
        vertex: u32,
        panel_id: u16,
    },
    LayerBreakthrough {
        inner_layer: u8,
        outer_layer: u8,
        breakthrough: Length,
        inner_tri: u32,
        outer_tri: u32,
        inner_panel: u16,
        outer_panel: u16,
    },
    PocketPullAway {
        gap: Length,
        rest_gap: Length,
        pocket_vertex: u32,
        pocket_panel: u16,
        host_panel: u16,
    },
}

/// First failing frame hit reported by [`pose_sweep_check`].
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct PoseSweepHit {
    pub motion: SweepMotion,
    pub frame: u32,
    pub phase: f64,
    pub position: Vec3,
    pub kind: SweepFailureKind,
}

/// Per-motion sweep summary telemetry.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct MotionSweepSummary {
    pub motion: SweepMotion,
    pub frames_checked: u32,
    pub first_failure: Option<PoseSweepHit>,
    pub worst_body_clearance_mm: f64,
    pub worst_breakthrough_mm: f64,
    pub worst_pocket_pull_away_mm: f64,
    pub passed: bool,
}

/// Aggregate report returned by [`pose_sweep_check`].
#[blaze::linear]
pub struct PoseSweepReport {
    pub summaries: Vec<MotionSweepSummary>,
    pub first_failure: Option<PoseSweepHit>,
    pub passed: bool,
}

impl DropWith<Alloc<'_>> for PoseSweepReport {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.summaries.drop_with(alloc);
    }
}

/// Pose `body_glb` using an arbitrary ordered slice of world-space pivot [`JointRot`]s.
pub fn pose_body_with_rots<'a>(
    body_glb: &LoadedGlb<'_>,
    rots: &[JointRot],
    alloc: Alloc<'a>,
) -> Result<PosedMannequin<'a>, ClothError> {
    pose_joints(body_glb, rots, PoseMode::Sweep, alloc)
}

pub(crate) fn rifle_aim_rotations(t: f64) -> [JointRot; 16] {
    [
        JointRot { joint: "spine_03", axis: [0.0, 1.0, 0.0], angle_rad: -0.17 * t },
        JointRot { joint: "neck_01", axis: [0.0, 0.0, 1.0], angle_rad: -0.09 * t },
        JointRot { joint: "neck_01", axis: [1.0, 0.0, 0.0], angle_rad: -0.04 * t },
        JointRot { joint: "head", axis: [0.0, 0.0, 1.0], angle_rad: -0.08 * t },
        JointRot { joint: "head", axis: [1.0, 0.0, 0.0], angle_rad: -0.035 * t },
        JointRot { joint: "clavicle_l", axis: [0.0, 1.0, 0.0], angle_rad: -0.26 * t },
        JointRot { joint: "clavicle_l", axis: [0.0, 0.0, 1.0], angle_rad: -0.08 * t },
        JointRot { joint: "clavicle_r", axis: [0.0, 1.0, 0.0], angle_rad: 0.22 * t },
        JointRot { joint: "clavicle_r", axis: [0.0, 0.0, 1.0], angle_rad: 0.07 * t },
        JointRot { joint: "upperarm_l", axis: [0.0, 0.0, 1.0], angle_rad: 0.74 * t },
        JointRot { joint: "upperarm_l", axis: [0.0, 1.0, 0.0], angle_rad: -0.96 * t },
        JointRot { joint: "lowerarm_l", axis: [0.0, 1.0, 0.0], angle_rad: -0.88 * t },
        JointRot { joint: "lowerarm_l", axis: [1.0, 0.0, 0.0], angle_rad: 0.18 * t },
        JointRot { joint: "upperarm_r", axis: [0.0, 0.0, 1.0], angle_rad: -0.90 * t },
        JointRot { joint: "upperarm_r", axis: [0.0, 1.0, 0.0], angle_rad: 0.72 * t },
        JointRot { joint: "lowerarm_r", axis: [0.0, 1.0, 0.0], angle_rad: 1.00 * t },
    ]
}

/// Smoothly pose the 57-joint skeleton at `phase in [0.0, 1.0]` for any [`SweepMotion`] using
/// exact world-space pivot rotations matching `psd.rs` (`glTF Y-up, -Z front, -X left`).
pub fn pose_body_at<'a>(
    body_glb: &LoadedGlb<'_>,
    motion: SweepMotion,
    phase: f64,
    alloc: Alloc<'a>,
) -> Result<PosedMannequin<'a>, ClothError> {
    const DEG: f64 = core::f64::consts::PI / 180.0;
    if !phase.is_finite() {
        return Err(Invalid("non-finite sweep phase"));
    }
    let t = phase.clamp(0.0, 1.0);

    match motion {
        SweepMotion::Sitting => {
            let rots = [
                JointRot { joint: "spine_01", axis: [1.0, 0.0, 0.0], angle_rad: -6.0 * DEG * t },
                JointRot { joint: "thigh_l", axis: [1.0, 0.0, 0.0], angle_rad: 92.0 * DEG * t },
                JointRot { joint: "calf_l", axis: [1.0, 0.0, 0.0], angle_rad: -90.0 * DEG * t },
                JointRot { joint: "thigh_r", axis: [1.0, 0.0, 0.0], angle_rad: 92.0 * DEG * t },
                JointRot { joint: "calf_r", axis: [1.0, 0.0, 0.0], angle_rad: -90.0 * DEG * t },
                JointRot { joint: "upperarm_l", axis: [0.0, 0.0, 1.0], angle_rad: 50.0 * DEG * t },
                JointRot { joint: "upperarm_r", axis: [0.0, 0.0, 1.0], angle_rad: -50.0 * DEG * t },
            ];
            pose_body_with_rots(body_glb, &rots, alloc)
        }
        SweepMotion::Reaching => {
            let rots = [
                JointRot { joint: "spine_02", axis: [1.0, 0.0, 0.0], angle_rad: 8.0 * DEG * t },
                JointRot { joint: "clavicle_l", axis: [0.0, 1.0, 0.0], angle_rad: -18.0 * DEG * t },
                JointRot { joint: "clavicle_l", axis: [0.0, 0.0, 1.0], angle_rad: -16.0 * DEG * t },
                JointRot { joint: "clavicle_r", axis: [0.0, 1.0, 0.0], angle_rad: 18.0 * DEG * t },
                JointRot { joint: "clavicle_r", axis: [0.0, 0.0, 1.0], angle_rad: 16.0 * DEG * t },
                JointRot { joint: "upperarm_l", axis: [0.0, 1.0, 0.0], angle_rad: -45.0 * DEG * t },
                JointRot { joint: "upperarm_l", axis: [0.0, 0.0, 1.0], angle_rad: -90.0 * DEG * t },
                JointRot { joint: "lowerarm_l", axis: [0.0, 1.0, 0.0], angle_rad: -10.0 * DEG * t },
                JointRot { joint: "upperarm_r", axis: [0.0, 1.0, 0.0], angle_rad: 45.0 * DEG * t },
                JointRot { joint: "upperarm_r", axis: [0.0, 0.0, 1.0], angle_rad: 90.0 * DEG * t },
                JointRot { joint: "lowerarm_r", axis: [0.0, 1.0, 0.0], angle_rad: 10.0 * DEG * t },
            ];
            pose_body_with_rots(body_glb, &rots, alloc)
        }
        SweepMotion::Walking => {
            let s = sin(core::f64::consts::TAU * t);
            let s_pos = s.max(0.0);
            let s_neg = (-s).max(0.0);
            let rots = [
                JointRot { joint: "pelvis", axis: [0.0, 1.0, 0.0], angle_rad: 6.0 * DEG * s },
                JointRot { joint: "spine_02", axis: [0.0, 1.0, 0.0], angle_rad: -10.0 * DEG * s },
                JointRot { joint: "thigh_l", axis: [1.0, 0.0, 0.0], angle_rad: 34.0 * DEG * s },
                JointRot { joint: "calf_l", axis: [1.0, 0.0, 0.0], angle_rad: -(42.0 * s_neg + 10.0 * s_pos) * DEG },
                JointRot { joint: "thigh_r", axis: [1.0, 0.0, 0.0], angle_rad: -34.0 * DEG * s },
                JointRot { joint: "calf_r", axis: [1.0, 0.0, 0.0], angle_rad: -(42.0 * s_pos + 10.0 * s_neg) * DEG },
                JointRot { joint: "upperarm_l", axis: [0.0, 0.0, 1.0], angle_rad: 58.0 * DEG },
                JointRot { joint: "upperarm_l", axis: [1.0, 0.0, 0.0], angle_rad: -24.0 * DEG * s },
                JointRot { joint: "lowerarm_l", axis: [1.0, 0.0, 0.0], angle_rad: (16.0 * s_neg + 6.0) * DEG },
                JointRot { joint: "upperarm_r", axis: [0.0, 0.0, 1.0], angle_rad: -58.0 * DEG },
                JointRot { joint: "upperarm_r", axis: [1.0, 0.0, 0.0], angle_rad: 24.0 * DEG * s },
                JointRot { joint: "lowerarm_r", axis: [1.0, 0.0, 0.0], angle_rad: (16.0 * s_pos + 6.0) * DEG },
            ];
            pose_body_with_rots(body_glb, &rots, alloc)
        }
        SweepMotion::Crouching => {
            let rots = [
                JointRot { joint: "spine_01", axis: [1.0, 0.0, 0.0], angle_rad: -10.0 * DEG * t },
                JointRot { joint: "spine_02", axis: [1.0, 0.0, 0.0], angle_rad: -8.0 * DEG * t },
                JointRot { joint: "thigh_l", axis: [1.0, 0.0, 0.0], angle_rad: 68.0 * DEG * t },
                JointRot { joint: "calf_l", axis: [1.0, 0.0, 0.0], angle_rad: -82.0 * DEG * t },
                JointRot { joint: "thigh_r", axis: [1.0, 0.0, 0.0], angle_rad: 68.0 * DEG * t },
                JointRot { joint: "calf_r", axis: [1.0, 0.0, 0.0], angle_rad: -82.0 * DEG * t },
                JointRot { joint: "foot_l", axis: [1.0, 0.0, 0.0], angle_rad: 14.0 * DEG * t },
                JointRot { joint: "foot_r", axis: [1.0, 0.0, 0.0], angle_rad: 14.0 * DEG * t },
            ];
            pose_body_with_rots(body_glb, &rots, alloc)
        }
        SweepMotion::DeepSquat => {
            let rots = [
                JointRot { joint: "spine_01", axis: [1.0, 0.0, 0.0], angle_rad: -14.0 * DEG * t },
                JointRot { joint: "spine_02", axis: [1.0, 0.0, 0.0], angle_rad: -12.0 * DEG * t },
                JointRot { joint: "thigh_l", axis: [1.0, 0.0, 0.0], angle_rad: 108.0 * DEG * t },
                JointRot { joint: "calf_l", axis: [1.0, 0.0, 0.0], angle_rad: -125.0 * DEG * t },
                JointRot { joint: "thigh_r", axis: [1.0, 0.0, 0.0], angle_rad: 108.0 * DEG * t },
                JointRot { joint: "calf_r", axis: [1.0, 0.0, 0.0], angle_rad: -125.0 * DEG * t },
                JointRot { joint: "foot_l", axis: [1.0, 0.0, 0.0], angle_rad: 24.0 * DEG * t },
                JointRot { joint: "foot_r", axis: [1.0, 0.0, 0.0], angle_rad: 24.0 * DEG * t },
            ];
            pose_body_with_rots(body_glb, &rots, alloc)
        }
        SweepMotion::RifleAim => {
            // Exact match to `CanonicalPose::RifleAim` in `psd.rs`, smoothly interpolated by `t`.
            let rots = rifle_aim_rotations(t);
            pose_body_with_rots(body_glb, &rots, alloc)
        }
    }
}

// Host queries only use closest points. Expand the indexed host corners locally so building
// all host BVHs visits each host triangle once, without copying the garment for each pocket.
fn host_collider<'a>(
    positions: &[Vec3],
    triangles: &[[u32; 3]],
    scratch: Alloc<'a>,
) -> Result<MeshCollider<'a>, ClothError> {
    if triangles.is_empty() || triangles.len() > crate::MAX_ELEMENTS / 3 {
        return Err(Invalid("sweep host triangle count"));
    }
    let mut corners = Scratch::new(scratch);
    let mut local = Scratch::new(scratch);
    for tri in triangles {
        // The triangle limit above leaves room for both remaining corner IDs.
        let base = crate::checked_int::<u32, _>(corners.len(), Invalid("sweep host corner id"))?;
        for &vertex in tri {
            push(&mut corners, *positions.get(idx(vertex)).ok_or(Invalid("sweep host vertex"))?)?;
        }
        push(&mut local, [base, base + 1, base + 2])?;
    }
    MeshCollider::build(corners.as_slice(), local.as_slice(), false, scratch)
}

/// Sweep a garment through all requested articulated motions and flag the exact first failing
/// frame for body penetration, lining/layer breakthrough, or pocket pull-away.
pub fn pose_sweep_check<'a>(
    garment: &GarmentMesh<'_>,
    weights: &SkinnedWeights<'_>,
    body_glb: &LoadedGlb<'_>,
    morph_deltas: &[(&[Vec3], f64)],
    opts: PoseSweepOpts<'a, '_, '_>,
) -> Result<PoseSweepReport, ClothError> {
    pose_sweep_check_planted(garment, weights, body_glb, morph_deltas, opts, NoPlant)
}

/// Planted-bug seam entry point for [`pose_sweep_check`].
pub fn pose_sweep_check_planted<'a>(
    garment: &GarmentMesh<'_>,
    weights: &SkinnedWeights<'_>,
    body_glb: &LoadedGlb<'_>,
    morph_deltas: &[(&[Vec3], f64)],
    opts: PoseSweepOpts<'a, '_, '_>,
    plant: impl Planted<PoseSweepPlant>,
) -> Result<PoseSweepReport, ClothError> {
    let geometry = garment.get();
    let n_verts = geometry.positions.len();
    let n_tris = geometry.triangles.len();
    let scratch = opts.scratch;

    if opts.frames_per_motion == 0 || opts.motions.is_empty() {
        return Err(Invalid("empty motion sweep"));
    }
    if opts.motions.len() > crate::MAX_ITERATIONS / idx(opts.frames_per_motion) {
        return Err(Invalid("motion sweep frame limit"));
    }
    if opts.max_lining_breakthrough < Length::ZERO || opts.max_pocket_pull_away < Length::ZERO {
        return Err(Invalid("negative sweep tolerance"));
    }
    if n_tris == 0 || !valid_mesh(&geometry.positions, &geometry.triangles)
        || !geometry.positions.iter().copied().all(contact_point_valid)
        || geometry.tri_layer.len() != n_tris || geometry.tri_panel.len() != n_tris
    {
        return Err(Invalid("sweep garment mesh or triangle columns"));
    }
    if body_glb.get().triangles.is_empty() || !valid_mesh(&body_glb.get().positions, &body_glb.get().triangles) {
        return Err(Invalid("sweep body mesh"));
    }
    check_skin(n_verts, &weights.get().joints_0, &weights.get().weights_0, body_glb.get().joints.len())?;
    for &(deltas, weight) in morph_deltas {
        if deltas.len() != n_verts || !weight.is_finite() || !deltas.iter().copied().all(finite_point) {
            return Err(Invalid("sweep morph target"));
        }
    }

    // Dense panel IDs let every pass use the same triangle and anchor adjacency.
    #[derive(Clone, Copy)]
    struct PocketAnchor {
        vertex: u32,
        pocket_panel: u16,
        rest_dist_m: f64,
    }
    let mut panel_tris = Scratch::new(scratch);
    let mut patches = Scratch::new(scratch);
    let mut anchors = Scratch::new(scratch);
    let mut names = Scratch::new(scratch);
    for (i, pm) in geometry.panels.iter().enumerate() {
        if usize::from(pm.id) != i {
            return Err(Invalid("sweep panel id"));
        }
        push(&mut panel_tris, Scratch::new(scratch))?;
        push(&mut patches, Scratch::new(scratch))?;
        push(&mut anchors, Scratch::new(scratch))?;
        if pm.kind == PanelKind::PatternPiece {
            push(&mut names, (pm.name, pm.id))?;
        }
    }
    names.as_mut_slice().sort_unstable();
    let mut host_ids = Scratch::new(scratch);
    for pm in geometry.panels.iter() {
        if pm.kind == PanelKind::SurfacePatch {
            let name = pm.host_panel.ok_or(Invalid("missing sweep patch host"))?;
            let i = names.as_slice().partition_point(|&(n, _)| n < name);
            let host = names.as_slice().get(i).filter(|entry| entry.0 == name).ok_or(Invalid("unknown sweep patch host"))?.1;
            if names.as_slice().get(i + 1).is_some_and(|&(n, _)| n == name) {
                return Err(Invalid("ambiguous sweep patch host"));
            }
            let group = patches.as_mut_slice().get_mut(usize::from(host)).ok_or(Invalid("sweep host panel"))?;
            if group.as_slice().is_empty() {
                push(&mut host_ids, host)?;
            }
            push(group, pm.id)?;
        }
    }
    let mut vert_panel = Scratch::new(scratch);
    let mut seen_patch = Scratch::new(scratch);
    for _ in 0..n_verts {
        push(&mut vert_panel, None)?;
        push(&mut seen_patch, None)?;
    }
    let mut tri_kind = Scratch::new(scratch);
    let mut layers = [false; 256];
    for ((&tri, &pid), &layer) in geometry.triangles.iter().zip(geometry.tri_panel.iter()).zip(geometry.tri_layer.iter()) {
        let pm = geometry.panels.get(usize::from(pid)).ok_or(Invalid("sweep triangle panel"))?;
        push(&mut tri_kind, pm.kind)?;
        if pm.kind == PanelKind::PatternPiece {
            *layers.get_mut(usize::from(layer)).ok_or(Invalid("sweep layer"))? = true;
        }
        if !host_ids.as_slice().is_empty() {
            push(panel_tris.as_mut_slice().get_mut(usize::from(pid)).ok_or(Invalid("sweep panel triangles"))?, tri)?;
        }
        for v in tri {
            vert_panel.as_mut_slice().get_mut(idx(v)).ok_or(Invalid("sweep vertex panel"))?.get_or_insert(pid);
        }
    }
    for &hid in host_ids.as_slice().iter() {
        let h = usize::from(hid);
        let host_tris = panel_tris.as_slice().get(h).ok_or(Invalid("sweep host triangles"))?;
        let host = host_collider(&geometry.positions, host_tris.as_slice(), scratch)?;
        let host_anchors = anchors.as_mut_slice().get_mut(h).ok_or(Invalid("sweep host anchors"))?;
        for &patch in patches.as_slice().get(h).ok_or(Invalid("sweep host patches"))?.as_slice().iter() {
            let patch_tris = panel_tris.as_slice().get(usize::from(patch)).ok_or(Invalid("sweep patch triangles"))?;
            for tri in patch_tris.as_slice().iter() {
                for &v in tri {
                    let i = idx(v);
                    let seen = seen_patch.as_mut_slice().get_mut(i).ok_or(Invalid("sweep patch vertex"))?;
                    if seen.replace(patch) == Some(patch) {
                        continue;
                    }
                    let p = *geometry.positions.get(i).ok_or(Invalid("sweep patch position"))?;
                    let rest_dist_m = host.query(p).signed_dist.abs();
                    if !rest_dist_m.is_finite() || rest_dist_m == f64::MAX {
                        return Err(Invalid("sweep pocket rest distance"));
                    }
                    push(host_anchors, PocketAnchor { vertex: v, pocket_panel: patch, rest_dist_m })?;
                }
            }
        }
    }

    let check_body = !plant.has(PoseSweepPlant::IgnoreBodyPenetration);
    let check_breakthrough = !plant.has(PoseSweepPlant::IgnoreLayerBreakthrough);
    let check_pocket = !plant.has(PoseSweepPlant::IgnorePocketPullAway);

    let min_body_clear_m = opts.min_body_clearance.as_m();
    let max_breakthrough_m = opts.max_lining_breakthrough.as_m();
    let max_pocket_pull_m = opts.max_pocket_pull_away.as_m();

    let mut summaries = Scratch::new(opts.alloc);
    let mut overall_first_failure: Option<PoseSweepHit> = None;

    let mut posed_garment = Scratch::new(scratch);
    for _ in 0..n_verts {
        push(&mut posed_garment, Vec3::ZERO)?;
    }
    let mut outer_tris = Scratch::new(scratch);
    let mut outer_orig_idx = Scratch::new(scratch);

    for &motion in opts.motions.iter() {
        let mut motion_first_failure: Option<PoseSweepHit> = None;
        let mut worst_body_clearance_mm = f64::INFINITY;
        let mut worst_breakthrough_mm = 0.0f64;
        let mut worst_pocket_pull_away_mm = 0.0f64;

        for frame in 1..=opts.frames_per_motion {
            let phase = f64::from(frame) / f64::from(opts.frames_per_motion);
            let posed_body = pose_body_at(body_glb, motion, phase, scratch)?;

            // Skin every garment vertex with exact LBS (+ phase-scaled morph_deltas).
            let influences = weights.get().joints_0.iter().zip(weights.get().weights_0.iter());
            let vertices = posed_garment.as_mut_slice().iter_mut().zip(geometry.positions.iter());
            for (i, ((posed, &position), (&joints, &blend))) in vertices.zip(influences).enumerate() {
                let mut p_bind = position;
                for &(deltas, w) in morph_deltas.iter() {
                    let delta = *deltas.get(i).ok_or(Invalid("sweep morph vertex"))?;
                    p_bind = p_bind + delta * (w * phase);
                }
                *posed = lbs_point(p_bind, joints, blend, &posed_body.get().skin_mats)?;
                if !contact_point_valid(*posed) {
                    return Err(Invalid("posed garment exceeds contact coordinate range"));
                }
            }

            let mut frame_failure: Option<PoseSweepHit> = None;

            // --- Check A: Body Penetration ---
            if check_body {
                let body_col = MeshCollider::build(&posed_body.get().positions, &body_glb.get().triangles, false, scratch)?;
                let mut worst_pen_sd = f64::INFINITY;
                let mut worst_pen_hit: Option<PoseSweepHit> = None;
                for (vi, (&p, &panel)) in posed_garment.as_slice().iter().zip(vert_panel.as_slice().iter()).enumerate() {
                    let Some(panel_id) = panel else { continue };
                    let q = body_col.query(p);
                    if q.signed_dist == f64::MAX {
                        return Err(Invalid("missing sweep body contact"));
                    }
                    let sd_mm = q.signed_dist * 1000.0;
                    if !sd_mm.is_finite() {
                        return Err(Invalid("sweep body distance"));
                    }
                    if sd_mm < worst_body_clearance_mm {
                        worst_body_clearance_mm = sd_mm;
                    }
                    if q.signed_dist < min_body_clear_m && q.signed_dist < worst_pen_sd {
                        worst_pen_sd = q.signed_dist;
                        let depth_m = (min_body_clear_m - q.signed_dist).max(-q.signed_dist);
                        worst_pen_hit = Some(PoseSweepHit {
                            motion,
                            frame,
                            phase,
                            position: p,
                            kind: SweepFailureKind::BodyPenetration {
                                depth: checked_length(depth_m).ok_or(Invalid("sweep depth outside length range"))?,
                                vertex: crate::checked_int::<u32, _>(vi, Invalid("sweep penetration vertex id"))?,
                                panel_id,
                            },
                        });
                    }
                }
                if frame_failure.is_none() {
                    frame_failure = worst_pen_hit;
                }
            }

            // --- Check B: Lining & Inner-Layer Breakthrough through Outer Shell ---
            if check_breakthrough {
                let mut worst_bt_m = 0.0f64;
                let mut worst_bt_hit: Option<PoseSweepHit> = None;
                let point = |v| posed_garment.as_slice().get(idx(v)).copied().ok_or(Invalid("sweep layer vertex"));
                let triangles = geometry.triangles.iter().zip(geometry.tri_layer.iter()).zip(tri_kind.as_slice().iter());
                for (outer_layer, &present) in (0u8..=u8::MAX).zip(layers.iter()) {
                    if !present {
                        continue;
                    }
                    outer_tris.clear();
                    outer_orig_idx.clear();
                    let is_inner = |layer, kind| {
                        (kind == PanelKind::PatternPiece && layer < outer_layer)
                            || (kind == PanelKind::RimLining && layer == outer_layer)
                    };
                    let mut has_inner = false;
                    for (ti, ((&tri, &layer), &kind)) in triangles.clone().enumerate() {
                        if layer == outer_layer && kind == PanelKind::PatternPiece {
                            push(&mut outer_tris, tri)?;
                            push(&mut outer_orig_idx, crate::checked_int::<u32, _>(ti, Invalid("sweep outer triangle id"))?)?;
                        }
                        has_inner |= is_inner(layer, kind);
                    }
                    if !has_inner {
                        continue;
                    }

                    let outer_col = MeshCollider::build(posed_garment.as_slice(), outer_tris.as_slice(), false, scratch)?;
                    let mut sample = [(0u32, Vec3::ZERO, [0.0f64; 3], 0.0f64); 1];

                    for (inner_ti, ((&[ia, ib, ic], &inner_layer), &inner_kind)) in triangles.clone().enumerate() {
                        if !is_inner(inner_layer, inner_kind) {
                            continue;
                        }
                        let (pa, pb, pc) = (point(ia)?, point(ib)?, point(ic)?);
                        let centroid = (pa + pb + pc) * (1.0 / 3.0);

                        for probe in [centroid, pa, pb, pc] {
                            let found = outer_col.nearest_surface_samples(probe, &mut sample);
                            if found == 0 {
                                return Err(Invalid("missing sweep outer surface"));
                            }
                            let [(local_outer_ti, cp, _bary, _d2)] = sample;
                            let &[oa, ob, oc] = outer_tris.as_slice().get(idx(local_outer_ti)).ok_or(Invalid("sweep outer triangle"))?;
                            let (opa, opb, opc) = (point(oa)?, point(ob)?, point(oc)?);
                            let Some(n_out) = (opb - opa).cross(opc - opa).normalized() else {
                                return Err(Invalid("degenerate sweep outer surface"));
                            };
                            let diff = probe - cp;
                            let dn = diff.dot(n_out);
                            if !dn.is_finite() {
                                return Err(Invalid("sweep breakthrough distance"));
                            }
                            if dn <= 0.0 || dn >= 0.060 {
                                continue;
                            }
                            // Lateral projection guard: reject points past open hems/collars where
                            // closest point clamps to a boundary edge with large tangential offset.
                            let tang = diff - n_out * dn;
                            let dt = tang.length();
                            let max_dt = 0.004_f64.max(dn * 0.45);
                            if dt > max_dt {
                                continue;
                            }
                            let bt_mm = dn * 1000.0;
                            if bt_mm > worst_breakthrough_mm {
                                worst_breakthrough_mm = bt_mm;
                            }
                            if dn > max_breakthrough_m && dn > worst_bt_m {
                                worst_bt_m = dn;
                                let &orig_outer_ti = outer_orig_idx.as_slice().get(idx(local_outer_ti)).ok_or(Invalid("sweep outer id"))?;
                                let &inner_panel = geometry.tri_panel.get(inner_ti).ok_or(Invalid("sweep inner panel"))?;
                                let &outer_panel = geometry.tri_panel.get(idx(orig_outer_ti)).ok_or(Invalid("sweep outer panel"))?;
                                worst_bt_hit = Some(PoseSweepHit {
                                    motion,
                                    frame,
                                    phase,
                                    position: probe,
                                    kind: SweepFailureKind::LayerBreakthrough {
                                        inner_layer,
                                        outer_layer,
                                        breakthrough: checked_length(dn)
                                            .ok_or(Invalid("sweep breakthrough outside length range"))?,
                                        inner_tri: crate::checked_int::<u32, _>(inner_ti, Invalid("sweep inner triangle id"))?,
                                        outer_tri: orig_outer_ti,
                                        inner_panel,
                                        outer_panel,
                                    },
                                });
                            }
                        }
                    }
                }
                if frame_failure.is_none() {
                    frame_failure = worst_bt_hit;
                }
            }

            // --- Check C: Pocket / Surface-Patch Pull-Away from Host Panel ---
            if check_pocket && !host_ids.as_slice().is_empty() {
                let mut worst_pull_m = 0.0f64;
                let mut worst_pull_hit: Option<PoseSweepHit> = None;
                for &hid in host_ids.as_slice().iter() {
                    let h = usize::from(hid);
                    let host_tris = panel_tris.as_slice().get(h).ok_or(Invalid("sweep posed host triangles"))?;
                    let posed_host_col = host_collider(posed_garment.as_slice(), host_tris.as_slice(), scratch)?;
                    for anchor in anchors.as_slice().get(h).ok_or(Invalid("sweep posed host anchors"))?.as_slice().iter() {
                        let &p = posed_garment.as_slice().get(idx(anchor.vertex)).ok_or(Invalid("sweep posed patch vertex"))?;
                        let posed_dist_m = posed_host_col.query(p).signed_dist.abs();
                        if !posed_dist_m.is_finite() || posed_dist_m == f64::MAX {
                            return Err(Invalid("sweep posed pocket distance"));
                        }
                        let pull_away_m = posed_dist_m - anchor.rest_dist_m;
                        let pull_mm = pull_away_m * 1000.0;
                        if !pull_mm.is_finite() {
                            return Err(Invalid("sweep pocket pull distance"));
                        }
                        if pull_mm > worst_pocket_pull_away_mm {
                            worst_pocket_pull_away_mm = pull_mm;
                        }
                        if pull_away_m > max_pocket_pull_m && pull_away_m > worst_pull_m {
                            worst_pull_m = pull_away_m;
                            worst_pull_hit = Some(PoseSweepHit {
                                motion,
                                frame,
                                phase,
                                position: p,
                                kind: SweepFailureKind::PocketPullAway {
                                    gap: checked_length(posed_dist_m).ok_or(Invalid("posed pocket gap outside length range"))?,
                                    rest_gap: checked_length(anchor.rest_dist_m).ok_or(Invalid("rest pocket gap outside length range"))?,
                                    pocket_vertex: anchor.vertex,
                                    pocket_panel: anchor.pocket_panel,
                                    host_panel: hid,
                                },
                            });
                        }
                    }
                }
                if frame_failure.is_none() {
                    frame_failure = worst_pull_hit;
                }
            }

            if motion_first_failure.is_none() {
                motion_first_failure = frame_failure;
            }
        }

        if !check_body {
            worst_body_clearance_mm = 0.0;
        }
        if overall_first_failure.is_none() {
            overall_first_failure = motion_first_failure;
        }
        let passed = motion_first_failure.is_none();
        push(
            &mut summaries,
            MotionSweepSummary {
                motion,
                frames_checked: opts.frames_per_motion,
                first_failure: motion_first_failure,
                worst_body_clearance_mm,
                worst_breakthrough_mm,
                worst_pocket_pull_away_mm,
                passed,
            },
        )?;
    }

    let passed = overall_first_failure.is_none();
    Ok(PoseSweepReport {
        summaries: summaries.into_vec(),
        first_failure: overall_first_failure,
        passed,
    })
}
