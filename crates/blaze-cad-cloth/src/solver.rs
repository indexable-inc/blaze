//! Deterministic pure-Rust XPBD + Anisotropic Continuum Membrane + Bridson/Bergou Isometric
//! Dihedral Bending cloth physics engine.
//!
//! Two-stage garment tailoring pipeline:
//! 1. **Stage 1 (Sewing & Topological Welding)**: Gently pulls matched 2D seam vertex pairs
//!    together under reduced gravity while maintaining membrane/bending/body-contact stability,
//!    records `max_pre_weld_gap`, and then **topologically welds** every sewn seam via deterministic
//!    union-find (rebuilding cross-seam bending hinges so fabric drapes smoothly across seams!).
//! 2. **Stage 2 (Physical Gravity Drape & Settle)**: Full `-9.81 m/s²` gravity with sub-stepped
//!    XPBD anisotropic continuum membrane (`E_uu`, `E_vv`, `E_uv`), exact isometric dihedral
//!    bending, elastic gathering, unified body + boots + Blaze-CAD solid + inner-layer contact
//!    with Coulomb friction, and deterministic spatial-hash cloth self-collision.

#![blaze::sans_io]

use blaze_cad_field::Scratch;
use blaze_int::idx;
use blaze_math::{Vec3, atan2, sqrt};
use blaze_own::Alloc;
use blaze_units::Length;

use crate::collider::UnifiedCollider;
use crate::ipc::{IpcOpts, cell_coord, project_ipc_barriers};
use crate::mesh2d::Mesh2DError::InvalidTopology;
use crate::mesh2d::{ClothColumns, ClothMesh, Mesh2DError, rebuild_bending_hinges, recompute_normals};
use crate::pattern::PatternSet;
use crate::remesh::{RemeshOpts, adaptive_refine_cloth};
use crate::push;

/// Simulation parameters for [`simulate_garment`].
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Debug, Default)]
pub struct SolverOpts {
    /// Time step in seconds per outer frame (`1/60` s default).
    pub frame_dt: f64 = 1.0 / 60.0,
    /// Number of XPBD sub-steps per frame (`4` gives `dt = 1/240` s).
    pub substeps: u32 = 4,
    /// Number of Gauss-Seidel constraint projection sweeps per sub-step.
    pub iterations: u32 = 4,
    /// Number of sewing frames (Stage 1) before topological seam welding.
    pub sewing_frames: u32 = 45,
    /// Number of physical gravity settle frames (Stage 2) after welding.
    pub settle_frames: u32 = 65,
    /// Gravity acceleration along `Y` (`-9.81 m/s²` in glTF Y-up).
    pub gravity_y: f64 = -9.81,
    /// Gravity multiplier during Stage 1 sewing (low gravity keeps panels aligned while closing).
    pub sewing_gravity_scale: f64 = 0.20,
    /// Per-substep velocity damping (`0.985..=0.996`) for smooth static equilibrium.
    pub velocity_damping: f64 = 0.988,
    /// Extra air clearance margin added on top of `fabric.thickness * 0.5` against colliders.
    pub contact_margin: Length = Length::nm(1_800_000),
    /// Self-collision minimum separation distance between non-adjacent cloth vertices.
    pub self_collision_radius: Length = Length::nm(3_500_000),
    /// Enable deterministic spatial-hash self-collision during Stage 2 settle.
    pub self_collision: bool = true,
    /// Enable smooth $C^2$ Codimensional IPC (VT + EE) barriers & CCD step clamping in Stage 2.
    pub use_ipc: bool = true,
    /// C-IPC barrier activation distance $\hat{d}$ (default `2.8 mm`).
    pub ipc_d_hat: Length = Length::nm(2_800_000),
    /// Enable mid-settle ARCSim curvature/compression adaptive refinement & fold-ridge edge flips.
    pub adaptive_remesh: bool = false,
    /// Maximum interior edges split during mid-settle adaptive refinement (default `220`).
    pub remesh_max_splits: u32 = 220,
    /// Enable Chebyshev acceleration over inner XPBD constraint iterations (faster convergence to
    /// inextensible woven canvas/twill buckling!).
    pub chebyshev_omega: f64 = 0.92,
    /// Hard warp/weft tensile strain limit (`1.018` = max 1.8% stretch before buckling).
    pub max_tensile_strain: f64 = 1.018,
    /// Maximum displacement per seam-pull projection (metres) to avoid violent overshoot.
    pub max_seam_pull: Length = Length::nm(18_000_000),
    /// Velocity threshold (`m/s`) for early static equilibrium convergence in Stage 2.
    pub settle_vel_eps: f64 = 0.008,
}

/// Telemetry returned by [`simulate_garment`] for automated engineering checks.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct SimReport {
    /// Maximum distance across any sewn vertex pair immediately prior to topological welding.
    pub max_pre_weld_gap: Length,
    /// Number of welded seam vertex pairs.
    pub welded_pairs: u32,
    /// Number of Stage 2 settle frames actually executed (may stop early at static equilibrium).
    pub settle_frames_run: u32,
    /// Maximum vertex speed at end of settle (`m/s`).
    pub final_max_speed: f64,
    /// Minimum signed clearance against the collider after final projection (metres).
    pub min_clearance_m: f64,
    /// Cumulative C-IPC Vertex-Triangle contacts resolved during Stage 2.
    pub ipc_vt_contacts: u32,
    /// Cumulative C-IPC Edge-Edge contacts resolved during Stage 2.
    pub ipc_ee_contacts: u32,
    /// Interior edges flipped to align with 3D fold ridges during adaptive remeshing.
    pub remesh_edges_flipped: u32,
    /// Interior edges adaptively split at high curvature / buckling compression during remeshing.
    pub remesh_edges_split: u32,
}

/// Finding returned by [`seam_alignment_check`] when a seam is crossed/reversed in 3D pre-sewing
/// placement (`reversed` flag should be flipped!).
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct SeamAlignmentFinding {
    pub seam: &'static str,
    pub mean_gap: Length,
    pub reversed_mean_gap: Length,
}

/// Deterministic check verifying that every seam in `mesh` is uncrossed in its initial 3D wrapped
/// placement (i.e. endpoint pairing is closer in its authored direction than reversed).
/// Both gaps are negative for invalid pair order, indices or unrepresentable gaps.
pub fn seam_alignment_check(mesh: &ClothMesh<'_>, patterns: &PatternSet<'_>) -> Result<(), SeamAlignmentFinding> {
    // Builders group pairs by seam, skipping seams outside the selected layer.
    let mut pairs = mesh.get().seam_pairs.as_slice();
    if pairs.len() > crate::MAX_ELEMENTS {
        return Err(SeamAlignmentFinding {
            seam: "seam pair limit exceeded",
            mean_gap: Length::nm(-1),
            reversed_mean_gap: Length::nm(-1),
        });
    }
    let mut previous = None;
    while let Some(first) = pairs.first() {
        let seam = patterns.get().seams.get(idx(first.seam_idx));
        // Negative gaps distinguish malformed data from a reversed seam.
        let invalid = SeamAlignmentFinding {
            seam: seam.map_or("invalid seam index", |s| s.name),
            mean_gap: Length::nm(-1),
            reversed_mean_gap: Length::nm(-1),
        };
        let seam = seam.ok_or(invalid)?;
        if previous.is_some_and(|prev| prev >= first.seam_idx) {
            return Err(invalid);
        }
        previous = Some(first.seam_idx);
        let count = pairs.iter().take_while(|p| p.seam_idx == first.seam_idx).count();
        let group = pairs.get(..count).ok_or(invalid)?;
        pairs = pairs.get(count..).ok_or(invalid)?;
        let mut sum_cur = 0.0;
        let mut sum_rev = 0.0;
        for (pair, rev) in group.iter().zip(group.iter().rev()) {
            let a = *mesh.get().init_pos.get(idx(pair.a)).ok_or(invalid)?;
            let b = *mesh.get().init_pos.get(idx(pair.b)).ok_or(invalid)?;
            let br = *mesh.get().init_pos.get(idx(rev.b)).ok_or(invalid)?;
            if !solver_point(a) || !solver_point(b) || !solver_point(br) {
                return Err(invalid);
            }
            sum_cur += (a - b).length();
            sum_rev += (a - br).length();
        }
        let count = f64::from(crate::checked_int::<u32, _>(count, invalid)?);
        let mean_cur = sum_cur / count;
        let mean_rev = sum_rev / count;
        if !(mean_cur * 1e9 < 9.223_372_036_854_775e18 && mean_rev * 1e9 < 9.223_372_036_854_775e18) {
            return Err(invalid);
        }
        if mean_rev + 0.015 < mean_cur {
            return Err(SeamAlignmentFinding {
                seam: seam.name,
                mean_gap: Length::m(mean_cur),
                reversed_mean_gap: Length::m(mean_rev),
            });
        }
    }
    Ok(())
}

#[inline]
fn representative(mesh: &ClothColumns, vertex: u32) -> Result<usize, Mesh2DError> {
    mesh.weld_rep.get(idx(vertex)).copied().map(idx).ok_or(InvalidTopology)
}

// Leave headroom for products of gradients, squared norms and inverse masses.
// Coordinates are in metres and the seam-gap output is in i64 nanometres.
fn solver_point(p: Vec3) -> bool {
    p.x.abs() <= 1e9 && p.y.abs() <= 1e9 && p.z.abs() <= 1e9
}

fn validate_constraints(mesh: &ClothMesh<'_>, patterns: &PatternSet<'_>) -> Result<(), Mesh2DError> {
    let columns = mesh.get();
    if [columns.pins.len(), columns.internal_stitches.len(), columns.elastics.len(), columns.hinges.len()]
        .iter().any(|&count| count > crate::MAX_ELEMENTS)
    {
        return Err(Mesh2DError::SizeOverflow);
    }
    columns.validate_topology(patterns)?;
    let n = columns.pos.len();
    if n == 0 || columns.pins.iter().any(|p| idx(p.vertex) >= n)
        || columns.internal_stitches.iter().any(|s| idx(s.host_vert) >= n || idx(s.sub_vert) >= n)
        || columns.elastics.iter().any(|e| idx(e.a) >= n || idx(e.b) >= n)
        || columns.hinges.iter().any(|h| [h.v0, h.v1, h.v2, h.v3].iter().any(|&v| idx(v) >= n))
    {
        return Err(InvalidTopology);
    }
    let physical = |x: f64| (0.0..=1e20).contains(&x);
    if columns.pos.iter().chain(columns.init_pos.iter()).any(|&p| !solver_point(p))
        || columns.rest_uv_m.iter().any(|p| !(p.x.abs() <= 1e9 && p.y.abs() <= 1e9))
        || columns.inv_mass.iter().any(|&w| w != 0.0 && !(1e-20..=1e20).contains(&w))
        || columns.pins.iter().any(|p| !p.stiffness.is_finite() || !solver_point(p.target))
        || columns.internal_stitches.iter().any(|s| !(s.normal_offset_m.abs() <= 1e9))
        || columns.elastics.iter().any(|e| !physical(e.rest_len))
        || columns.hinges.iter().any(|h| !physical(h.stiffness) || !physical(h.rest_angle.abs()))
        || columns.tri_dm_inv.iter().any(|d| d.iter().any(|x| !physical(x.abs())))
        || columns.tri_rest_area.iter().any(|&a| a <= 0.0 || !physical(a))
        || patterns.get().fabrics.iter().any(|f| f.thickness.as_nm() < 0
            || !physical(f.friction) || !physical(f.bending_stiffness)
            || !physical(f.weft_stiffness) || !physical(f.warp_stiffness) || !physical(f.shear_stiffness))
    {
        return Err(Mesh2DError::InvalidInput { what: "cloth material or constraint" });
    }
    Ok(())
}

/// Run Stage 1 (sewing + topological weld) and Stage 2 (full-gravity physical drape + self-collision)
/// on `mesh` against `collider`. Bit-for-bit deterministic.
pub fn simulate_garment<'a>(
    mesh: &mut ClothMesh<'a>,
    patterns: &PatternSet<'_>,
    collider: &UnifiedCollider<'_, '_>,
    opts: SolverOpts,
    scratch: Alloc<'_>,
    cad_scratch: &mut Scratch<'_>,
) -> Result<SimReport, Mesh2DError> {
    // Bound the product too, since individually reasonable counts can multiply
    // into billions of whole-mesh constraint sweeps.
    let frames = opts.sewing_frames.saturating_add(opts.settle_frames);
    let sweeps = frames.saturating_mul(opts.substeps.max(1)).saturating_mul(opts.iterations.max(1));
    if idx(frames.max(opts.substeps).max(opts.iterations)) > crate::MAX_ITERATIONS
        || sweeps > 262_144
        || (opts.adaptive_remesh && idx(opts.remesh_max_splits) > crate::MAX_ELEMENTS)
    {
        return Err(Mesh2DError::InvalidInput { what: "cloth solver work budget" });
    }
    validate_constraints(mesh, patterns)?;
    let dt = opts.frame_dt / f64::from(opts.substeps.max(1));
    if !(1e-9..=1e9).contains(&dt) || !(0.0..=1.0).contains(&opts.velocity_damping)
        || !opts.chebyshev_omega.is_finite() || !(opts.max_tensile_strain >= 1.0 && opts.max_tensile_strain.is_finite())
        || !(opts.gravity_y.abs() <= 1e9 && opts.sewing_gravity_scale.abs() <= 1e9)
        || !(opts.settle_vel_eps.is_finite() && opts.settle_vel_eps >= 0.0)
        || opts.contact_margin.as_nm() < 0 || opts.max_seam_pull.as_nm() < 0
        || opts.self_collision_radius.as_nm() < 0 || (opts.use_ipc && opts.ipc_d_hat.as_nm() <= 0)
        || collider.mesh_offsets.iter().any(|off| !(off.abs() <= 1e9))
    {
        return Err(Mesh2DError::InvalidInput { what: "cloth solver options" });
    }
    let mut prev_pos = crate::Scratch::new(scratch);
    let mut vel = crate::Scratch::new(scratch);
    for &p in mesh.get().pos.iter() {
        push(&mut prev_pos, p)?;
        push(&mut vel, Vec3::ZERO)?;
    }

    let margin_m = opts.contact_margin.as_m();

    // Ensure initial wrapped positions start strictly outside the body/boots collider.
    project_collider_initial(mesh, patterns, collider, margin_m, cad_scratch)?;
    for (prev, &p) in prev_pos.as_mut_slice().iter_mut().zip(mesh.get().pos.iter()) {
        *prev = p;
    }

    // ==================== STAGE 1: PROGRESSIVE SEWING ====================
    for frame in 0..opts.sewing_frames {
        if !mesh.get().internal_stitches.is_empty() {
            recompute_normals(mesh)?;
        }
        let sew_alpha = (f64::from(frame + 1) / f64::from(opts.sewing_frames.max(1))).clamp(0.0, 1.0);
        for _ in 0..opts.substeps.max(1) {
            integrate_predict(mesh, prev_pos.as_mut_slice(), vel.as_mut_slice(), dt, opts.gravity_y * opts.sewing_gravity_scale)?;
            for _ in 0..opts.iterations.max(1) {
                project_pins(mesh, true)?;
                project_seams(mesh, sew_alpha, opts.max_seam_pull.as_m())?;
                project_internal_stitches(mesh)?;
                project_elastics(mesh)?;
                project_continuum_membrane(mesh, patterns, dt, 0.75, opts.max_tensile_strain)?;
                project_dihedral_bending(mesh, dt, 0.50)?;
            }
            project_collider(mesh, patterns, collider, prev_pos.as_slice(), margin_m, true, cad_scratch)?;
            update_velocities(mesh, prev_pos.as_slice(), vel.as_mut_slice(), dt, 0.92)?;
        }
    }

    // Measure seam closure before topological welding.
    let mut max_gap = 0.0f64;
    for pair in mesh.get().seam_pairs.iter() {
        if pair.weld {
            let ra = representative(mesh.get(), pair.a)?;
            let rb = representative(mesh.get(), pair.b)?;
            let d = (*mesh.get().pos.get(ra).ok_or(InvalidTopology)? - *mesh.get().pos.get(rb).ok_or(InvalidTopology)?).length();
            if !(d * 1e9 < 9.223_372_036_854_775e18) {
                return Err(Mesh2DError::InvalidInput { what: "pre-weld seam gap" });
            }
            if d > max_gap {
                max_gap = d;
            }
        }
    }

    // Topologically weld sewn seams via union-find and rebuild cross-seam bending hinges.
    let welded_pairs = weld_seams_topologically(mesh, vel.as_mut_slice(), scratch)?;
    rebuild_bending_hinges(mesh, patterns)?;
    validate_constraints(mesh, patterns)?;

    // Release sewing-only pins, damp velocities smoothly, and seed subtle deterministic
    // Euler-buckling asymmetry (±0.9 mm) on free vertices so compressed vertical/horizontal fabric
    // breaks symmetry cleanly into genuine organic 3D gravity drapery waves!
    for v in vel.as_mut_slice().iter_mut() {
        *v = *v * 0.20;
    }
    recompute_normals(mesh)?;
    let columns = mesh.columns_mut();
    for (i, &rep) in columns.weld_rep.iter().enumerate() {
        if idx(rep) == i && *columns.inv_mass.get(i).ok_or(InvalidTopology)? > 0.0
            && !*columns.is_open_border.get(i).ok_or(InvalidTopology)?
        {
            let uv = *columns.rest_uv_m.get(i).ok_or(InvalidTopology)?;
            let wave = blaze_math::sin(uv.x * 29.0 + uv.y * 17.0) * blaze_math::cos(uv.y * 23.0 - uv.x * 13.0);
            let p = columns.pos.get_mut(i).ok_or(InvalidTopology)?;
            *p = *p + *columns.normals.get(i).ok_or(InvalidTopology)? * (0.0009 * wave);
            *prev_pos.as_mut_slice().get_mut(i).ok_or(InvalidTopology)? = *p;
        }
    }

    // Build adjacency / Chebyshev history buffers for Stage 2 settle.
    let self_r = opts.self_collision_radius.as_m();
    let mut hash_cells = crate::Scratch::new(scratch);
    let mut cheb_prev = crate::Scratch::new(scratch);
    let mut cheb_cur = crate::Scratch::new(scratch);
    for &p in mesh.get().pos.iter() {
        push(&mut cheb_prev, p)?;
        push(&mut cheb_cur, p)?;
    }

    // ==================== STAGE 2: PHYSICAL GRAVITY DRAPE ====================
    let mut settle_frames_run = 0u32;
    let mut final_max_speed = 0.0f64;
    let mut ipc_vt_contacts = 0u32;
    let mut ipc_ee_contacts = 0u32;
    let mut remesh_edges_flipped = 0u32;
    let mut remesh_edges_split = 0u32;
    let rho2 = (opts.chebyshev_omega.clamp(0.0, 0.96)) * (opts.chebyshev_omega.clamp(0.0, 0.96));
    let substeps = opts.substeps.max(1);
    for frame in 0..opts.settle_frames {
        settle_frames_run = frame + 1;
        if !mesh.get().internal_stitches.is_empty() {
            recompute_normals(mesh)?;
        }

        // Mid-settle ARCSim curvature/compression adaptive refinement + fold-ridge edge flips
        // once natural gravity folds have formed.
        if opts.adaptive_remesh && frame == 18 {
            sync_welded_positions(mesh);
            let rep = adaptive_refine_cloth(
                mesh,
                patterns,
                RemeshOpts { max_splits: opts.remesh_max_splits, .. },
                scratch,
            )?;
            validate_constraints(mesh, patterns)?;
            remesh_edges_flipped += rep.edges_flipped;
            remesh_edges_split += rep.edges_split;
            for &p in mesh.get().pos.iter().skip(prev_pos.len()) {
                push(&mut prev_pos, p)?;
                push(&mut vel, Vec3::ZERO)?;
                push(&mut cheb_prev, p)?;
                push(&mut cheb_cur, p)?;
            }
        }

        // Ramp gravity smoothly over first 10 settle frames to avoid shock bounce.
        let grav_ramp = (f64::from(frame + 1) / 10.0).min(1.0);
        let gy = opts.gravity_y * grav_ramp;
        // Smoothly taper Chebyshev acceleration down to 0 over the final 25 frames and apply
        // stronger final-phase velocity damping so seams & folds settle to true static equilibrium!
        let frames_left = opts.settle_frames.saturating_sub(frame);
        let cheb_fade = (f64::from(frames_left) / 25.0).clamp(0.0, 1.0);
        let eff_rho2 = rho2 * cheb_fade * cheb_fade;
        let in_final_polish = frames_left <= 10;
        let eff_damp = if in_final_polish { opts.velocity_damping.min(0.955) } else { opts.velocity_damping };
        for sub in 0..substeps {
            integrate_predict(mesh, prev_pos.as_mut_slice(), vel.as_mut_slice(), dt, gy)?;
            let iters = opts.iterations.max(1);
            let mut omega = 1.0f64;
            for iter in 0..iters {
                if eff_rho2 > 0.01 {
                    for (cur, &p) in cheb_cur.as_mut_slice().iter_mut().zip(mesh.get().pos.iter()) {
                        *cur = p;
                    }
                }
                project_pins(mesh, false)?;
                project_internal_stitches(mesh)?;
                project_elastics(mesh)?;
                project_continuum_membrane(mesh, patterns, dt, 1.0, opts.max_tensile_strain)?;
                project_dihedral_bending(mesh, dt, 1.0)?;
                // Deterministic Chebyshev acceleration (Wang 2015): boosts global inextensibility
                // across woven canvas/twill without destabilizing Gauss-Seidel!
                if eff_rho2 > 0.01 {
                    if iter == 0 {
                        omega = 1.0;
                    } else if iter == 1 {
                        omega = 2.0 / (2.0 - eff_rho2);
                    } else {
                        omega = 4.0 / (4.0 - eff_rho2 * omega);
                    }
                    let w_safe = omega.clamp(1.0, 1.45);
                    if iter >= 2 && w_safe > 1.001 {
                        let mesh = mesh.columns_mut();
                        for (i, &rep) in mesh.weld_rep.iter().enumerate() {
                            if idx(rep) == i && *mesh.inv_mass.get(i).ok_or(InvalidTopology)? > 0.0 {
                                let prev = *cheb_prev.as_slice().get(i).ok_or(InvalidTopology)?;
                                let p = mesh.pos.get_mut(i).ok_or(InvalidTopology)?;
                                let delta = *p - prev;
                                if delta.dot(delta) < 0.008 * 0.008 {
                                    *p = prev + delta * w_safe;
                                }
                            }
                        }
                    }
                    for (prev, &cur) in cheb_prev.as_mut_slice().iter_mut().zip(cheb_cur.as_slice().iter()) {
                        *prev = cur;
                    }
                }
            }
            if opts.self_collision && self_r > 1e-5 {
                project_self_collision(mesh, self_r, &mut hash_cells)?;
            }
            if opts.use_ipc && !in_final_polish && sub + 1 == substeps && frame % 2 == 0 {
                let stats = project_ipc_barriers(
                    mesh,
                    prev_pos.as_slice(),
                    IpcOpts { d_hat: opts.ipc_d_hat, .. },
                    scratch,
                )?;
                ipc_vt_contacts = ipc_vt_contacts.saturating_add(stats.vt_contacts);
                ipc_ee_contacts = ipc_ee_contacts.saturating_add(stats.ee_contacts);
            }
            project_collider(mesh, patterns, collider, prev_pos.as_slice(), margin_m, false, cad_scratch)?;
            update_velocities(mesh, prev_pos.as_slice(), vel.as_mut_slice(), dt, eff_damp)?;
        }

        // Check equilibrium speed.
        let mut max_spd = 0.0f64;
        for (i, &rep) in mesh.get().weld_rep.iter().enumerate() {
            if idx(rep) == i && *mesh.get().inv_mass.get(i).ok_or(InvalidTopology)? > 0.0 {
                let s = vel.as_slice().get(i).ok_or(InvalidTopology)?.length();
                if s > max_spd {
                    max_spd = s;
                }
            }
        }
        final_max_speed = max_spd;
        if frame >= 24 && max_spd < opts.settle_vel_eps {
            break;
        }
    }

    // Sync welded slave vertices to their representative positions and measure clearance.
    sync_welded_positions(mesh);
    // Empty colliders use the same finite absence sentinel as ContactQuery.
    let mut min_clearance = f64::MAX;
    for (i, &rep) in mesh.get().weld_rep.iter().enumerate() {
        if idx(rep) == i {
            let q = collider.query(*mesh.get().pos.get(i).ok_or(InvalidTopology)?, cad_scratch)?;
            if q.signed_dist < min_clearance {
                min_clearance = q.signed_dist;
            }
        }
    }
    recompute_normals(mesh)?;

    Ok(SimReport {
        max_pre_weld_gap: Length::m(max_gap),
        welded_pairs,
        settle_frames_run,
        final_max_speed,
        min_clearance_m: min_clearance,
        ipc_vt_contacts,
        ipc_ee_contacts,
        remesh_edges_flipped,
        remesh_edges_split,
    })
}

fn project_collider_initial(
    mesh: &mut ClothMesh<'_>,
    patterns: &PatternSet<'_>,
    collider: &UnifiedCollider<'_, '_>,
    margin_m: f64,
    cad_scratch: &mut Scratch<'_>,
) -> Result<(), Mesh2DError> {
    let mesh = mesh.columns_mut();
    for i in 0..mesh.pos.len() {
        let fabric_id = *mesh.vert_fabric.get(i).ok_or(InvalidTopology)?;
        let fab = patterns.get().fabrics.get(usize::from(fabric_id)).ok_or(InvalidTopology)?;
        let thick = fab.thickness.as_m() * 0.5 + margin_m;
        let q = collider.query(*mesh.pos.get(i).ok_or(InvalidTopology)?, cad_scratch)?;
        if q.signed_dist < thick {
            let projected = q.closest + q.normal * thick;
            if !solver_point(projected) {
                return Err(Mesh2DError::InvalidInput { what: "initial contact" });
            }
            *mesh.pos.get_mut(i).ok_or(InvalidTopology)? = projected;
            *mesh.init_pos.get_mut(i).ok_or(InvalidTopology)? = projected;
        }
    }
    // Keep pin targets strictly outside the body as well.
    for pin in mesh.pins.iter_mut() {
        pin.target = *mesh.init_pos.get(idx(pin.vertex)).ok_or(InvalidTopology)?;
    }
    Ok(())
}

fn integrate_predict(
    mesh: &mut ClothMesh<'_>,
    prev_pos: &mut [Vec3],
    vel: &mut [Vec3],
    dt: f64,
    gravity_y: f64,
) -> Result<(), Mesh2DError> {
    let mesh = mesh.columns_mut();
    let g = Vec3::new(0.0, gravity_y, 0.0);
    for (i, &rep) in mesh.weld_rep.iter().enumerate() {
        if idx(rep) != i {
            continue;
        }
        let p = mesh.pos.get_mut(i).ok_or(InvalidTopology)?;
        *prev_pos.get_mut(i).ok_or(InvalidTopology)? = *p;
        if *mesh.inv_mass.get(i).ok_or(InvalidTopology)? <= 0.0 {
            continue;
        }
        let v = vel.get_mut(i).ok_or(InvalidTopology)?;
        *v = *v + g * dt;
        *p = *p + *v * dt;
    }
    Ok(())
}

fn update_velocities(
    mesh: &ClothMesh<'_>,
    prev_pos: &[Vec3],
    vel: &mut [Vec3],
    dt: f64,
    damping: f64,
) -> Result<(), Mesh2DError> {
    let mesh = mesh.get();
    let inv_dt = 1.0 / dt.max(1e-9);
    for (i, &rep) in mesh.weld_rep.iter().enumerate() {
        if idx(rep) != i || *mesh.inv_mass.get(i).ok_or(InvalidTopology)? <= 0.0 {
            *vel.get_mut(i).ok_or(InvalidTopology)? = Vec3::ZERO;
            continue;
        }
        let mut v = (*mesh.pos.get(i).ok_or(InvalidTopology)? - *prev_pos.get(i).ok_or(InvalidTopology)?) * (inv_dt * damping);
        // Clamp extreme velocity spikes to guarantee zero spiking / triangle inversion.
        let spd = v.length();
        if spd > 1.8 {
            v = v * (1.8 / spd);
        }
        *vel.get_mut(i).ok_or(InvalidTopology)? = v;
    }
    Ok(())
}

fn project_pins(mesh: &mut ClothMesh<'_>, in_sewing: bool) -> Result<(), Mesh2DError> {
    let mesh = mesh.columns_mut();
    for pin in mesh.pins.iter() {
        if pin.sewing_only && !in_sewing {
            continue;
        }
        let r = representative(mesh, pin.vertex)?;
        let p = mesh.pos.get_mut(r).ok_or(InvalidTopology)?;
        if pin.stiffness >= 1.0 {
            *p = pin.target;
        } else if *mesh.inv_mass.get(r).ok_or(InvalidTopology)? > 0.0 {
            let s = pin.stiffness.clamp(0.0, 1.0);
            *p = *p * (1.0 - s) + pin.target * s;
        }
    }
    Ok(())
}

fn project_seams(mesh: &mut ClothMesh<'_>, sew_alpha: f64, max_pull: f64) -> Result<(), Mesh2DError> {
    let mesh = mesh.columns_mut();
    // Progressive pull stiffness ramps from 0.15 to 0.85 over Stage 1.
    let strength = 0.15 + 0.70 * sew_alpha;
    for pair in mesh.seam_pairs.iter() {
        let ra = representative(mesh, pair.a)?;
        let rb = representative(mesh, pair.b)?;
        if ra == rb {
            continue;
        }
        let wa = *mesh.inv_mass.get(ra).ok_or(InvalidTopology)?;
        let wb = *mesh.inv_mass.get(rb).ok_or(InvalidTopology)?;
        let wsum = wa + wb;
        if wsum <= 1e-12 {
            continue;
        }
        let pb = *mesh.pos.get(rb).ok_or(InvalidTopology)?;
        let pa = *mesh.pos.get(ra).ok_or(InvalidTopology)?;
        let diff = pb - pa;
        let dist = diff.length();
        if !dist.is_finite() || dist <= 1e-7 {
            continue;
        }
        let pull = (dist * strength).min(max_pull);
        let dir = diff * (pull / dist);
        *mesh.pos.get_mut(ra).ok_or(InvalidTopology)? = pa + dir * (wa / wsum);
        *mesh.pos.get_mut(rb).ok_or(InvalidTopology)? = pb - dir * (wb / wsum);
    }
    Ok(())
}

/// Anchor internal-seam sub-panel edge vertices (`sub_vert`) cleanly onto their host interior
/// surface vertex (`host_vert + host_normal * offset`), transferring real sub-panel gravity
/// weight back onto the host panel while allowing hanging flaps & folded collar leaves to hinge!
fn project_internal_stitches(mesh: &mut ClothMesh<'_>) -> Result<(), Mesh2DError> {
    let mesh = mesh.columns_mut();
    for st in mesh.internal_stitches.iter() {
        let rh = representative(mesh, st.host_vert)?;
        let rs = representative(mesh, st.sub_vert)?;
        if rh == rs {
            continue;
        }
        let host = *mesh.pos.get(rh).ok_or(InvalidTopology)?;
        let sub = *mesh.pos.get(rs).ok_or(InvalidTopology)?;
        let target = host + *mesh.normals.get(rh).ok_or(InvalidTopology)? * st.normal_offset_m;
        let wh = *mesh.inv_mass.get(rh).ok_or(InvalidTopology)?;
        let ws = *mesh.inv_mass.get(rs).ok_or(InvalidTopology)?;
        let wsum = wh * 0.25 + ws;
        if wsum <= 1e-12 {
            continue;
        }
        let diff = target - sub;
        *mesh.pos.get_mut(rs).ok_or(InvalidTopology)? = sub + diff * (ws / wsum);
        *mesh.pos.get_mut(rh).ok_or(InvalidTopology)? = host - diff * (wh * 0.25 / wsum);
    }
    Ok(())
}

fn project_elastics(mesh: &mut ClothMesh<'_>) -> Result<(), Mesh2DError> {
    let mesh = mesh.columns_mut();
    for el in mesh.elastics.iter() {
        let ra = representative(mesh, el.a)?;
        let rb = representative(mesh, el.b)?;
        if ra == rb {
            continue;
        }
        let wa = *mesh.inv_mass.get(ra).ok_or(InvalidTopology)?;
        let wb = *mesh.inv_mass.get(rb).ok_or(InvalidTopology)?;
        let wsum = wa + wb;
        if wsum <= 1e-12 {
            continue;
        }
        let pb = *mesh.pos.get(rb).ok_or(InvalidTopology)?;
        let pa = *mesh.pos.get(ra).ok_or(InvalidTopology)?;
        let diff = pb - pa;
        let len = diff.length();
        if !len.is_finite() || len <= 1e-9 {
            continue;
        }
        let err = len - el.rest_len;
        let corr = diff * (err * 0.65 / len);
        *mesh.pos.get_mut(ra).ok_or(InvalidTopology)? = pa + corr * (wa / wsum);
        *mesh.pos.get_mut(rb).ok_or(InvalidTopology)? = pb - corr * (wb / wsum);
    }
    Ok(())
}

#[inline]
fn apply_bounded_tri_step(
    pa: &mut Vec3,
    pb: &mut Vec3,
    pc: &mut Vec3,
    ga: Vec3,
    gb: Vec3,
    gc: Vec3,
    wa: f64,
    wb: f64,
    wc: f64,
    lam: f64,
    max_disp_m: f64,
) {
    let da = ga * (wa * lam);
    let db = gb * (wb * lam);
    let dc = gc * (wc * lam);
    let max_d = da.length().max(db.length()).max(dc.length());
    let scale = if max_d > max_disp_m { max_disp_m / max_d } else { 1.0 };
    *pa = *pa + da * scale;
    *pb = *pb + db * scale;
    *pc = *pc + dc * scale;
}

/// Anisotropic continuum triangle membrane projection directly from flat 2D pattern `Dm^{-1}`
/// with bounded displacement stability across ARCSim-refined small triangles!
fn project_continuum_membrane(
    mesh: &mut ClothMesh<'_>,
    patterns: &PatternSet<'_>,
    dt: f64,
    stiffness_scale: f64,
    max_tensile_strain: f64,
) -> Result<(), Mesh2DError> {
    let mesh = mesh.columns_mut();
    let dt2 = dt * dt;
    for (ti, &[ia, ib, ic]) in mesh.triangles.iter().enumerate() {
        let ra = representative(mesh, ia)?;
        let rb = representative(mesh, ib)?;
        let rc = representative(mesh, ic)?;
        if ra == rb || rb == rc || rc == ra {
            continue;
        }
        let area = *mesh.tri_rest_area.get(ti).ok_or(InvalidTopology)?;
        if area <= 1e-10 {
            continue;
        }
        let wa = *mesh.inv_mass.get(ra).ok_or(InvalidTopology)?;
        let wb = *mesh.inv_mass.get(rb).ok_or(InvalidTopology)?;
        let wc = *mesh.inv_mass.get(rc).ok_or(InvalidTopology)?;
        if wa + wb + wc <= 1e-12 {
            continue;
        }
        let [d00, d01, d10, d11] = *mesh.tri_dm_inv.get(ti).ok_or(InvalidTopology)?;
        let fabric_id = *mesh.tri_fabric.get(ti).ok_or(InvalidTopology)?;
        let fab = patterns.get().fabrics.get(usize::from(fabric_id)).ok_or(InvalidTopology)?;
        let k_weft = fab.weft_stiffness * stiffness_scale;
        let k_warp = fab.warp_stiffness * stiffness_scale;
        let k_shear = fab.shear_stiffness * stiffness_scale;

        let mut pa = *mesh.pos.get(ra).ok_or(InvalidTopology)?;
        let mut pb = *mesh.pos.get(rb).ok_or(InvalidTopology)?;
        let mut pc = *mesh.pos.get(rc).ok_or(InvalidTopology)?;

        // Project weft then warp, recomputing edges after each bounded step.
        for (d0, d1, stiffness) in [(d00, d10, k_weft), (d01, d11, k_warp)] {
            let e1 = pb - pa;
            let e2 = pc - pa;
            let stretch = e1 * d0 + e2 * d1;
            let len = stretch.length();
            if len.is_finite() && len > 1e-9 {
                let c = len - 1.0;
                let dir = stretch * (1.0 / len);
                let gb = dir * d0;
                let gc = dir * d1;
                let ga = -(gb + gc);
                let k_eff = if len > max_tensile_strain { stiffness * 3.0 } else { stiffness };
                let alpha = 1.0 / (k_eff * area * dt2).max(1e-9);
                let denom = wa * ga.dot(ga) + wb * gb.dot(gb) + wc * gc.dot(gc) + alpha;
                if denom.is_finite() && denom > 1e-12 {
                    let lam = -c / denom;
                    apply_bounded_tri_step(&mut pa, &mut pb, &mut pc, ga, gb, gc, wa, wb, wc, lam, 0.0028);
                }
            }
        }

        // 3. In-plane bias shear constraint: C_uv = f_u · f_v
        {
            let e1 = pb - pa;
            let e2 = pc - pa;
            let fu = e1 * d00 + e2 * d10;
            let fv = e1 * d01 + e2 * d11;
            let c = fu.dot(fv);
            let gb = fv * d00 + fu * d01;
            let gc = fv * d10 + fu * d11;
            let ga = -(gb + gc);
            let alpha = 1.0 / (k_shear * area * dt2).max(1e-9);
            let denom = wa * ga.dot(ga) + wb * gb.dot(gb) + wc * gc.dot(gc) + alpha;
            if denom.is_finite() && denom > 1e-12 {
                let lam = -c / denom;
                apply_bounded_tri_step(&mut pa, &mut pb, &mut pc, ga, gb, gc, wa, wb, wc, lam, 0.0024);
            }
        }

        *mesh.pos.get_mut(ra).ok_or(InvalidTopology)? = pa;
        *mesh.pos.get_mut(rb).ok_or(InvalidTopology)? = pb;
        *mesh.pos.get_mut(rc).ok_or(InvalidTopology)? = pc;
    }
    Ok(())
}

/// Exact Bridson / Bergou / XPBD isometric dihedral bending projection.
fn project_dihedral_bending(mesh: &mut ClothMesh<'_>, dt: f64, stiffness_scale: f64) -> Result<(), Mesh2DError> {
    let mesh = mesh.columns_mut();
    let dt2 = dt * dt;
    for h in mesh.hinges.iter() {
        let r0 = representative(mesh, h.v0)?;
        let r1 = representative(mesh, h.v1)?;
        let r2 = representative(mesh, h.v2)?;
        let r3 = representative(mesh, h.v3)?;

        let w0 = *mesh.inv_mass.get(r0).ok_or(InvalidTopology)?;
        let w1 = *mesh.inv_mass.get(r1).ok_or(InvalidTopology)?;
        let w2 = *mesh.inv_mass.get(r2).ok_or(InvalidTopology)?;
        let w3 = *mesh.inv_mass.get(r3).ok_or(InvalidTopology)?;
        if w0 + w1 + w2 + w3 <= 1e-12 {
            continue;
        }

        let p0 = *mesh.pos.get(r0).ok_or(InvalidTopology)?;
        let p1 = *mesh.pos.get(r1).ok_or(InvalidTopology)?;
        let p2 = *mesh.pos.get(r2).ok_or(InvalidTopology)?;
        let p3 = *mesh.pos.get(r3).ok_or(InvalidTopology)?;

        let e = p1 - p0;
        let elen2 = e.dot(e);
        if !elen2.is_finite() || elen2 <= 1e-12 {
            continue;
        }
        let elen = sqrt(elen2);
        let e_hat = e * (1.0 / elen);

        let n1 = e.cross(p2 - p0);
        let n2 = (p3 - p0).cross(e);
        let n1_len2 = n1.dot(n1);
        let n2_len2 = n2.dot(n2);
        if !n1_len2.is_finite() || !n2_len2.is_finite() || n1_len2 <= 1e-14 || n2_len2 <= 1e-14 {
            continue;
        }
        let n1_hat = n1 * (1.0 / sqrt(n1_len2));
        let n2_hat = n2 * (1.0 / sqrt(n2_len2));

        let sin_t = n1_hat.cross(n2_hat).dot(e_hat);
        let cos_t = n1_hat.dot(n2_hat).clamp(-1.0, 1.0);
        let theta = atan2(sin_t, cos_t);
        let c = theta - h.rest_angle;
        if c.abs() < 1e-7 {
            continue;
        }

        // Exact analytical gradients (translation & rotation invariant: g0 + g1 + g2 + g3 == 0).
        // Scaled by discrete-shells edge factor `|e| / h_avg` (Bergou / Grinspun 2003) so real SI
        // flexural rigidity `k_b ~ 0.0002..0.001 N·m` produces authentic physical fabric waves!
        let g2 = n1 * (-elen / n1_len2);
        let g3 = n2 * (-elen / n2_len2);
        let inv_e2 = 1.0 / elen2;
        let c0_2 = (p2 - p1).dot(e) * inv_e2;
        let c1_2 = -(p2 - p0).dot(e) * inv_e2;
        let c0_3 = (p3 - p1).dot(e) * inv_e2;
        let c1_3 = -(p3 - p0).dot(e) * inv_e2;
        let g0 = g2 * c0_2 + g3 * c0_3;
        let g1 = g2 * c1_2 + g3 * c1_3;

        let h_avg = 0.5 * (sqrt(n1_len2) + sqrt(n2_len2)) / elen;
        let geom_factor = (elen / h_avg.max(1e-4)).clamp(0.25, 4.0);
        let k_eff = (h.stiffness * geom_factor * stiffness_scale).max(1e-8);
        let alpha = 1.0 / (k_eff * dt2).max(1e-12);
        let denom = w0 * g0.dot(g0) + w1 * g1.dot(g1) + w2 * g2.dot(g2) + w3 * g3.dot(g3) + alpha;
        if !denom.is_finite() || denom <= 1e-12 {
            continue;
        }
        let lam = -c / denom;
        let d0 = g0 * (w0 * lam);
        let d1 = g1 * (w1 * lam);
        let d2 = g2 * (w2 * lam);
        let d3 = g3 * (w3 * lam);
        let max_d = d0.length().max(d1.length()).max(d2.length()).max(d3.length());
        let scale = if max_d > 0.0020 { 0.0020 / max_d } else { 1.0 };
        *mesh.pos.get_mut(r0).ok_or(InvalidTopology)? = p0 + d0 * scale;
        *mesh.pos.get_mut(r1).ok_or(InvalidTopology)? = p1 + d1 * scale;
        *mesh.pos.get_mut(r2).ok_or(InvalidTopology)? = p2 + d2 * scale;
        *mesh.pos.get_mut(r3).ok_or(InvalidTopology)? = p3 + d3 * scale;
    }
    Ok(())
}

fn project_collider(
    mesh: &mut ClothMesh<'_>,
    patterns: &PatternSet<'_>,
    collider: &UnifiedCollider<'_, '_>,
    prev_pos: &[Vec3],
    margin_m: f64,
    sewing: bool,
    cad_scratch: &mut Scratch<'_>,
) -> Result<(), Mesh2DError> {
    let mesh = mesh.columns_mut();
    for (i, &rep) in mesh.weld_rep.iter().enumerate() {
        if idx(rep) != i || *mesh.inv_mass.get(i).ok_or(InvalidTopology)? <= 0.0 {
            continue;
        }
        let fabric_id = *mesh.vert_fabric.get(i).ok_or(InvalidTopology)?;
        let fab = patterns.get().fabrics.get(usize::from(fabric_id)).ok_or(InvalidTopology)?;
        let thick = fab.thickness.as_m() * 0.5 + margin_m;
        if !solver_point(*mesh.pos.get(i).ok_or(InvalidTopology)?) {
            return Err(Mesh2DError::InvalidInput { what: "cloth displacement" });
        }
        let mu = if sewing { 0.20 } else { fab.friction };
        let q = collider.query(*mesh.pos.get(i).ok_or(InvalidTopology)?, cad_scratch)?;
        if q.signed_dist < thick {
            let pen = thick - q.signed_dist;
            let p_proj = q.closest + q.normal * thick;
            // Apply tangential Coulomb friction relative to previous substep position.
            let disp = p_proj - *prev_pos.get(i).ok_or(InvalidTopology)?;
            let normal_disp = q.normal * disp.dot(q.normal);
            let tang = disp - normal_disp;
            let tang_len = tang.length();
            let p_final = if tang_len > 1e-9 {
                let max_fric = mu * pen;
                if tang_len <= max_fric {
                    p_proj - tang
                } else {
                    p_proj - tang * (max_fric / tang_len)
                }
            } else {
                p_proj
            };
            if !solver_point(p_final) {
                return Err(Mesh2DError::InvalidInput { what: "collider projection" });
            }
            *mesh.pos.get_mut(i).ok_or(InvalidTopology)? = p_final;
        }
    }
    Ok(())
}

/// Deterministic spatial-hash cloth self-collision separating non-adjacent vertices within `radius`.
fn project_self_collision(
    mesh: &mut ClothMesh<'_>,
    radius: f64,
    cells: &mut crate::Scratch<'_, ([i64; 3], u32)>,
) -> Result<(), Mesh2DError> {
    let mesh = mesh.columns_mut();
    cells.clear();
    let inv_cell = 1.0 / (radius * 1.25).max(1e-4);
    for (i, &rep) in mesh.weld_rep.iter().enumerate() {
        if idx(rep) != i {
            continue;
        }
        let p = *mesh.pos.get(i).ok_or(InvalidTopology)?;
        if !solver_point(p) {
            return Err(Mesh2DError::InvalidInput { what: "self-contact position" });
        }
        let cx = cell_coord(p.x, inv_cell)?;
        let cy = cell_coord(p.y, inv_cell)?;
        let cz = cell_coord(p.z, inv_cell)?;
        let key = [cx, cy, cz];
        push(cells, (key, u32::try_from(i)?))?;
    }
    cells.as_mut_slice().sort_unstable();

    let r2 = radius * radius;
    // A radius fits in one cell. Visit the forward half of the 27-cell
    // neighborhood exactly once, using contiguous runs along Z. Reject
    // collapsed inputs instead of silently truncating dense contact lists.
    let mut budget = cells.len().saturating_mul(256);
    for (i, &([x, y, z], a)) in cells.as_slice().iter().enumerate() {
        let va = idx(a);
        let wa = *mesh.inv_mass.get(va).ok_or(InvalidTopology)?;
        let pa_uv = *mesh.rest_uv_m.get(va).ok_or(InvalidTopology)?;
        let panel_a = *mesh.vert_panel.get(va).ok_or(InvalidTopology)?;
        for (dx, dy) in [(0, 0), (0, 1), (1, -1), (1, 0), (1, 1)] {
            let low = [x + dx, y + dy, z - 1];
            let high = [x + dx, y + dy, z + 1];
            let start = if dx == 0 && dy == 0 {
                i + 1
            } else {
                cells.as_slice().partition_point(|&(key, _)| key < low)
            };
            for &(key, b) in cells.as_slice().get(start..).ok_or(InvalidTopology)? {
                if key > high {
                    break;
                }
                budget = budget.checked_sub(1).ok_or(Mesh2DError::InvalidInput {
                    what: "self-contact candidate budget exceeded",
                })?;
                let vb = idx(b);
                let wb = *mesh.inv_mass.get(vb).ok_or(InvalidTopology)?;
                if wa + wb <= 1e-12 {
                    continue;
                }
                // Skip vertices that are neighbours in 2D rest space on the same panel.
                if panel_a == *mesh.vert_panel.get(vb).ok_or(InvalidTopology)? {
                    let duv = *mesh.rest_uv_m.get(vb).ok_or(InvalidTopology)? - pa_uv;
                    if duv.dot(duv) < (radius * 2.8) * (radius * 2.8) {
                        continue;
                    }
                }
                let pb = *mesh.pos.get(vb).ok_or(InvalidTopology)?;
                let pa = *mesh.pos.get(va).ok_or(InvalidTopology)?;
                let diff = pb - pa;
                let d2 = diff.dot(diff);
                if d2 < r2 {
                    let d = sqrt(d2.max(0.0));
                    let push_dist = (radius - d) * 0.45;
                    // Coincident vertices lack a unique separation axis.
                    let dir = if d > 1e-12 {
                        diff * (push_dist / d)
                    } else {
                        Vec3::new(push_dist, 0.0, 0.0)
                    };
                    let wsum = wa + wb;
                    *mesh.pos.get_mut(va).ok_or(InvalidTopology)? = pa - dir * (wa / wsum);
                    *mesh.pos.get_mut(vb).ok_or(InvalidTopology)? = pb + dir * (wb / wsum);
                }
            }
        }
    }
    Ok(())
}

/// Topologically weld every `SeamPair { weld: true }` via deterministic union-find (lower vertex
/// index wins). Sums masses and averages positions/velocities so seams become 100% watertight
/// while keeping per-panel UV/seam attributes intact!
fn weld_seams_topologically(
    owner: &mut ClothMesh<'_>,
    vel: &mut [Vec3],
    scratch: Alloc<'_>,
) -> Result<u32, Mesh2DError> {
    let mesh = owner.columns_mut();
    let n = mesh.pos.len();
    let mut parent = crate::Scratch::new(scratch);
    for i in 0..n {
        push(&mut parent, u32::try_from(i)?)?;
    }

    fn find(parent: &mut [u32], mut x: u32) -> Result<u32, Mesh2DError> {
        for _ in 0..parent.len() {
            let p = *parent.get(idx(x)).ok_or(InvalidTopology)?;
            if p == x {
                return Ok(x);
            }
            *parent.get_mut(idx(x)).ok_or(InvalidTopology)? = *parent.get(idx(p)).ok_or(InvalidTopology)?;
            x = p;
        }
        Err(InvalidTopology)
    }

    let mut welded_pairs = 0u32;
    for pair in mesh.seam_pairs.iter() {
        if !pair.weld {
            continue;
        }
        let ra = find(parent.as_mut_slice(), pair.a)?;
        let rb = find(parent.as_mut_slice(), pair.b)?;
        if ra != rb {
            let (lo, hi) = if ra < rb { (ra, rb) } else { (rb, ra) };
            *parent.as_mut_slice().get_mut(idx(hi)).ok_or(InvalidTopology)? = lo;
            welded_pairs += 1;
        }
    }

    // Accumulate mass-weighted positions and velocities onto each root.
    let mut mass_sum = crate::Scratch::new(scratch);
    let mut pos_sum = crate::Scratch::new(scratch);
    let mut vel_sum = crate::Scratch::new(scratch);
    let mut count = crate::Scratch::new(scratch);
    let mut pinned = crate::Scratch::new(scratch);
    for _ in 0..n {
        push(&mut mass_sum, 0.0f64)?;
        push(&mut pos_sum, Vec3::ZERO)?;
        push(&mut vel_sum, Vec3::ZERO)?;
        push(&mut count, 0u32)?;
        push(&mut pinned, false)?;
    }

    for i in 0..n {
        let root = find(parent.as_mut_slice(), u32::try_from(i)?)?;
        *mesh.weld_rep.get_mut(i).ok_or(InvalidTopology)? = root;
        let r = idx(root);
        let fixed = pinned.as_mut_slice().get_mut(r).ok_or(InvalidTopology)?;
        let sum = pos_sum.as_mut_slice().get_mut(r).ok_or(InvalidTopology)?;
        let p = *mesh.pos.get(i).ok_or(InvalidTopology)?;
        let w = *mesh.inv_mass.get(i).ok_or(InvalidTopology)?;
        if w <= 0.0 {
            // Hard pins dominate all finite masses. Average only pinned
            // positions when multiple hard constraints share a weld.
            if !*fixed {
                *fixed = true;
                *sum = Vec3::ZERO;
            }
            *sum = *sum + p;
            *count.as_mut_slice().get_mut(r).ok_or(InvalidTopology)? += 1;
        } else if !*fixed {
            let m = 1.0 / w;
            *mass_sum.as_mut_slice().get_mut(r).ok_or(InvalidTopology)? += m;
            *sum = *sum + p * m;
            let speed = vel_sum.as_mut_slice().get_mut(r).ok_or(InvalidTopology)?;
            *speed = *speed + *vel.get(i).ok_or(InvalidTopology)? * m;
        }
    }

    for (i, &rep) in mesh.weld_rep.iter().enumerate() {
        if idx(rep) == i {
            if *pinned.as_slice().get(i).ok_or(InvalidTopology)? {
                let pins = *count.as_slice().get(i).ok_or(InvalidTopology)?;
                *mesh.pos.get_mut(i).ok_or(InvalidTopology)? = *pos_sum.as_slice().get(i).ok_or(InvalidTopology)? * (1.0 / f64::from(pins));
                *vel.get_mut(i).ok_or(InvalidTopology)? = Vec3::ZERO;
                *mesh.inv_mass.get_mut(i).ok_or(InvalidTopology)? = 0.0;
            } else {
                let inv = 1.0 / *mass_sum.as_slice().get(i).ok_or(InvalidTopology)?;
                *mesh.pos.get_mut(i).ok_or(InvalidTopology)? = *pos_sum.as_slice().get(i).ok_or(InvalidTopology)? * inv;
                *vel.get_mut(i).ok_or(InvalidTopology)? = *vel_sum.as_slice().get(i).ok_or(InvalidTopology)? * inv;
                *mesh.inv_mass.get_mut(i).ok_or(InvalidTopology)? = inv;
            }
        }
    }
    sync_welded_positions(owner);
    Ok(welded_pairs)
}

/// Copy representative positions atomically with respect to malformed weld maps.
/// A malformed map leaves all positions unchanged.
pub fn sync_welded_positions(mesh: &mut ClothMesh<'_>) {
    let mesh = mesh.columns_mut();
    if mesh.weld_rep.len() != mesh.pos.len()
        || mesh.weld_rep.iter().any(|&r| mesh.weld_rep.get(idx(r)) != Some(&r))
    {
        return;
    }
    for (i, &root) in mesh.weld_rep.iter().enumerate() {
        let Some(&p) = mesh.pos.get(idx(root)) else { return };
        let Some(dst) = mesh.pos.get_mut(i) else { return };
        *dst = p;
    }
}
