//! Multi-objective [`auto_orient`] optimizer: evaluates 6 axis-aligned orientations plus
//! area-weighted principal face normals, minimizing overhangs, floating islands, unsupported
//! ceilings, Z height, and AMS swaps while maximizing bed contact area and COM stability.

#![blaze::sans_io]

use blaze_cad_mesh::MeshView;
use blaze_int::idx;
use blaze_math::{Mat3, Vec3};
use blaze_own::planted::{NoPlant, Planted, Plants};
use blaze_own::{Alloc, Vec};
use blaze_text::{Put, Show, Writes};
use blaze_units::{Area, Length};

use crate::dfm::{
    DfmOpts, TriAdjacencyView, check_ams_estimate, check_overhangs, check_stability, compute_volume_and_com,
    detect_bridges_and_ceilings_faces, detect_floating_islands_faces, effective_layer_height_m, validate_opts, with_tri_geom,
    with_triangle_adjacency,
};
use crate::{PrintError, len_u32, push};

/// Planted-bug controls for [`auto_orient`] testing.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum OrientPlant {
    None,
    /// Only evaluate the identity orientation (never improves an inverted part).
    IdentityOnly,
}

impl Plants for OrientPlant {}

/// Multi-objective scoring weights for [`auto_orient`].
#[blaze::args]
#[derive(Clone, Copy, PartialEq)]
pub struct OrientWeights {
    /// Penalty per floating island detected.
    pub floating_island: f64 = 1000.0,
    /// Penalty per unsupported flat ceiling (cantilever) patch.
    pub unsupported_ceiling: f64 = 400.0,
    /// Penalty when the rotated part exceeds build volume or hits an exclusion zone.
    pub out_of_volume: f64 = 10_000.0,
    /// Penalty per `cm^2` of overhang surface area exceeding `material.max_overhang`.
    pub overhang_area_cm2: f64 = 25.0,
    /// Penalty per `mm` of build height along `+Z`.
    pub z_height_mm: f64 = 0.4,
    /// Reward (subtracted from cost) per `cm^2` of flat build-plate contact area (capped).
    pub bed_contact_cm2: f64 = 3.0,
    /// Penalty multiplier on tip-over instability (`tip_over_ratio` above 1.0, or huge when COM outside base).
    pub stability: f64 = 40.0,
    /// Penalty per AMS filament color swap.
    pub ams_swap: f64 = 4.0,
}

/// Options for [`auto_orient`] (zero stored allocator: `scratch` is passed separately).
#[blaze::args]
#[derive(Clone, Copy, PartialEq)]
pub struct OrientOpts<'p, 'm> {
    pub dfm: DfmOpts<'p, 'm>,
    pub weights: OrientWeights = OrientWeights { .. },
    /// Maximum area-weighted principal face normals added beyond the 6 axis-aligned candidates.
    pub principal_normals: u32 = 12,
}

/// Result of [`auto_orient`] (pure `Copy`, zero stored allocators).
#[derive(Clone, Copy, PartialEq)]
pub struct OrientResult {
    /// Optimal right-handed orthonormal rotation (`det = +1`) mapping local mesh to build frame (`+Z` up).
    pub best_rotation: Mat3,
    /// Local mesh unit vector that [`OrientResult::best_rotation`] aligns to build-plate `+Z` up.
    pub best_up_axis: [f64; 3],
    /// Objective score of the original (identity) orientation.
    pub original_score: f64,
    /// Objective score of the selected orientation (`<= original_score`).
    pub best_score: f64,
    /// Number of distinct candidate orientations evaluated.
    pub candidates_evaluated: u32,
    pub original_overhang_area: Area,
    pub best_overhang_area: Area,
    pub original_islands: u32,
    pub best_islands: u32,
    pub original_unsupported_ceilings: u32,
    pub best_unsupported_ceilings: u32,
    pub original_height: Length,
    pub best_height: Length,
    pub best_bed_contact: Area,
    pub best_tip_over_ratio: f64,
    pub best_filament_swaps: u32,
}

impl OrientResult {
    /// True when `auto_orient` found an orientation strictly better than identity.
    #[inline]
    pub fn improved(&self) -> bool {
        self.best_score + 1e-9 < self.original_score
    }
}

impl Show for OrientResult {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("auto_orient: evaluated ")
            .int(self.candidates_evaluated)
            .str(" orientations (islands ")
            .int(self.original_islands)
            .str(" -> ")
            .int(self.best_islands)
            .str(", ceilings ")
            .int(self.original_unsupported_ceilings)
            .str(" -> ")
            .int(self.best_unsupported_ceilings)
            .str(")");
    }
}

/// Find the optimal print orientation for `view` across 6 axis-aligned + principal face-normal candidates.
pub fn auto_orient(view: MeshView<'_>, opts: OrientOpts<'_, '_>, scratch: Alloc<'_>) -> Result<OrientResult, PrintError> {
    auto_orient_planted(view, opts, scratch, NoPlant)
}

/// [`auto_orient`] with a planted-bug control for tests.
pub fn auto_orient_planted(
    view: MeshView<'_>,
    opts: OrientOpts<'_, '_>,
    scratch: Alloc<'_>,
    plant: impl Planted<OrientPlant>,
) -> Result<OrientResult, PrintError> {
    validate_opts("auto_orient", &view, &opts.dfm)?;

    with_triangle_adjacency(&view, scratch, |adj| {
        let max_cands = idx(opts.dfm.limits.most_orient_candidates.max(1));

        // Build deterministic candidate up-axes: 6 axis-aligned first (index 0 = +Z identity), then
        // area-weighted principal face normals (putting each major flat face down on the build plate).
        let mut up_axes: Vec<Vec3, Alloc<'_>> = Vec::new_in(scratch);
        up_axes.try_reserve_exact(max_cands)?;

        let axis_defaults = [
            Vec3::new(0.0, 0.0, 1.0),
            Vec3::new(0.0, 0.0, -1.0),
            Vec3::new(1.0, 0.0, 0.0),
            Vec3::new(-1.0, 0.0, 0.0),
            Vec3::new(0.0, 1.0, 0.0),
            Vec3::new(0.0, -1.0, 0.0),
        ];

        if plant.has(OrientPlant::IdentityOnly) {
            push(&mut up_axes, axis_defaults[0])?;
        } else {
            for &ax in &axis_defaults {
                if up_axes.len() < max_cands {
                    push(&mut up_axes, ax)?;
                }
            }
            collect_principal_face_up_axes(&view, opts.principal_normals, max_cands, &mut up_axes, scratch)?;
        }

        let mut orig_eval: Option<CandidateEval> = None;
        let mut best_eval: Option<CandidateEval> = None;
        let mut best_rot = Mat3::IDENTITY;
        let mut best_up = Vec3::new(0.0, 0.0, 1.0);

        for (ci, &up) in up_axes.iter().enumerate() {
            let rot = if ci == 0 { Mat3::IDENTITY } else { rotation_align_to_plus_z(up) };
            let eval = evaluate_candidate(&view, &adj, rot, &opts, scratch)?;
            if ci == 0 {
                orig_eval = Some(eval);
                best_eval = Some(eval);
                best_rot = rot;
                best_up = up;
            } else if let Some(prev) = best_eval {
                if eval.score + 1e-9 < prev.score {
                    best_eval = Some(eval);
                    best_rot = rot;
                    best_up = up;
                }
            }
        }

        let orig = orig_eval.unwrap_or(CandidateEval::ZERO);
        let best = best_eval.unwrap_or(orig);

        Ok(OrientResult {
            best_rotation: best_rot,
            best_up_axis: best_up.to_array(),
            original_score: orig.score,
            best_score: best.score,
            candidates_evaluated: len_u32(up_axes.len()),
            original_overhang_area: orig.overhang_area,
            best_overhang_area: best.overhang_area,
            original_islands: orig.islands,
            best_islands: best.islands,
            original_unsupported_ceilings: orig.unsupported_ceilings,
            best_unsupported_ceilings: best.unsupported_ceilings,
            original_height: orig.height,
            best_height: best.height,
            best_bed_contact: best.bed_contact,
            best_tip_over_ratio: best.tip_over_ratio,
            best_filament_swaps: best.filament_swaps,
        })
    })
}

#[derive(Clone, Copy)]
struct CandidateEval {
    score: f64,
    overhang_area: Area,
    islands: u32,
    unsupported_ceilings: u32,
    height: Length,
    bed_contact: Area,
    tip_over_ratio: f64,
    filament_swaps: u32,
}

impl CandidateEval {
    const ZERO: CandidateEval = CandidateEval {
        score: 0.0,
        overhang_area: Area::ZERO,
        islands: 0,
        unsupported_ceilings: 0,
        height: Length::ZERO,
        bed_contact: Area::ZERO,
        tip_over_ratio: 0.0,
        filament_swaps: 0,
    };
}

fn evaluate_candidate(
    view: &MeshView<'_>,
    adj: &TriAdjacencyView<'_>,
    rot: Mat3,
    opts: &OrientOpts<'_, '_>,
    scratch: Alloc<'_>,
) -> Result<CandidateEval, PrintError> {
    let dfm = &opts.dfm;
    let w = &opts.weights;
    with_tri_geom(view, rot, dfm.bed_placement, dfm.printer, scratch, |geom| {
        let layer_h_m = effective_layer_height_m(dfm);
        let plate_tol_m = dfm.plate_tolerance.as_m().max(0.0);

        let bv = [
            dfm.printer.build_volume[0].as_m(),
            dfm.printer.build_volume[1].as_m(),
            dfm.printer.build_volume[2].as_m(),
        ];
        let fits = geom.min.x >= -1e-7
            && geom.min.y >= -1e-7
            && geom.min.z >= -1e-7
            && geom.max.x <= bv[0] + 1e-7
            && geom.max.y <= bv[1] + 1e-7
            && geom.max.z <= bv[2] + 1e-7;

        let ovh = check_overhangs(&geom, dfm.material, plate_tol_m);
        let (isl, _) = detect_floating_islands_faces(
            &geom,
            adj,
            dfm.material,
            layer_h_m,
            plate_tol_m,
            dfm.limits.most_layers,
            scratch,
        )?;
        let (br, _) = detect_bridges_and_ceilings_faces(&geom, adj, dfm.material, plate_tol_m, scratch)?;
        let (vol_m3, com) = compute_volume_and_com(&geom, None, rot);
        let stab = check_stability(&geom, com, dfm, plate_tol_m, scratch)?;
        let ams = check_ams_estimate(view, &geom, vol_m3, dfm, layer_h_m, scratch)?;

        let height_mm = ((geom.max.z - geom.min.z).max(0.0)) * 1000.0;
        let overhang_cm2 = ovh.overhang_area.as_mm2() / 100.0;
        let contact_cm2 = (stab.bed_contact_area.as_mm2() / 100.0).min(100.0);

        let stability_pen = if !stab.com_inside_base || !stab.tip_over_ratio.is_finite() {
            w.stability * 20.0
        } else if stab.tip_over_ratio > 1.0 {
            w.stability * (stab.tip_over_ratio - 1.0).min(20.0)
        } else {
            0.0
        };

        let island_count = if dfm.material.self_supporting_powder { 0 } else { isl.island_count };
        let ceil_count = if dfm.material.self_supporting_powder { 0 } else { br.unsupported_ceilings };
        let swap_pen = if ams.color_count > 1 { f64::from(ams.filament_swaps) * w.ams_swap } else { 0.0 };

        let score = (if fits { 0.0 } else { w.out_of_volume })
            + f64::from(island_count) * w.floating_island
            + f64::from(ceil_count) * w.unsupported_ceiling
            + overhang_cm2 * w.overhang_area_cm2
            + height_mm * w.z_height_mm
            + stability_pen
            + swap_pen
            - contact_cm2 * w.bed_contact_cm2;

        Ok(CandidateEval {
            score,
            overhang_area: ovh.overhang_area,
            islands: isl.island_count,
            unsupported_ceilings: br.unsupported_ceilings,
            height: Length::mm(height_mm),
            bed_contact: stab.bed_contact_area,
            tip_over_ratio: stab.tip_over_ratio,
            filament_swaps: ams.filament_swaps,
        })
    })
}

#[derive(Clone, Copy)]
struct NormalCluster {
    dir: Vec3,
    area: f64,
}

/// Extract area-weighted principal face normals and push `-normal` (placing that face flat on the
/// build plate) into `out_up_axes` up to `max_total`.
fn collect_principal_face_up_axes(
    view: &MeshView<'_>,
    max_principal: u32,
    max_total: usize,
    out_up_axes: &mut Vec<Vec3, Alloc<'_>>,
    scratch: Alloc<'_>,
) -> Result<(), PrintError> {
    if max_principal == 0 || out_up_axes.len() >= max_total {
        return Ok(());
    }
    // `cos(5°) ≈ 0.99619`: cluster nearly coplanar normals together.
    const CLUSTER_COS: f64 = 0.996_194_698_091_745_5;
    const MAX_CLUSTERS: usize = 64;

    let mut clusters: Vec<NormalCluster, Alloc<'_>> = Vec::new_in(scratch);
    clusters.try_reserve_exact(MAX_CLUSTERS)?;

    for t in 0..view.triangle_count() {
        let c = view.corners(blaze_cad_mesh::TriId(t));
        let p0 = Vec3::new(f64::from(c[0][0]), f64::from(c[0][1]), f64::from(c[0][2]));
        let p1 = Vec3::new(f64::from(c[1][0]), f64::from(c[1][1]), f64::from(c[1][2]));
        let p2 = Vec3::new(f64::from(c[2][0]), f64::from(c[2][1]), f64::from(c[2][2]));
        let cr = (p1 - p0).cross(p2 - p0);
        let len = cr.length();
        if !(len > 1e-12 && len.is_finite()) {
            continue;
        }
        let area = 0.5 * len;
        let n = cr * (1.0 / len);

        let mut merged = false;
        for cl in clusters.iter_mut() {
            if cl.dir.dot(n) >= CLUSTER_COS {
                let sum = cl.dir * cl.area + n * area;
                if let Some(u) = sum.normalized() {
                    cl.dir = u;
                }
                cl.area += area;
                merged = true;
                break;
            }
        }
        if !merged && clusters.len() < MAX_CLUSTERS {
            push(&mut clusters, NormalCluster { dir: n, area })?;
        }
    }

    // Sort clusters descending by area, breaking ties deterministically by normal components.
    clusters.sort_unstable_by(|a, b| {
        b.area
            .total_cmp(&a.area)
            .then(a.dir.z.total_cmp(&b.dir.z))
            .then(a.dir.y.total_cmp(&b.dir.y))
            .then(a.dir.x.total_cmp(&b.dir.x))
    });

    let mut added = 0u32;
    for cl in clusters.iter() {
        if added >= max_principal || out_up_axes.len() >= max_total {
            break;
        }
        // Placing face `cl.dir` flat onto the build plate means `-cl.dir` points `+Z` up!
        let cand_up = -cl.dir;
        let dup = out_up_axes.iter().any(|existing| existing.dot(cand_up) >= CLUSTER_COS);
        if !dup {
            push(out_up_axes, cand_up)?;
            added += 1;
        }
    }
    Ok(())
}

/// Deterministic right-handed orthonormal rotation mapping unit vector `local_up` to `(0, 0, 1)`.
fn rotation_align_to_plus_z(local_up: Vec3) -> Mat3 {
    let z = local_up.normalized().unwrap_or(Vec3::new(0.0, 0.0, 1.0));
    let ref_v = if z.x.abs() < 0.9 { Vec3::new(1.0, 0.0, 0.0) } else { Vec3::new(0.0, 1.0, 0.0) };
    let y = z.cross(ref_v).normalized().unwrap_or(Vec3::new(0.0, 1.0, 0.0));
    let x = y.cross(z);
    // Rows `(x, y, z)` satisfy `R * z = (0, 0, 1)` and `det(R) = x · (y × z) = +1`.
    Mat3::new([x.to_array(), y.to_array(), z.to_array()])
}
