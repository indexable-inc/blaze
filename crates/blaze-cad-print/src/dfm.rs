//! Full 9-check deterministic 3D printing DFM audit:
//!
//! 1. **Watertight manifold** (`blaze_cad_mesh::check` / `Verified`)
//! 2. **Build volume + exclusion zones** (exact AABB + per-triangle keep-out intersection)
//! 3. **Overhang angle audit** (downward normals above material overhang limit, excluding build plate)
//! 4. **Floating islands detection** (bottom-up Z-layer connectivity sweep on welded triangle adjacency)
//! 5. **Bridge span vs unsupported flat ceiling** (anchored boundary-edge direction opposition + span)
//! 6. **Minimum wall thickness** (inward-normal ray cast on mesh + direct `blaze_cad::min_wall` SDF integration)
//! 7. **Bed adhesion contact area & COM tip-over stability ratio** (exact 2D convex hull of bed footprint + polyhedral COM)
//! 8. **Multi-part clearance** (broad-phase AABB + exact triangle-triangle distance + `blaze_cad::no_interference_assembly`)
//! 9. **Multi-color AMS filament swaps, purge mass (g), and estimated print time** (look-ahead layer scheduler)

#![blaze::sans_io]

use blaze_cad::{
    AssemblyInterference, InterferenceOpts, MinWallOpts, Part, ThinWall, Verdict, min_wall, no_interference_assembly,
};
use blaze_cad_field::{AtLeastInside, Ex, Graph};
use blaze_cad_mesh::{
    CheckOpts, Defect, MeshLimits, MeshView, TriId, Verified, check as verify_mesh, closest_point_on_triangle,
    mass_properties as mesh_mass_properties,
};
use blaze_int::{Int, idx};
use blaze_math::{Mat3, Vec2, Vec3, asin, cos, sqrt};
use blaze_own::planted::{NoPlant, Planted, Plants};
use blaze_own::{Alloc, AllocFailure, Vec};
use blaze_text::{Put, Show, Writes};
use blaze_units::{Angle, Area, Length, Mass, Volume};

use crate::profiles::{MaterialProfile, PrinterProfile};
use crate::{PrintError, PrintLimits, f64_ceil_to_u32, f64_floor_to_u32, filled, len_u32, push, usize_to_f64};

const RAD_TO_DEG: f64 = 57.295_779_513_082_32;
/// `cos(15°)`: downward faces with `n.z < -FLAT_CEILING_COS` have overhang > 75° (nearly horizontal ceiling).
const FLAT_CEILING_NZ: f64 = -0.965_925_826_289_068_3;
/// Minimum normal Z for a face to count as flat on the build plate (`cos(25°) ≈ 0.906`).
const BED_CONTACT_NZ: f64 = -0.90;
/// Opposing-face cosine threshold (`cos(120°) = -0.5`, matching `blaze_cad::check::min_wall`).
const WALL_OPPOSE_DOT: f64 = -0.5;
/// Opposing anchor direction dot threshold for classifying a ceiling patch as a bridge vs cantilever.
const BRIDGE_OPPOSE_DOT: f64 = -0.3;
/// Default minimum bed contact area warning threshold (50 mm^2).
const DEFAULT_BED_WARN_MM2: f64 = 50.0;
/// Default minimum bed contact area failure threshold (10 mm^2).
const DEFAULT_BED_FAIL_MM2: f64 = 10.0;

/// Planted-bug controls for DFM verification (rule 43 / D165).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum DfmPlant {
    None,
    /// Skip floating-island detection (planted floating island goes unreported).
    SkipFloatingIslands,
    /// Skip overhang angle audit (planted excessive overhang goes unreported).
    SkipOverhangs,
    /// Skip COM tip-over stability check (planted unstable tower/cantilever goes unreported).
    SkipStability,
    /// Skip build volume and exclusion-zone check.
    SkipBuildVolume,
    /// Skip minimum wall thickness check.
    SkipMinWall,
}

impl Plants for DfmPlant {}

/// Three-level DFM severity verdict.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DfmSeverity {
    Pass,
    Warn,
    Fail,
}

impl DfmSeverity {
    /// Worst (maximum) of two severities.
    #[inline]
    pub const fn combine(self, other: DfmSeverity) -> DfmSeverity {
        match (self, other) {
            (DfmSeverity::Fail, _) | (_, DfmSeverity::Fail) => DfmSeverity::Fail,
            (DfmSeverity::Warn, _) | (_, DfmSeverity::Warn) => DfmSeverity::Warn,
            (DfmSeverity::Pass, DfmSeverity::Pass) => DfmSeverity::Pass,
        }
    }
}

impl Show for DfmSeverity {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            DfmSeverity::Pass => out.str("PASS"),
            DfmSeverity::Warn => out.str("WARN"),
            DfmSeverity::Fail => out.str("FAIL"),
        };
    }
}

/// How the audited part is placed onto the printer's build plate before volume/exclusion checks.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BedPlacement {
    /// Translate X/Y to center of the build plate and drop `min.z` onto `z = 0`.
    CenterOnPlate,
    /// Keep coordinates exactly as given in the mesh (`[0, build_volume]`).
    AsPlaced,
}

/// Options for [`audit_dfm`] and friends (no stored allocator: `scratch` is passed separately).
#[blaze::args]
#[derive(Clone, Copy, PartialEq)]
pub struct DfmOpts<'p, 'm> {
    pub printer: &'p PrinterProfile,
    pub material: &'m MaterialProfile,
    /// Slice layer height; defaults to `printer.default_layer_height`.
    pub layer_height: Option<Length> = None,
    /// Vertical tolerance from `min_z` treated as resting on the build plate (default `0.25 mm`).
    pub plate_tolerance: Length = Length::nm(250_000),
    /// Override minimum bed contact area; when `None`, uses `50 mm^2` warn / `10 mm^2` fail.
    pub min_bed_contact_area: Option<Area> = None,
    /// Tip-over ratio (`com_height / support_margin`) warning threshold (fail at `1.75x` or COM outside base).
    pub max_tip_over_ratio: f64 = 3.5,
    /// Sparse infill volume fraction (`0.0..=1.0`, default `0.20`).
    pub infill_fraction: f64 = 0.20,
    /// Perimeter wall loop count for mass/time estimation (default `2`).
    pub wall_loops: u32 = 2,
    /// Build-plate coordinate placement policy.
    pub bed_placement: BedPlacement = BedPlacement::CenterOnPlate,
    /// Override minimum multi-part clearance; defaults to `material.recommended_clearance`.
    pub min_clearance: Option<Length> = None,
    /// Work bounds (rule 18).
    pub limits: PrintLimits = PrintLimits {
        most_triangles: 1 << 22,
        most_layers: 4096,
        most_parts: 256,
        most_wall_samples: 4096,
        most_orient_candidates: 32,
        most_heatmap_pixels: 1 << 24,
    },
}

// ---- The 9 check result structs -------------------------------------------------------------

/// Check 1: watertight manifold verification (`blaze_cad_mesh::check`).
#[derive(Clone, Copy, PartialEq)]
pub struct WatertightCheck {
    pub severity: DfmSeverity,
    pub watertight: bool,
    pub components: u32,
    pub defect: Option<Defect>,
}

/// Check 2: printer build volume envelope + exclusion-zone keep-outs.
#[derive(Clone, Copy, PartialEq)]
pub struct BuildVolumeCheck {
    pub severity: DfmSeverity,
    pub fits_volume: bool,
    pub part_size: [Length; 3],
    pub build_volume: [Length; 3],
    pub overflow: [Length; 3],
    pub exclusion_hits: u32,
    pub first_exclusion: Option<&'static str>,
}

/// Check 3: downward-facing overhang angle audit (excluding build-plate contact).
#[derive(Clone, Copy, PartialEq)]
pub struct OverhangCheck {
    pub severity: DfmSeverity,
    pub overhang_faces: u32,
    pub severe_overhang_faces: u32,
    pub overhang_area: Area,
    pub total_surface_area: Area,
    pub worst_angle: Angle,
    pub max_allowed: Angle,
    pub worst_at: [Length; 3],
}

/// Check 4: floating island detection via bottom-up Z-layer connectivity sweep.
#[derive(Clone, Copy, PartialEq)]
pub struct FloatingIslandsCheck {
    pub severity: DfmSeverity,
    pub island_count: u32,
    pub island_faces: u32,
    pub layers_checked: u32,
    pub first_island_z: Option<Length>,
    pub first_island_at: Option<[Length; 3]>,
}

/// Check 5: bridge span vs unsupported flat ceiling classification.
#[derive(Clone, Copy, PartialEq)]
pub struct BridgeCeilingCheck {
    pub severity: DfmSeverity,
    pub bridge_patches: u32,
    pub unsupported_ceilings: u32,
    pub max_bridge_span: Length,
    pub max_allowed_bridge: Length,
    pub unsupported_ceiling_area: Area,
}

/// Check 6: minimum wall thickness.
#[derive(Clone, Copy, PartialEq)]
pub struct MinWallCheck {
    pub severity: DfmSeverity,
    pub min_measured_wall: Option<Length>,
    pub min_required_wall: Length,
    pub thin_faces: u32,
    pub samples_cast: u32,
    pub worst_at: Option<[Length; 3]>,
}

/// Check 7: bed adhesion contact area & COM tip-over stability ratio.
#[derive(Clone, Copy, PartialEq)]
pub struct StabilityCheck {
    pub severity: DfmSeverity,
    pub bed_contact_area: Area,
    pub bed_contact_faces: u32,
    pub com: [Length; 3],
    pub com_height: Length,
    pub support_margin: Length,
    pub com_inside_base: bool,
    pub tip_over_ratio: f64,
    pub max_tip_over_ratio: f64,
}

/// Check 8: multi-part clearance audit.
#[derive(Clone, Copy, PartialEq)]
pub struct ClearanceCheck {
    pub severity: DfmSeverity,
    pub part_count: u32,
    pub part_pairs_checked: u32,
    pub violations: u32,
    pub min_gap: Option<Length>,
    pub required_clearance: Length,
    pub worst_pair: Option<[u32; 2]>,
}

/// Check 9: multi-color AMS filament swap count, purge waste mass, and estimated print time.
#[derive(Clone, Copy, PartialEq)]
pub struct AmsEstimateCheck {
    pub severity: DfmSeverity,
    pub color_count: u32,
    pub layer_count: u32,
    pub filament_swaps: u32,
    pub solid_volume: Volume,
    pub part_mass: Mass,
    pub purge_mass: Mass,
    pub total_filament_mass: Mass,
    pub extrusion_time_s: f64,
    pub swap_time_s: f64,
    pub estimated_print_time_s: f64,
}

/// Complete 9-check deterministic DFM audit report (pure `Copy`, zero stored allocators).
#[derive(Clone, Copy, PartialEq)]
pub struct DfmReport {
    pub overall: DfmSeverity,
    pub watertight: WatertightCheck,
    pub build_volume: BuildVolumeCheck,
    pub overhang: OverhangCheck,
    pub floating_islands: FloatingIslandsCheck,
    pub bridges: BridgeCeilingCheck,
    pub min_wall: MinWallCheck,
    pub stability: StabilityCheck,
    pub clearance: ClearanceCheck,
    pub ams: AmsEstimateCheck,
}

impl DfmReport {
    /// True iff all 9 checks passed with [`DfmSeverity::Pass`].
    #[inline]
    pub const fn passed(&self) -> bool {
        matches!(self.overall, DfmSeverity::Pass)
    }

    /// Number of checks that ended in [`DfmSeverity::Fail`].
    pub const fn fail_count(&self) -> u32 {
        let mut n = 0u32;
        if matches!(self.watertight.severity, DfmSeverity::Fail) {
            n += 1;
        }
        if matches!(self.build_volume.severity, DfmSeverity::Fail) {
            n += 1;
        }
        if matches!(self.overhang.severity, DfmSeverity::Fail) {
            n += 1;
        }
        if matches!(self.floating_islands.severity, DfmSeverity::Fail) {
            n += 1;
        }
        if matches!(self.bridges.severity, DfmSeverity::Fail) {
            n += 1;
        }
        if matches!(self.min_wall.severity, DfmSeverity::Fail) {
            n += 1;
        }
        if matches!(self.stability.severity, DfmSeverity::Fail) {
            n += 1;
        }
        if matches!(self.clearance.severity, DfmSeverity::Fail) {
            n += 1;
        }
        if matches!(self.ams.severity, DfmSeverity::Fail) {
            n += 1;
        }
        n
    }

    /// Number of checks that ended in [`DfmSeverity::Warn`].
    pub const fn warn_count(&self) -> u32 {
        let mut n = 0u32;
        if matches!(self.watertight.severity, DfmSeverity::Warn) {
            n += 1;
        }
        if matches!(self.build_volume.severity, DfmSeverity::Warn) {
            n += 1;
        }
        if matches!(self.overhang.severity, DfmSeverity::Warn) {
            n += 1;
        }
        if matches!(self.floating_islands.severity, DfmSeverity::Warn) {
            n += 1;
        }
        if matches!(self.bridges.severity, DfmSeverity::Warn) {
            n += 1;
        }
        if matches!(self.min_wall.severity, DfmSeverity::Warn) {
            n += 1;
        }
        if matches!(self.stability.severity, DfmSeverity::Warn) {
            n += 1;
        }
        if matches!(self.clearance.severity, DfmSeverity::Warn) {
            n += 1;
        }
        if matches!(self.ams.severity, DfmSeverity::Warn) {
            n += 1;
        }
        n
    }
}

impl Show for DfmReport {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.str("DFM ")
            .show(&self.overall)
            .str(" (fails=")
            .int(self.fail_count())
            .str(", warns=")
            .int(self.warn_count())
            .str(", islands=")
            .int(self.floating_islands.island_count)
            .str(", overhangs=")
            .int(self.overhang.overhang_faces)
            .str(", swaps=")
            .int(self.ams.filament_swaps)
            .str(")");
    }
}

// ---- Public Entry Points --------------------------------------------------------------------

/// Run the full 9-check deterministic DFM audit on `view` (verifying manifold watertightness once).
pub fn audit_dfm(view: MeshView<'_>, opts: DfmOpts<'_, '_>, scratch: Alloc<'_>) -> Result<DfmReport, PrintError> {
    audit_dfm_planted(view, Mat3::IDENTITY, None, opts, scratch, NoPlant)
}

/// Run the full 9-check DFM audit on an already-[`Verified`] mesh without re-verifying manifold
/// topology (rule 74: verify once).
pub fn audit_dfm_verified(
    verified: &Verified<'_>,
    opts: DfmOpts<'_, '_>,
    scratch: Alloc<'_>,
) -> Result<DfmReport, PrintError> {
    audit_dfm_planted(verified.view(), Mat3::IDENTITY, Some(verified), opts, scratch, NoPlant)
}

/// Run the full 9-check DFM audit on `view` under orientation matrix `rotation` (applied about
/// origin before bed placement).
pub fn audit_dfm_oriented(
    view: MeshView<'_>,
    rotation: Mat3,
    opts: DfmOpts<'_, '_>,
    scratch: Alloc<'_>,
) -> Result<DfmReport, PrintError> {
    audit_dfm_planted(view, rotation, None, opts, scratch, NoPlant)
}

/// Run the full 9-check DFM audit with a planted-bug control for testing.
pub fn audit_dfm_planted(
    view: MeshView<'_>,
    rotation: Mat3,
    verified: Option<&Verified<'_>>,
    opts: DfmOpts<'_, '_>,
    scratch: Alloc<'_>,
    plant: impl Planted<DfmPlant>,
) -> Result<DfmReport, PrintError> {
    validate_opts("audit_dfm", &view, &opts)?;
    let tri_count = view.triangle_count();

    // Check 1: Watertight manifold (verify once: reuse `verified` if provided).
    let (watertight, verified_proof) = match verified {
        Some(v) => (
            WatertightCheck {
                severity: DfmSeverity::Pass,
                watertight: true,
                components: v.proof().components(),
                defect: None,
            },
            Some(*v),
        ),
        None => match verify_mesh(view, CheckOpts { limits: MeshLimits::SHIPPED, scratch }) {
            Ok(v) => (
                WatertightCheck {
                    severity: DfmSeverity::Pass,
                    watertight: true,
                    components: v.proof().components(),
                    defect: None,
                },
                Some(v),
            ),
            Err(d) => (
                WatertightCheck {
                    severity: DfmSeverity::Fail,
                    watertight: false,
                    components: 0,
                    defect: Some(d),
                },
                None,
            ),
        },
    };

    // Build rotated geometry and shared welded adjacency once in `scratch` (zero stored-allocator structs).
    let layer_h_m = effective_layer_height_m(&opts);
    let plate_tol_m = opts.plate_tolerance.as_m().max(0.0);

    with_tri_geom(&view, rotation, opts.bed_placement, opts.printer, scratch, |geom| {
        // Check 2: Build volume + exclusion zones.
        let build_volume = if plant.has(DfmPlant::SkipBuildVolume) {
            BuildVolumeCheck {
                severity: DfmSeverity::Pass,
                fits_volume: true,
                part_size: geom.size_lengths(),
                build_volume: opts.printer.build_volume,
                overflow: [Length::ZERO; 3],
                exclusion_hits: 0,
                first_exclusion: None,
            }
        } else {
            check_build_volume(&geom, opts.printer)
        };

        // Check 3: Overhang angle audit.
        let overhang = if plant.has(DfmPlant::SkipOverhangs) {
            OverhangCheck {
                severity: DfmSeverity::Pass,
                overhang_faces: 0,
                severe_overhang_faces: 0,
                overhang_area: Area::ZERO,
                total_surface_area: Area::m2(geom.total_area),
                worst_angle: Angle::ZERO,
                max_allowed: opts.material.max_overhang,
                worst_at: [Length::ZERO; 3],
            }
        } else {
            check_overhangs(&geom, opts.material, plate_tol_m)
        };

        // Shared welded triangle adjacency for Checks 4 and 5.
        let (floating_islands, bridges) = with_triangle_adjacency(&view, scratch, |adj| {
            // Check 4: Floating islands detection (Z-layer connectivity).
            let floating_islands = if plant.has(DfmPlant::SkipFloatingIslands) {
                FloatingIslandsCheck {
                    severity: DfmSeverity::Pass,
                    island_count: 0,
                    island_faces: 0,
                    layers_checked: 1,
                    first_island_z: None,
                    first_island_at: None,
                }
            } else {
                check_floating_islands(&geom, &adj, opts.material, layer_h_m, plate_tol_m, opts.limits.most_layers, scratch)?
            };

            // Check 5: Bridge span vs unsupported flat ceiling.
            let bridges = check_bridges_and_ceilings(&geom, &adj, opts.material, plate_tol_m, scratch)?;
            Ok((floating_islands, bridges))
        })?;

        // Check 6: Minimum wall thickness (mesh ray cast).
        let min_wall_res = if plant.has(DfmPlant::SkipMinWall) {
            MinWallCheck {
                severity: DfmSeverity::Pass,
                min_measured_wall: Some(opts.material.min_wall),
                min_required_wall: opts.material.min_wall,
                thin_faces: 0,
                samples_cast: 0,
                worst_at: None,
            }
        } else {
            check_min_wall_mesh(&geom, opts.material, opts.limits.most_wall_samples)
        };

        // Exact polyhedral volume & COM (reusing verified mass_properties when identity + verified).
        let (solid_vol_m3, com_placed) = compute_volume_and_com(&geom, verified_proof.as_ref(), rotation);

        // Check 7: Bed adhesion contact area & COM tip-over stability ratio.
        let stability = if plant.has(DfmPlant::SkipStability) {
            StabilityCheck {
                severity: DfmSeverity::Pass,
                bed_contact_area: Area::mm2(100.0),
                bed_contact_faces: 1,
                com: vec3_to_lengths(com_placed),
                com_height: Length::m((com_placed.z - geom.min.z).max(0.0)),
                support_margin: Length::mm(10.0),
                com_inside_base: true,
                tip_over_ratio: 0.5,
                max_tip_over_ratio: opts.max_tip_over_ratio,
            }
        } else {
            check_stability(&geom, com_placed, &opts, plate_tol_m, scratch)?
        };

        // Check 8: Multi-part clearance across distinct PartIds in `view`.
        let required_clearance = opts.min_clearance.unwrap_or(opts.material.recommended_clearance);
        let clearance = check_clearance_in_mesh(&view, &geom, required_clearance, opts.limits.most_parts, scratch)?;

        // Check 9: Multi-color AMS filament swaps, purge mass, and print time.
        let ams = check_ams_estimate(&view, &geom, solid_vol_m3, &opts, layer_h_m, scratch)?;

        let overall = watertight
            .severity
            .combine(build_volume.severity)
            .combine(overhang.severity)
            .combine(floating_islands.severity)
            .combine(bridges.severity)
            .combine(min_wall_res.severity)
            .combine(stability.severity)
            .combine(clearance.severity)
            .combine(ams.severity);

        let _ = tri_count;
        Ok(DfmReport {
            overall,
            watertight,
            build_volume,
            overhang,
            floating_islands,
            bridges,
            min_wall: min_wall_res,
            stability,
            clearance,
            ams,
        })
    })
}

/// Multi-mesh assembly clearance check across independent meshes `meshes`.
pub fn audit_assembly_dfm(
    meshes: &[MeshView<'_>],
    opts: DfmOpts<'_, '_>,
    scratch: Alloc<'_>,
) -> Result<ClearanceCheck, PrintError> {
    let n_parts = len_u32(meshes.len());
    if n_parts > opts.limits.most_parts {
        return Err(PrintError::LimitExceeded {
            what: "assembly parts",
            got: u64::from(n_parts),
            most: u64::from(opts.limits.most_parts),
        });
    }
    let req = opts.min_clearance.unwrap_or(opts.material.recommended_clearance);
    let req_m = req.as_m().max(0.0);
    if meshes.len() < 2 {
        return Ok(ClearanceCheck {
            severity: DfmSeverity::Pass,
            part_count: n_parts,
            part_pairs_checked: 0,
            violations: 0,
            min_gap: None,
            required_clearance: req,
            worst_pair: None,
        });
    }

    let mut mins: Vec<Vec3, Alloc<'_>> = Vec::new_in(scratch);
    let mut maxs: Vec<Vec3, Alloc<'_>> = Vec::new_in(scratch);
    mins.try_reserve_exact(meshes.len())?;
    maxs.try_reserve_exact(meshes.len())?;
    for view in meshes {
        let mut lo = Vec3::splat(f64::INFINITY);
        let mut hi = Vec3::splat(f64::NEG_INFINITY);
        for &p in view.positions() {
            let v = Vec3::new(f64::from(p[0]), f64::from(p[1]), f64::from(p[2]));
            lo = lo.min(v);
            hi = hi.max(v);
        }
        push(&mut mins, lo)?;
        push(&mut maxs, hi)?;
    }

    let mut pairs_checked = 0u32;
    let mut violations = 0u32;
    let mut min_gap_m = f64::INFINITY;
    let mut worst_pair: Option<[u32; 2]> = None;

    for i in 0..meshes.len() {
        for j in (i + 1)..meshes.len() {
            pairs_checked += 1;
            let box_gap = aabb_gap(mins[i], maxs[i], mins[j], maxs[j]);
            if box_gap >= req_m {
                if box_gap < min_gap_m {
                    min_gap_m = box_gap;
                    worst_pair = Some([len_u32(i), len_u32(j)]);
                }
                continue;
            }
            let gap = min_mesh_pair_distance(&meshes[i], &meshes[j]);
            if gap < min_gap_m {
                min_gap_m = gap;
                worst_pair = Some([len_u32(i), len_u32(j)]);
            }
            if gap < req_m {
                violations += 1;
            }
        }
    }

    let severity = clearance_severity(violations, min_gap_m, req_m);
    Ok(ClearanceCheck {
        severity,
        part_count: n_parts,
        part_pairs_checked: pairs_checked,
        violations,
        min_gap: if min_gap_m.is_finite() { Some(Length::m(min_gap_m)) } else { None },
        required_clearance: req,
        worst_pair,
    })
}

/// Exact SDF minimum-wall check integrating [`blaze_cad::min_wall`] directly into [`MinWallCheck`].
pub fn audit_min_wall_sdf<K: Ex + AtLeastInside>(
    graph: &Graph,
    part: &Part<K>,
    material: &MaterialProfile,
    scratch: Alloc<'_>,
) -> Result<MinWallCheck, PrintError> {
    let checked = min_wall(
        graph,
        part,
        MinWallOpts { wall: material.min_wall, scratch, .. },
    )?;
    let samples = checked.samples.saturate::<u32>();
    match checked.verdict {
        Verdict::Pass => Ok(MinWallCheck {
            severity: DfmSeverity::Pass,
            min_measured_wall: Some(material.min_wall),
            min_required_wall: material.min_wall,
            thin_faces: 0,
            samples_cast: samples,
            worst_at: None,
        }),
        Verdict::Found(ThinWall { at, thickness, wall }) => Ok(MinWallCheck {
            severity: DfmSeverity::Fail,
            min_measured_wall: Some(thickness),
            min_required_wall: wall,
            thin_faces: 1,
            samples_cast: samples,
            worst_at: Some(at),
        }),
        Verdict::Unknown(_) => Ok(MinWallCheck {
            severity: DfmSeverity::Warn,
            min_measured_wall: None,
            min_required_wall: material.min_wall,
            thin_faces: 0,
            samples_cast: samples,
            worst_at: None,
        }),
    }
}

/// Exact SDF assembly clearance check integrating [`blaze_cad::no_interference_assembly`].
pub fn audit_clearance_assembly_sdf(
    graph: &mut Graph,
    parts: &[Part],
    clearance: Length,
    scratch: Alloc<'_>,
) -> Result<ClearanceCheck, PrintError> {
    let checked = no_interference_assembly(
        graph,
        parts,
        InterferenceOpts { clearance, scratch, .. },
    )?;
    let n = len_u32(parts.len());
    let pairs = if n >= 2 { n * (n - 1) / 2 } else { 0 };
    match checked.verdict {
        Verdict::Pass => Ok(ClearanceCheck {
            severity: DfmSeverity::Pass,
            part_count: n,
            part_pairs_checked: pairs,
            violations: 0,
            min_gap: Some(clearance),
            required_clearance: clearance,
            worst_pair: None,
        }),
        Verdict::Found(AssemblyInterference { pair, gap, clearance: req, .. }) => Ok(ClearanceCheck {
            severity: DfmSeverity::Fail,
            part_count: n,
            part_pairs_checked: pairs,
            violations: 1,
            min_gap: Some(gap[0]),
            required_clearance: req,
            worst_pair: Some(pair),
        }),
        Verdict::Unknown(_) => Ok(ClearanceCheck {
            severity: DfmSeverity::Warn,
            part_count: n,
            part_pairs_checked: pairs,
            violations: 0,
            min_gap: None,
            required_clearance: clearance,
            worst_pair: None,
        }),
    }
}

// ---- Shared Geometry & Topology Views (zero stored-allocator structs) -----------------------

pub(crate) struct TriGeomView<'a> {
    pub(crate) v0: &'a [Vec3],
    pub(crate) v1: &'a [Vec3],
    pub(crate) v2: &'a [Vec3],
    pub(crate) normals: &'a [Vec3],
    pub(crate) areas: &'a [f64],
    pub(crate) tri_min_z: &'a [f64],
    pub(crate) tri_max_z: &'a [f64],
    pub(crate) min: Vec3,
    pub(crate) max: Vec3,
    pub(crate) offset: Vec3,
    pub(crate) total_area: f64,
}

impl TriGeomView<'_> {
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.v0.len()
    }

    pub(crate) fn size_lengths(&self) -> [Length; 3] {
        [
            Length::m((self.max.x - self.min.x).max(0.0)),
            Length::m((self.max.y - self.min.y).max(0.0)),
            Length::m((self.max.z - self.min.z).max(0.0)),
        ]
    }
}

pub(crate) struct TriAdjacencyView<'a> {
    /// CSR offsets into `neighbors` (length `tri_count + 1`).
    pub(crate) offsets: &'a [u32],
    /// Neighbor triangle index for each adjacency entry.
    pub(crate) neighbors: &'a [u32],
}

#[derive(Clone, Copy)]
struct PosKey {
    bits: [u32; 3],
    vert: u32,
}

#[derive(Clone, Copy)]
struct HalfEdge {
    lo: u32,
    hi: u32,
    tri: u32,
    v_lo: u32,
    v_hi: u32,
}

#[inline]
fn canon_f32_bits(x: f32) -> u32 {
    if x == 0.0 { 0.0f32.to_bits() } else { x.to_bits() }
}

pub(crate) fn validate_opts(fn_name: &'static str, view: &MeshView<'_>, opts: &DfmOpts<'_, '_>) -> Result<(), PrintError> {
    let tris = view.triangle_count();
    if tris == 0 {
        return Err(PrintError::EmptyMesh { function: fn_name });
    }
    if tris > opts.limits.most_triangles {
        return Err(PrintError::LimitExceeded {
            what: "mesh triangles",
            got: u64::from(tris),
            most: u64::from(opts.limits.most_triangles),
        });
    }
    if let Some(lh) = opts.layer_height {
        if !lh.is_positive() {
            return Err(PrintError::Argument {
                function: fn_name,
                arg: "layer_height",
                accepted: "a positive Length",
            });
        }
    }
    if !(opts.infill_fraction.is_finite() && opts.infill_fraction >= 0.0 && opts.infill_fraction <= 1.0) {
        return Err(PrintError::Argument {
            function: fn_name,
            arg: "infill_fraction",
            accepted: "a finite value in 0.0..=1.0",
        });
    }
    if !(opts.max_tip_over_ratio.is_finite() && opts.max_tip_over_ratio > 0.0) {
        return Err(PrintError::Argument {
            function: fn_name,
            arg: "max_tip_over_ratio",
            accepted: "a positive finite number",
        });
    }
    Ok(())
}

#[inline]
pub(crate) fn effective_layer_height_m(opts: &DfmOpts<'_, '_>) -> f64 {
    let lh = opts.layer_height.unwrap_or(opts.printer.default_layer_height);
    lh.as_m().max(1e-5)
}

pub(crate) fn with_tri_geom<R>(
    view: &MeshView<'_>,
    rotation: Mat3,
    placement: BedPlacement,
    printer: &PrinterProfile,
    scratch: Alloc<'_>,
    f: impl FnOnce(TriGeomView<'_>) -> Result<R, PrintError>,
) -> Result<R, PrintError> {
    let tcount = idx(view.triangle_count());
    let mut raw_min = Vec3::splat(f64::INFINITY);
    let mut raw_max = Vec3::splat(f64::NEG_INFINITY);
    for &p in view.positions() {
        let r = rotation.apply(Vec3::new(f64::from(p[0]), f64::from(p[1]), f64::from(p[2])));
        raw_min = raw_min.min(r);
        raw_max = raw_max.max(r);
    }

    let offset = match placement {
        BedPlacement::CenterOnPlate => {
            let cx = 0.5 * (raw_min.x + raw_max.x);
            let cy = 0.5 * (raw_min.y + raw_max.y);
            Vec3::new(
                0.5 * printer.build_volume[0].as_m() - cx,
                0.5 * printer.build_volume[1].as_m() - cy,
                -raw_min.z,
            )
        }
        BedPlacement::AsPlaced => Vec3::ZERO,
    };

    let mut v0 = Vec::new_in(scratch);
    let mut v1 = Vec::new_in(scratch);
    let mut v2 = Vec::new_in(scratch);
    let mut normals = Vec::new_in(scratch);
    let mut areas = Vec::new_in(scratch);
    let mut tri_min_z = Vec::new_in(scratch);
    let mut tri_max_z = Vec::new_in(scratch);
    v0.try_reserve_exact(tcount)?;
    v1.try_reserve_exact(tcount)?;
    v2.try_reserve_exact(tcount)?;
    normals.try_reserve_exact(tcount)?;
    areas.try_reserve_exact(tcount)?;
    tri_min_z.try_reserve_exact(tcount)?;
    tri_max_z.try_reserve_exact(tcount)?;

    let mut min = Vec3::splat(f64::INFINITY);
    let mut max = Vec3::splat(f64::NEG_INFINITY);
    let mut total_area = 0.0f64;

    for t in 0..view.triangle_count() {
        let c = view.corners(TriId(t));
        let p0 = rotation.apply(Vec3::new(f64::from(c[0][0]), f64::from(c[0][1]), f64::from(c[0][2]))) + offset;
        let p1 = rotation.apply(Vec3::new(f64::from(c[1][0]), f64::from(c[1][1]), f64::from(c[1][2]))) + offset;
        let p2 = rotation.apply(Vec3::new(f64::from(c[2][0]), f64::from(c[2][1]), f64::from(c[2][2]))) + offset;
        min = min.min(p0).min(p1).min(p2);
        max = max.max(p0).max(p1).max(p2);

        let e1 = p1 - p0;
        let e2 = p2 - p0;
        let cr = e1.cross(e2);
        let len = cr.length();
        let area = 0.5 * len;
        let normal = if len > 0.0 && len.is_finite() { cr * (1.0 / len) } else { Vec3::ZERO };
        total_area += area;

        let lo_z = p0.z.min(p1.z).min(p2.z);
        let hi_z = p0.z.max(p1.z).max(p2.z);

        push(&mut v0, p0)?;
        push(&mut v1, p1)?;
        push(&mut v2, p2)?;
        push(&mut normals, normal)?;
        push(&mut areas, area)?;
        push(&mut tri_min_z, lo_z)?;
        push(&mut tri_max_z, hi_z)?;
    }

    f(TriGeomView {
        v0: &v0,
        v1: &v1,
        v2: &v2,
        normals: &normals,
        areas: &areas,
        tri_min_z: &tri_min_z,
        tri_max_z: &tri_max_z,
        min,
        max,
        offset,
        total_area,
    })
}

/// Build welded edge-adjacent triangle graph in CSR format (O(T log T), zero hash maps) and lend it
/// to `f` as a zero-stored-allocator [`TriAdjacencyView`].
pub(crate) fn with_triangle_adjacency<R>(
    view: &MeshView<'_>,
    scratch: Alloc<'_>,
    f: impl FnOnce(TriAdjacencyView<'_>) -> Result<R, PrintError>,
) -> Result<R, PrintError> {
    let vcount = view.positions().len();
    let tcount = view.triangles().len();

    let mut keys: Vec<PosKey, Alloc<'_>> = Vec::new_in(scratch);
    keys.try_reserve_exact(vcount)?;
    for (i, p) in view.positions().iter().enumerate() {
        push(
            &mut keys,
            PosKey {
                bits: [canon_f32_bits(p[0]), canon_f32_bits(p[1]), canon_f32_bits(p[2])],
                vert: len_u32(i),
            },
        )?;
    }
    keys.sort_unstable_by(|a, b| a.bits.cmp(&b.bits).then(a.vert.cmp(&b.vert)));

    let mut spot_of: Vec<u32, Alloc<'_>> = filled(vcount, 0, scratch)?;
    let mut spot_first: Vec<u32, Alloc<'_>> = Vec::new_in(scratch);
    let mut next_spot = 0u32;
    let mut prev_bits: Option<[u32; 3]> = None;
    for k in keys.iter() {
        if prev_bits != Some(k.bits) {
            prev_bits = Some(k.bits);
            push(&mut spot_first, k.vert)?;
            next_spot += 1;
        }
        spot_of[idx(k.vert)] = next_spot - 1;
    }

    let mut halves: Vec<HalfEdge, Alloc<'_>> = Vec::new_in(scratch);
    halves.try_reserve_exact(tcount * 3)?;
    for (ti, tri) in view.triangles().iter().enumerate() {
        let t = len_u32(ti);
        let s = [spot_of[idx(tri[0])], spot_of[idx(tri[1])], spot_of[idx(tri[2])]];
        let edges = [(s[0], s[1]), (s[1], s[2]), (s[2], s[0])];
        for (a, b) in edges {
            if a == b {
                continue;
            }
            let (lo, hi) = if a < b { (a, b) } else { (b, a) };
            push(
                &mut halves,
                HalfEdge {
                    lo,
                    hi,
                    tri: t,
                    v_lo: spot_first[idx(lo)],
                    v_hi: spot_first[idx(hi)],
                },
            )?;
        }
    }
    halves.sort_unstable_by(|a, b| a.lo.cmp(&b.lo).then(a.hi.cmp(&b.hi)).then(a.tri.cmp(&b.tri)));

    let mut deg: Vec<u32, Alloc<'_>> = filled(tcount, 0, scratch)?;
    let mut i = 0usize;
    while i < halves.len() {
        let mut j = i + 1;
        while j < halves.len() && halves[j].lo == halves[i].lo && halves[j].hi == halves[i].hi {
            j += 1;
        }
        let run = j - i;
        if run >= 2 {
            let add_each = len_u32(run - 1);
            for h in &halves[i..j] {
                deg[idx(h.tri)] += add_each;
            }
        }
        i = j;
    }

    let mut offsets: Vec<u32, Alloc<'_>> = Vec::new_in(scratch);
    offsets.try_reserve_exact(tcount + 1)?;
    let mut sum = 0u32;
    for &d in deg.iter() {
        push(&mut offsets, sum)?;
        sum += d;
    }
    push(&mut offsets, sum)?;

    let mut cursor: Vec<u32, Alloc<'_>> = Vec::new_in(scratch);
    cursor.try_reserve_exact(tcount)?;
    for t in 0..tcount {
        push(&mut cursor, offsets[t])?;
    }

    let total = idx(sum);
    let mut neighbors: Vec<u32, Alloc<'_>> = filled(total, 0, scratch)?;

    let mut i = 0usize;
    while i < halves.len() {
        let mut j = i + 1;
        while j < halves.len() && halves[j].lo == halves[i].lo && halves[j].hi == halves[i].hi {
            j += 1;
        }
        if j - i >= 2 {
            for a in i..j {
                for b in i..j {
                    if a == b {
                        continue;
                    }
                    let ta = idx(halves[a].tri);
                    let pos = idx(cursor[ta]);
                    cursor[ta] += 1;
                    neighbors[pos] = halves[b].tri;
                }
            }
        }
        i = j;
    }

    f(TriAdjacencyView { offsets: &offsets, neighbors: &neighbors })
}

// ---- Individual Check Implementations -------------------------------------------------------

fn check_build_volume(geom: &TriGeomView<'_>, printer: &PrinterProfile) -> BuildVolumeCheck {
    let bv = [
        printer.build_volume[0].as_m(),
        printer.build_volume[1].as_m(),
        printer.build_volume[2].as_m(),
    ];
    let over_x = ((geom.max.x - geom.min.x) - bv[0]).max(0.0).max(geom.max.x - bv[0]).max(-geom.min.x);
    let over_y = ((geom.max.y - geom.min.y) - bv[1]).max(0.0).max(geom.max.y - bv[1]).max(-geom.min.y);
    let over_z = ((geom.max.z - geom.min.z) - bv[2]).max(0.0).max(geom.max.z - bv[2]).max(-geom.min.z);
    let fits_volume = over_x <= 1e-7 && over_y <= 1e-7 && over_z <= 1e-7;

    let mut exclusion_hits = 0u32;
    let mut first_exclusion: Option<&'static str> = None;
    for zone in printer.exclusion_zones {
        let zmin = Vec3::new(zone.min[0].as_m(), zone.min[1].as_m(), zone.min[2].as_m());
        let zmax = Vec3::new(zone.max[0].as_m(), zone.max[1].as_m(), zone.max[2].as_m());
        if !boxes_overlap(geom.min, geom.max, zmin, zmax) {
            continue;
        }
        for t in 0..geom.len() {
            let tmin = geom.v0[t].min(geom.v1[t]).min(geom.v2[t]);
            let tmax = geom.v0[t].max(geom.v1[t]).max(geom.v2[t]);
            if boxes_overlap(tmin, tmax, zmin, zmax) {
                exclusion_hits += 1;
                if first_exclusion.is_none() {
                    first_exclusion = Some(zone.name);
                }
            }
        }
    }

    let tight_margin = 0.002; // 2 mm edge warning margin
    let near_edge = geom.min.x < tight_margin
        || geom.min.y < tight_margin
        || (bv[0] - geom.max.x) < tight_margin
        || (bv[1] - geom.max.y) < tight_margin
        || (bv[2] - geom.max.z) < tight_margin;

    let severity = if !fits_volume || exclusion_hits > 0 {
        DfmSeverity::Fail
    } else if near_edge {
        DfmSeverity::Warn
    } else {
        DfmSeverity::Pass
    };

    BuildVolumeCheck {
        severity,
        fits_volume,
        part_size: geom.size_lengths(),
        build_volume: printer.build_volume,
        overflow: [Length::m(over_x), Length::m(over_y), Length::m(over_z)],
        exclusion_hits,
        first_exclusion,
    }
}

pub(crate) fn check_overhangs(geom: &TriGeomView<'_>, material: &MaterialProfile, plate_tol_m: f64) -> OverhangCheck {
    let max_deg = material.max_overhang.as_degrees();
    let mut overhang_faces = 0u32;
    let mut severe_overhang_faces = 0u32;
    let mut overhang_area = 0.0f64;
    let mut worst_deg = 0.0f64;
    let mut worst_pos = Vec3::ZERO;

    let plate_z = geom.min.z + plate_tol_m;
    for t in 0..geom.len() {
        // Triangles lying flat on the build plate are supported by the plate.
        if geom.tri_max_z[t] <= plate_z {
            continue;
        }
        let nz = geom.normals[t].z;
        if nz >= 0.0 {
            continue;
        }
        let angle_deg = asin((-nz).clamp(0.0, 1.0)) * RAD_TO_DEG;
        if angle_deg > worst_deg {
            worst_deg = angle_deg;
            worst_pos = (geom.v0[t] + geom.v1[t] + geom.v2[t]) * (1.0 / 3.0);
        }
        if !material.self_supporting_powder && angle_deg > max_deg + 0.5 {
            overhang_faces += 1;
            overhang_area += geom.areas[t];
            if angle_deg > max_deg + 10.0 {
                severe_overhang_faces += 1;
            }
        }
    }

    let area_ratio = if geom.total_area > 0.0 { overhang_area / geom.total_area } else { 0.0 };
    let severity = if material.self_supporting_powder || overhang_faces == 0 {
        DfmSeverity::Pass
    } else if severe_overhang_faces > 0 || area_ratio > 0.05 {
        DfmSeverity::Fail
    } else {
        DfmSeverity::Warn
    };

    OverhangCheck {
        severity,
        overhang_faces,
        severe_overhang_faces,
        overhang_area: Area::m2(overhang_area),
        total_surface_area: Area::m2(geom.total_area),
        worst_angle: Angle::degrees(worst_deg),
        max_allowed: material.max_overhang,
        worst_at: vec3_to_lengths(worst_pos),
    }
}

/// Per-triangle island classification returned alongside [`FloatingIslandsCheck`] (reused by `heatmap.rs`).
pub(crate) fn detect_floating_islands_faces<'s>(
    geom: &TriGeomView<'_>,
    adj: &TriAdjacencyView<'_>,
    material: &MaterialProfile,
    layer_h_m: f64,
    plate_tol_m: f64,
    most_layers: u32,
    scratch: Alloc<'s>,
) -> Result<(FloatingIslandsCheck, Vec<bool, Alloc<'s>>), AllocFailure> {
    let tcount = geom.len();
    let mut is_island_face: Vec<bool, Alloc<'s>> = filled(tcount, false, scratch)?;

    let height_m = (geom.max.z - geom.min.z).max(0.0);
    let max_sweep_layers = most_layers.clamp(1, 4096);
    let raw_layers = if height_m > 0.0 { height_m / layer_h_m } else { 1.0 };
    let num_layers = f64_ceil_to_u32(raw_layers, max_sweep_layers);
    let dz = if height_m > 0.0 { height_m / f64::from(num_layers) } else { layer_h_m };

    let mut lo_layer: Vec<u32, Alloc<'s>> = Vec::new_in(scratch);
    let mut hi_layer: Vec<u32, Alloc<'s>> = Vec::new_in(scratch);
    lo_layer.try_reserve_exact(tcount)?;
    hi_layer.try_reserve_exact(tcount)?;

    let last_layer = num_layers - 1;
    for t in 0..tcount {
        let lo = f64_floor_to_u32((geom.tri_min_z[t] - geom.min.z) / dz, last_layer);
        let hi = f64_floor_to_u32((geom.tri_max_z[t] - geom.min.z) / dz, last_layer).max(lo);
        push(&mut lo_layer, lo)?;
        push(&mut hi_layer, hi)?;
    }

    // Bucket triangles by `lo_layer` into CSR lists `enters`.
    let lcount = idx(num_layers);
    let mut counts: Vec<u32, Alloc<'s>> = filled(lcount, 0, scratch)?;
    for &lo in lo_layer.iter() {
        counts[idx(lo)] += 1;
    }
    let mut enter_off: Vec<u32, Alloc<'s>> = Vec::new_in(scratch);
    enter_off.try_reserve_exact(lcount + 1)?;
    let mut sum = 0u32;
    for &c in counts.iter() {
        push(&mut enter_off, sum)?;
        sum += c;
    }
    push(&mut enter_off, sum)?;

    let mut enter_cur: Vec<u32, Alloc<'s>> = Vec::new_in(scratch);
    enter_cur.try_reserve_exact(lcount)?;
    for k in 0..lcount {
        push(&mut enter_cur, enter_off[k])?;
    }
    let mut enter_tris: Vec<u32, Alloc<'s>> = filled(tcount, 0, scratch)?;
    for t in 0..tcount {
        let k = idx(lo_layer[t]);
        let pos = idx(enter_cur[k]);
        enter_cur[k] += 1;
        enter_tris[pos] = len_u32(t);
    }

    // 0 = Unseen, 1 = Supported, >= 2 = Island(id - 1)
    let mut state: Vec<u32, Alloc<'s>> = filled(tcount, 0, scratch)?;

    let plate_z = geom.min.z + plate_tol_m;
    for t in 0..tcount {
        if geom.tri_min_z[t] <= plate_z {
            state[t] = 1;
        }
    }

    let mut queue: Vec<u32, Alloc<'s>> = Vec::new_in(scratch);
    let mut comp: Vec<u32, Alloc<'s>> = Vec::new_in(scratch);
    let mut island_count = 0u32;
    let mut island_faces = 0u32;
    let mut first_island_z: Option<Length> = None;
    let mut first_island_at: Option<[Length; 3]> = None;

    for k in 0..num_layers {
        let start = idx(enter_off[idx(k)]);
        let end = idx(enter_off[idx(k) + 1]);
        for pos in start..end {
            let seed = idx(enter_tris[pos]);
            if state[seed] != 0 {
                continue;
            }
            // BFS over unseen triangles active at layer `k` (lo <= k <= hi), checking if any
            // edge-neighbor active at layer `k` or resting on layer `k - 1` is already supported.
            queue.clear();
            comp.clear();
            state[seed] = u32::MAX; // in-progress marker
            push(&mut queue, len_u32(seed))?;
            push(&mut comp, len_u32(seed))?;

            let mut touches_supported = false;
            let mut inherited_island = 0u32;
            let mut head = 0usize;
            while head < queue.len() {
                let cur = idx(queue[head]);
                head += 1;
                let a0 = idx(adj.offsets[cur]);
                let a1 = idx(adj.offsets[cur + 1]);
                for a in a0..a1 {
                    let nb = idx(adj.neighbors[a]);
                    if lo_layer[nb] > k {
                        continue;
                    }
                    let nb_state = state[nb];
                    if nb_state == 1 {
                        // Supported triangle reaching at least layer `k - 1` supports layer `k`.
                        if hi_layer[nb].saturating_add(1) >= k {
                            touches_supported = true;
                        }
                    } else if nb_state >= 2 && nb_state != u32::MAX {
                        if hi_layer[nb].saturating_add(1) >= k && inherited_island == 0 {
                            inherited_island = nb_state;
                        }
                    } else if nb_state == 0 && hi_layer[nb] >= k {
                        state[nb] = u32::MAX;
                        push(&mut queue, len_u32(nb))?;
                        push(&mut comp, len_u32(nb))?;
                    }
                }
            }

            let final_state = if touches_supported {
                1u32
            } else if inherited_island >= 2 {
                inherited_island
            } else {
                island_count += 1;
                let mut best_z = f64::INFINITY;
                let mut best_pt = Vec3::ZERO;
                for &ti in comp.iter() {
                    let t = idx(ti);
                    if geom.tri_min_z[t] < best_z {
                        best_z = geom.tri_min_z[t];
                        best_pt = (geom.v0[t] + geom.v1[t] + geom.v2[t]) * (1.0 / 3.0);
                    }
                }
                if first_island_z.is_none() {
                    first_island_z = Some(Length::m((best_z - geom.min.z).max(0.0)));
                    first_island_at = Some(vec3_to_lengths(best_pt));
                }
                island_count + 1
            };

            for &ti in comp.iter() {
                let t = idx(ti);
                state[t] = final_state;
                if final_state >= 2 {
                    is_island_face[t] = true;
                    island_faces += 1;
                }
            }
        }
    }

    let severity = if material.self_supporting_powder || island_count == 0 {
        DfmSeverity::Pass
    } else {
        DfmSeverity::Fail
    };

    Ok((
        FloatingIslandsCheck {
            severity,
            island_count,
            island_faces,
            layers_checked: num_layers,
            first_island_z,
            first_island_at,
        },
        is_island_face,
    ))
}

fn check_floating_islands(
    geom: &TriGeomView<'_>,
    adj: &TriAdjacencyView<'_>,
    material: &MaterialProfile,
    layer_h_m: f64,
    plate_tol_m: f64,
    most_layers: u32,
    scratch: Alloc<'_>,
) -> Result<FloatingIslandsCheck, AllocFailure> {
    let (res, _) = detect_floating_islands_faces(geom, adj, material, layer_h_m, plate_tol_m, most_layers, scratch)?;
    Ok(res)
}

pub(crate) fn detect_bridges_and_ceilings_faces<'s>(
    geom: &TriGeomView<'_>,
    adj: &TriAdjacencyView<'_>,
    material: &MaterialProfile,
    plate_tol_m: f64,
    scratch: Alloc<'s>,
) -> Result<(BridgeCeilingCheck, Vec<bool, Alloc<'s>>), AllocFailure> {
    let tcount = geom.len();
    let plate_z = geom.min.z + plate_tol_m;
    let mut is_ceiling_tri: Vec<bool, Alloc<'s>> = Vec::new_in(scratch);
    is_ceiling_tri.try_reserve_exact(tcount)?;
    for t in 0..tcount {
        let flat_down = geom.normals[t].z < FLAT_CEILING_NZ && geom.tri_max_z[t] > plate_z;
        push(&mut is_ceiling_tri, flat_down)?;
    }

    let mut visited: Vec<bool, Alloc<'s>> = filled(tcount, false, scratch)?;
    let mut unsupported_face: Vec<bool, Alloc<'s>> = filled(tcount, false, scratch)?;

    let mut queue: Vec<u32, Alloc<'s>> = Vec::new_in(scratch);
    let mut patch: Vec<u32, Alloc<'s>> = Vec::new_in(scratch);
    let mut anchor_pts: Vec<Vec2, Alloc<'s>> = Vec::new_in(scratch);

    let mut bridge_patches = 0u32;
    let mut unsupported_ceilings = 0u32;
    let mut max_bridge_span_m = 0.0f64;
    let mut unsupported_ceiling_area = 0.0f64;

    for seed in 0..tcount {
        if !is_ceiling_tri[seed] || visited[seed] {
            continue;
        }
        queue.clear();
        patch.clear();
        anchor_pts.clear();
        visited[seed] = true;
        push(&mut queue, len_u32(seed))?;
        push(&mut patch, len_u32(seed))?;

        let mut head = 0usize;
        let mut patch_area = 0.0f64;
        let mut centroid_xy = Vec2::new(0.0, 0.0);
        let mut patch_z_sum = 0.0f64;

        while head < queue.len() {
            let cur = idx(queue[head]);
            head += 1;
            let a = geom.areas[cur];
            let c = (geom.v0[cur] + geom.v1[cur] + geom.v2[cur]) * (1.0 / 3.0);
            patch_area += a;
            centroid_xy = centroid_xy + Vec2::new(c.x, c.y) * a;
            patch_z_sum += c.z * a;

            let a0 = idx(adj.offsets[cur]);
            let a1 = idx(adj.offsets[cur + 1]);
            for k in a0..a1 {
                let nb = idx(adj.neighbors[k]);
                if is_ceiling_tri[nb] {
                    if !visited[nb] {
                        visited[nb] = true;
                        push(&mut queue, len_u32(nb))?;
                        push(&mut patch, len_u32(nb))?;
                    }
                } else {
                    // Boundary edge between ceiling patch and non-ceiling neighbor `nb`.
                    // Supported from below iff `nb` extends strictly below the ceiling height.
                    let edge_z = geom.tri_min_z[cur];
                    if geom.tri_min_z[nb] < edge_z - 1e-4 {
                        // Record the midpoint of the shared anchor region using `nb`'s vertices near `edge_z`.
                        let nb_verts = [geom.v0[nb], geom.v1[nb], geom.v2[nb]];
                        let mut sum_xy = Vec2::new(0.0, 0.0);
                        let mut cnt = 0.0f64;
                        for v in nb_verts {
                            if (v.z - edge_z).abs() <= 1e-3 {
                                sum_xy = sum_xy + Vec2::new(v.x, v.y);
                                cnt += 1.0;
                            }
                        }
                        if cnt > 0.0 {
                            push(&mut anchor_pts, sum_xy * (1.0 / cnt))?;
                        } else {
                            let nc = (geom.v0[nb] + geom.v1[nb] + geom.v2[nb]) * (1.0 / 3.0);
                            push(&mut anchor_pts, Vec2::new(nc.x, nc.y))?;
                        }
                    }
                }
            }
        }

        if patch_area <= 0.0 {
            continue;
        }
        let center_xy = centroid_xy * (1.0 / patch_area);
        let _ = patch_z_sum;

        // Check whether anchored boundary points oppose each other around `center_xy`.
        let mut has_opposing_anchors = false;
        if anchor_pts.len() >= 2 {
            let mut min_dot = 1.0f64;
            for i in 0..anchor_pts.len() {
                let di = anchor_pts[i] - center_xy;
                let li = di.length();
                if li <= 1e-9 {
                    continue;
                }
                let ui = di * (1.0 / li);
                for j in (i + 1)..anchor_pts.len() {
                    let dj = anchor_pts[j] - center_xy;
                    let lj = dj.length();
                    if lj <= 1e-9 {
                        continue;
                    }
                    let uj = dj * (1.0 / lj);
                    let d = ui.dot(uj);
                    if d < min_dot {
                        min_dot = d;
                    }
                }
            }
            if min_dot < BRIDGE_OPPOSE_DOT {
                has_opposing_anchors = true;
            }
        }

        if has_opposing_anchors {
            bridge_patches += 1;
            // Estimate span as `2 * max_dist(patch point, nearest anchor point)`.
            let mut max_nearest = 0.0f64;
            for &ti in patch.iter() {
                let t = idx(ti);
                let pts = [
                    Vec2::new(geom.v0[t].x, geom.v0[t].y),
                    Vec2::new(geom.v1[t].x, geom.v1[t].y),
                    Vec2::new(geom.v2[t].x, geom.v2[t].y),
                    Vec2::new(
                        (geom.v0[t].x + geom.v1[t].x + geom.v2[t].x) / 3.0,
                        (geom.v0[t].y + geom.v1[t].y + geom.v2[t].y) / 3.0,
                    ),
                ];
                for p in pts {
                    let mut best_d = f64::INFINITY;
                    for &ap in anchor_pts.iter() {
                        let d = (p - ap).length();
                        if d < best_d {
                            best_d = d;
                        }
                    }
                    if best_d.is_finite() && best_d > max_nearest {
                        max_nearest = best_d;
                    }
                }
            }
            let span = 2.0 * max_nearest;
            if span > max_bridge_span_m {
                max_bridge_span_m = span;
            }
            if !material.self_supporting_powder && span > material.max_bridge_span.as_m() {
                for &ti in patch.iter() {
                    unsupported_face[idx(ti)] = true;
                }
            }
        } else {
            unsupported_ceilings += 1;
            unsupported_ceiling_area += patch_area;
            if !material.self_supporting_powder {
                for &ti in patch.iter() {
                    unsupported_face[idx(ti)] = true;
                }
            }
        }
    }

    let max_allowed_m = material.max_bridge_span.as_m();
    let severity = if material.self_supporting_powder {
        DfmSeverity::Pass
    } else if unsupported_ceilings > 0 || max_bridge_span_m > max_allowed_m {
        DfmSeverity::Fail
    } else if max_bridge_span_m > max_allowed_m * 0.75 {
        DfmSeverity::Warn
    } else {
        DfmSeverity::Pass
    };

    Ok((
        BridgeCeilingCheck {
            severity,
            bridge_patches,
            unsupported_ceilings,
            max_bridge_span: Length::m(max_bridge_span_m),
            max_allowed_bridge: material.max_bridge_span,
            unsupported_ceiling_area: Area::m2(unsupported_ceiling_area),
        },
        unsupported_face,
    ))
}

fn check_bridges_and_ceilings(
    geom: &TriGeomView<'_>,
    adj: &TriAdjacencyView<'_>,
    material: &MaterialProfile,
    plate_tol_m: f64,
    scratch: Alloc<'_>,
) -> Result<BridgeCeilingCheck, AllocFailure> {
    let (res, _) = detect_bridges_and_ceilings_faces(geom, adj, material, plate_tol_m, scratch)?;
    Ok(res)
}

pub(crate) fn check_min_wall_mesh(geom: &TriGeomView<'_>, material: &MaterialProfile, most_samples: u32) -> MinWallCheck {
    let tcount = geom.len();
    let cap = idx(most_samples.max(1));
    let step = if tcount > cap { tcount / cap } else { 1 };
    let req_m = material.min_wall.as_m();

    let mut min_wall_m = f64::INFINITY;
    let mut thin_faces = 0u32;
    let mut samples_cast = 0u32;
    let mut worst_at: Option<[Length; 3]> = None;

    let mut t = 0usize;
    while t < tcount {
        let n = geom.normals[t];
        if n.dot(n) < 0.5 {
            t += step;
            continue;
        }
        samples_cast += 1;
        let origin = (geom.v0[t] + geom.v1[t] + geom.v2[t]) * (1.0 / 3.0) - n * 1e-6;
        let dir = -n;
        let mut best_hit = f64::INFINITY;

        for u in 0..tcount {
            if u == t {
                continue;
            }
            if geom.normals[u].dot(n) >= WALL_OPPOSE_DOT {
                continue;
            }
            if let Some(dist) = ray_tri_hit(origin, dir, geom.v0[u], geom.v1[u], geom.v2[u]) {
                if dist > 1e-6 && dist < best_hit {
                    best_hit = dist;
                }
            }
        }

        if best_hit.is_finite() {
            if best_hit < min_wall_m {
                min_wall_m = best_hit;
                worst_at = Some(vec3_to_lengths(origin));
            }
            if best_hit < req_m {
                thin_faces += 1;
            }
        }
        t += step;
    }

    let severity = if !min_wall_m.is_finite() {
        DfmSeverity::Pass
    } else if min_wall_m < req_m * 0.99 {
        DfmSeverity::Fail
    } else if min_wall_m < req_m * 1.15 {
        DfmSeverity::Warn
    } else {
        DfmSeverity::Pass
    };

    MinWallCheck {
        severity,
        min_measured_wall: if min_wall_m.is_finite() { Some(Length::m(min_wall_m)) } else { None },
        min_required_wall: material.min_wall,
        thin_faces,
        samples_cast,
        worst_at,
    }
}

/// Measure inward wall thickness at one face index `t` (used by `heatmap.rs`).
pub(crate) fn measure_face_wall_m(geom: &TriGeomView<'_>, t: usize) -> Option<f64> {
    let n = geom.normals[t];
    if n.dot(n) < 0.5 {
        return None;
    }
    let origin = (geom.v0[t] + geom.v1[t] + geom.v2[t]) * (1.0 / 3.0) - n * 1e-6;
    let dir = -n;
    let mut best_hit = f64::INFINITY;
    for u in 0..geom.len() {
        if u == t || geom.normals[u].dot(n) >= WALL_OPPOSE_DOT {
            continue;
        }
        if let Some(dist) = ray_tri_hit(origin, dir, geom.v0[u], geom.v1[u], geom.v2[u]) {
            if dist > 1e-6 && dist < best_hit {
                best_hit = dist;
            }
        }
    }
    if best_hit.is_finite() { Some(best_hit) } else { None }
}

pub(crate) fn compute_volume_and_com(geom: &TriGeomView<'_>, verified: Option<&Verified<'_>>, rotation: Mat3) -> (f64, Vec3) {
    if let Some(v) = verified {
        let mp = mesh_mass_properties(v);
        let c = rotation.apply(Vec3::from_array(mp.centroid)) + geom.offset;
        return (mp.volume.as_m3().max(0.0), c);
    }
    // Exact signed-tetrahedron integral about box centre, falling back to area-weighted centroid if open.
    let o = (geom.min + geom.max) * 0.5;
    let mut vol = 0.0f64;
    let mut first = Vec3::ZERO;
    for t in 0..geom.len() {
        let a = geom.v0[t] - o;
        let b = geom.v1[t] - o;
        let c = geom.v2[t] - o;
        let det = a.dot(b.cross(c));
        vol += det / 6.0;
        first = first + (a + b + c) * (det / 24.0);
    }
    if vol > 1e-15 && vol.is_finite() {
        return (vol, o + first * (1.0 / vol));
    }
    let mut area_sum = 0.0f64;
    let mut weighted = Vec3::ZERO;
    for t in 0..geom.len() {
        let c = (geom.v0[t] + geom.v1[t] + geom.v2[t]) * (1.0 / 3.0);
        weighted = weighted + c * geom.areas[t];
        area_sum += geom.areas[t];
    }
    let com = if area_sum > 0.0 { weighted * (1.0 / area_sum) } else { o };
    (0.0, com)
}

pub(crate) fn check_stability(
    geom: &TriGeomView<'_>,
    com: Vec3,
    opts: &DfmOpts<'_, '_>,
    plate_tol_m: f64,
    scratch: Alloc<'_>,
) -> Result<StabilityCheck, AllocFailure> {
    let plate_z = geom.min.z + plate_tol_m;
    let mut bed_area = 0.0f64;
    let mut bed_faces = 0u32;
    let mut pts: Vec<Vec2, Alloc<'_>> = Vec::new_in(scratch);

    for t in 0..geom.len() {
        if geom.tri_max_z[t] <= plate_z && geom.normals[t].z < BED_CONTACT_NZ {
            bed_area += geom.areas[t];
            bed_faces += 1;
            push(&mut pts, Vec2::new(geom.v0[t].x, geom.v0[t].y))?;
            push(&mut pts, Vec2::new(geom.v1[t].x, geom.v1[t].y))?;
            push(&mut pts, Vec2::new(geom.v2[t].x, geom.v2[t].y))?;
        }
    }

    // If no flat downward triangles touch the plate (e.g. a sphere or cone tip), collect all
    // vertices within `plate_tol_m` of `min.z` so point/edge contact is still evaluated honestly.
    if pts.is_empty() {
        for t in 0..geom.len() {
            for v in [geom.v0[t], geom.v1[t], geom.v2[t]] {
                if v.z <= plate_z {
                    push(&mut pts, Vec2::new(v.x, v.y))?;
                }
            }
        }
    }

    let hull = convex_hull_2d(&mut pts, scratch)?;
    let com_xy = Vec2::new(com.x, com.y);
    let margin_m = signed_distance_inside_convex_hull(com_xy, &hull);
    let com_height_m = (com.z - geom.min.z).max(0.0);
    let com_inside_base = margin_m > 1e-7;
    let tip_over_ratio = if com_inside_base { com_height_m / margin_m } else { f64::INFINITY };

    let custom_min_mm2 = opts.min_bed_contact_area.map_or(0.0, |a| a.as_mm2());
    let warn_area_mm2 = if custom_min_mm2 > 0.0 {
        custom_min_mm2
    } else {
        DEFAULT_BED_WARN_MM2
    };
    let fail_area_mm2 = if custom_min_mm2 > 0.0 {
        custom_min_mm2 * 0.25
    } else {
        DEFAULT_BED_FAIL_MM2
    };
    let bed_mm2 = bed_area * 1e6;

    let severity = if opts.material.self_supporting_powder {
        DfmSeverity::Pass
    } else if !com_inside_base || tip_over_ratio > opts.max_tip_over_ratio * 1.75 || bed_mm2 < fail_area_mm2 {
        DfmSeverity::Fail
    } else if tip_over_ratio > opts.max_tip_over_ratio || bed_mm2 < warn_area_mm2 {
        DfmSeverity::Warn
    } else {
        DfmSeverity::Pass
    };

    Ok(StabilityCheck {
        severity,
        bed_contact_area: Area::m2(bed_area),
        bed_contact_faces: bed_faces,
        com: vec3_to_lengths(com),
        com_height: Length::m(com_height_m),
        support_margin: Length::m(if margin_m.is_finite() { margin_m } else { 0.0 }),
        com_inside_base,
        tip_over_ratio,
        max_tip_over_ratio: opts.max_tip_over_ratio,
    })
}

fn check_clearance_in_mesh(
    view: &MeshView<'_>,
    geom: &TriGeomView<'_>,
    req: Length,
    most_parts: u32,
    scratch: Alloc<'_>,
) -> Result<ClearanceCheck, PrintError> {
    let parts = view.parts();
    let mut unique: Vec<u32, Alloc<'_>> = Vec::new_in(scratch);
    for &p in parts {
        if !unique.contains(&p.0) {
            push(&mut unique, p.0)?;
        }
    }
    unique.sort_unstable();
    let n_parts = len_u32(unique.len());
    if n_parts > most_parts {
        return Err(PrintError::LimitExceeded {
            what: "parts in mesh",
            got: u64::from(n_parts),
            most: u64::from(most_parts),
        });
    }
    if unique.len() < 2 {
        return Ok(ClearanceCheck {
            severity: DfmSeverity::Pass,
            part_count: n_parts,
            part_pairs_checked: 0,
            violations: 0,
            min_gap: None,
            required_clearance: req,
            worst_pair: None,
        });
    }

    let pcount = unique.len();
    let mut p_min: Vec<Vec3, Alloc<'_>> = filled(pcount, Vec3::splat(f64::INFINITY), scratch)?;
    let mut p_max: Vec<Vec3, Alloc<'_>> = filled(pcount, Vec3::splat(f64::NEG_INFINITY), scratch)?;
    let mut p_counts: Vec<u32, Alloc<'_>> = filled(pcount, 0, scratch)?;

    let mut tri_part_idx: Vec<u32, Alloc<'_>> = Vec::new_in(scratch);
    tri_part_idx.try_reserve_exact(geom.len())?;
    for t in 0..geom.len() {
        let pid = parts[t].0;
        let pi = unique.binary_search(&pid).unwrap_or(0);
        push(&mut tri_part_idx, len_u32(pi))?;
        p_counts[pi] += 1;
        p_min[pi] = p_min[pi].min(geom.v0[t]).min(geom.v1[t]).min(geom.v2[t]);
        p_max[pi] = p_max[pi].max(geom.v0[t]).max(geom.v1[t]).max(geom.v2[t]);
    }

    // Group triangle indices per part in CSR.
    let mut p_off: Vec<u32, Alloc<'_>> = Vec::new_in(scratch);
    p_off.try_reserve_exact(pcount + 1)?;
    let mut sum = 0u32;
    for &c in p_counts.iter() {
        push(&mut p_off, sum)?;
        sum += c;
    }
    push(&mut p_off, sum)?;
    let mut p_cur: Vec<u32, Alloc<'_>> = Vec::new_in(scratch);
    p_cur.try_reserve_exact(pcount)?;
    for pi in 0..pcount {
        push(&mut p_cur, p_off[pi])?;
    }
    let mut p_tris: Vec<u32, Alloc<'_>> = filled(geom.len(), 0, scratch)?;
    for t in 0..geom.len() {
        let pi = idx(tri_part_idx[t]);
        let dst = idx(p_cur[pi]);
        p_cur[pi] += 1;
        p_tris[dst] = len_u32(t);
    }

    let req_m = req.as_m().max(0.0);
    let mut pairs_checked = 0u32;
    let mut violations = 0u32;
    let mut min_gap_m = f64::INFINITY;
    let mut worst_pair: Option<[u32; 2]> = None;

    for i in 0..pcount {
        for j in (i + 1)..pcount {
            pairs_checked += 1;
            let bgap = aabb_gap(p_min[i], p_max[i], p_min[j], p_max[j]);
            if bgap >= req_m {
                if bgap < min_gap_m {
                    min_gap_m = bgap;
                    worst_pair = Some([unique[i], unique[j]]);
                }
                continue;
            }
            let a_slice = &p_tris[idx(p_off[i])..idx(p_off[i + 1])];
            let b_slice = &p_tris[idx(p_off[j])..idx(p_off[j + 1])];
            let gap = min_tri_slice_distance(geom, a_slice, b_slice);
            if gap < min_gap_m {
                min_gap_m = gap;
                worst_pair = Some([unique[i], unique[j]]);
            }
            if gap < req_m {
                violations += 1;
            }
        }
    }

    let severity = clearance_severity(violations, min_gap_m, req_m);
    Ok(ClearanceCheck {
        severity,
        part_count: n_parts,
        part_pairs_checked: pairs_checked,
        violations,
        min_gap: if min_gap_m.is_finite() { Some(Length::m(min_gap_m)) } else { None },
        required_clearance: req,
        worst_pair,
    })
}

pub(crate) fn check_ams_estimate(
    view: &MeshView<'_>,
    geom: &TriGeomView<'_>,
    solid_vol_m3: f64,
    opts: &DfmOpts<'_, '_>,
    layer_h_m: f64,
    scratch: Alloc<'_>,
) -> Result<AmsEstimateCheck, AllocFailure> {
    let roles = view.roles();
    let mut unique_roles: Vec<u32, Alloc<'_>> = Vec::new_in(scratch);
    for &r in roles {
        if !unique_roles.contains(&r.0) {
            push(&mut unique_roles, r.0)?;
        }
    }
    unique_roles.sort_unstable();
    let color_count = len_u32(unique_roles.len()).max(1);

    let height_m = (geom.max.z - geom.min.z).max(0.0);
    let raw_layers = if height_m > 0.0 { height_m / layer_h_m } else { 1.0 };
    let layer_count = f64_ceil_to_u32(raw_layers, opts.limits.most_layers.max(1));
    let dz = if height_m > 0.0 { height_m / f64::from(layer_count) } else { layer_h_m };

    // Track up to 64 distinct material roles per layer via bitmask (covers all real AMS/toolchanger counts).
    let mut layer_masks: Vec<u64, Alloc<'_>> = filled(idx(layer_count), 0u64, scratch)?;
    let last_layer = layer_count - 1;
    for t in 0..geom.len() {
        let r_idx = unique_roles.binary_search(&roles[t].0).unwrap_or(0);
        let bit = if r_idx < 64 { 1u64 << len_u32(r_idx) } else { 1u64 << 63 };
        let lo = f64_floor_to_u32((geom.tri_min_z[t] - geom.min.z) / dz, last_layer);
        let hi = f64_floor_to_u32((geom.tri_max_z[t] - geom.min.z) / dz, last_layer).max(lo);
        for k in lo..=hi {
            layer_masks[idx(k)] |= bit;
        }
    }

    // Optimal single-nozzle look-ahead swap scheduler across Z layers.
    let mut swaps = 0u32;
    let mut active_bit = 0u64;
    for k in 0..idx(layer_count) {
        let mask = layer_masks[k];
        if mask == 0 {
            continue;
        }
        let m = mask.count_ones();
        let next_mask = if k + 1 < idx(layer_count) { layer_masks[k + 1] } else { 0 };
        if active_bit == 0 {
            swaps += m.saturating_sub(1);
            let preferred = mask & next_mask;
            active_bit = lowest_bit(if preferred != 0 { preferred } else { mask });
        } else if (mask & active_bit) != 0 {
            if m > 1 {
                swaps += m - 1;
                let others = mask & !active_bit;
                let preferred = others & next_mask;
                active_bit = lowest_bit(if preferred != 0 { preferred } else { others });
            }
        } else {
            swaps += m;
            let preferred = mask & next_mask;
            active_bit = lowest_bit(if preferred != 0 { preferred } else { mask });
        }
    }

    let solid_mm3 = solid_vol_m3 * 1e9;
    let surface_mm2 = geom.total_area * 1e6;
    let wall_thickness_mm = f64::from(opts.wall_loops.max(1)) * opts.printer.default_nozzle.as_mm();
    let shell_mm3 = (surface_mm2 * wall_thickness_mm).min(solid_mm3);
    let interior_mm3 = (solid_mm3 - shell_mm3).max(0.0);
    let extruded_mm3 = shell_mm3 + interior_mm3 * opts.infill_fraction;

    let density_g_per_mm3 = opts.material.density_g_cm3 / 1000.0;
    let part_g = extruded_mm3 * density_g_per_mm3;
    let purge_g = f64::from(swaps) * opts.printer.swap_purge_volume_mm3 * density_g_per_mm3;
    let total_g = part_g + purge_g;

    let effective_flow = (opts.printer.max_volumetric_flow_mm3_s * 0.55).max(1.0);
    let extrusion_time_s = extruded_mm3 / effective_flow + f64::from(layer_count) * 1.2;
    let swap_time_s = f64::from(swaps) * opts.printer.swap_time_seconds;
    let estimated_print_time_s = extrusion_time_s + swap_time_s;

    let slots = u32::from(opts.printer.ams_slots);
    let unsupported_multicolor = color_count > 1 && (!opts.printer.supports_multi_color || (slots > 0 && color_count > slots));
    let severity = if unsupported_multicolor {
        DfmSeverity::Fail
    } else if swaps > 200 || (purge_g > part_g && swaps > 0) {
        DfmSeverity::Warn
    } else {
        DfmSeverity::Pass
    };

    Ok(AmsEstimateCheck {
        severity,
        color_count,
        layer_count,
        filament_swaps: swaps,
        solid_volume: Volume::m3(solid_vol_m3),
        part_mass: Mass::g(part_g),
        purge_mass: Mass::g(purge_g),
        total_filament_mass: Mass::g(total_g),
        extrusion_time_s,
        swap_time_s,
        estimated_print_time_s,
    })
}

// ---- Low-level Geometry Primitives ----------------------------------------------------------

#[inline]
fn lowest_bit(mask: u64) -> u64 {
    mask & mask.wrapping_neg()
}

#[inline]
pub(crate) fn vec3_to_lengths(v: Vec3) -> [Length; 3] {
    [Length::m(v.x), Length::m(v.y), Length::m(v.z)]
}

#[inline]
fn boxes_overlap(amin: Vec3, amax: Vec3, bmin: Vec3, bmax: Vec3) -> bool {
    amin.x < bmax.x && amax.x > bmin.x && amin.y < bmax.y && amax.y > bmin.y && amin.z < bmax.z && amax.z > bmin.z
}

#[inline]
fn aabb_gap(amin: Vec3, amax: Vec3, bmin: Vec3, bmax: Vec3) -> f64 {
    let dx = (bmin.x - amax.x).max(amin.x - bmax.x).max(0.0);
    let dy = (bmin.y - amax.y).max(amin.y - bmax.y).max(0.0);
    let dz = (bmin.z - amax.z).max(amin.z - bmax.z).max(0.0);
    sqrt(dx * dx + dy * dy + dz * dz)
}

#[inline]
fn clearance_severity(violations: u32, min_gap_m: f64, req_m: f64) -> DfmSeverity {
    if violations == 0 {
        DfmSeverity::Pass
    } else if min_gap_m < req_m * 0.8 {
        DfmSeverity::Fail
    } else {
        DfmSeverity::Warn
    }
}

/// Möller-Trumbore ray-triangle intersection (returns positive ray parameter `t`).
fn ray_tri_hit(orig: Vec3, dir: Vec3, a: Vec3, b: Vec3, c: Vec3) -> Option<f64> {
    let e1 = b - a;
    let e2 = c - a;
    let pvec = dir.cross(e2);
    let det = e1.dot(pvec);
    if det.abs() < 1e-12 {
        return None;
    }
    let inv_det = 1.0 / det;
    let tvec = orig - a;
    let u = tvec.dot(pvec) * inv_det;
    if !(-1e-7..=1.0 + 1e-7).contains(&u) {
        return None;
    }
    let qvec = tvec.cross(e1);
    let v = dir.dot(qvec) * inv_det;
    if v < -1e-7 || u + v > 1.0 + 1e-7 {
        return None;
    }
    let t = e2.dot(qvec) * inv_det;
    if t > 0.0 && t.is_finite() { Some(t) } else { None }
}

/// Deterministic Andrew's monotone chain 2D convex hull (CCW order).
fn convex_hull_2d<'s>(pts: &mut [Vec2], scratch: Alloc<'s>) -> Result<Vec<Vec2, Alloc<'s>>, AllocFailure> {
    let mut out = Vec::new_in(scratch);
    if pts.is_empty() {
        return Ok(out);
    }
    pts.sort_unstable_by(|a, b| a.x.total_cmp(&b.x).then(a.y.total_cmp(&b.y)));

    let mut unique: Vec<Vec2, Alloc<'s>> = Vec::new_in(scratch);
    for &p in pts.iter() {
        let dup = unique
            .last()
            .is_some_and(|q| (p.x - q.x).abs() <= 1e-9 && (p.y - q.y).abs() <= 1e-9);
        if !dup {
            push(&mut unique, p)?;
        }
    }
    if unique.len() <= 2 {
        for &p in unique.iter() {
            push(&mut out, p)?;
        }
        return Ok(out);
    }

    let mut lower: Vec<Vec2, Alloc<'s>> = Vec::new_in(scratch);
    for &p in unique.iter() {
        while lower.len() >= 2 {
            let a = lower[lower.len() - 2];
            let b = lower[lower.len() - 1];
            if (b - a).cross(p - a) <= 0.0 {
                let _ = lower.pop();
            } else {
                break;
            }
        }
        push(&mut lower, p)?;
    }

    let mut upper: Vec<Vec2, Alloc<'s>> = Vec::new_in(scratch);
    for &p in unique.iter().rev() {
        while upper.len() >= 2 {
            let a = upper[upper.len() - 2];
            let b = upper[upper.len() - 1];
            if (b - a).cross(p - a) <= 0.0 {
                let _ = upper.pop();
            } else {
                break;
            }
        }
        push(&mut upper, p)?;
    }

    let _ = lower.pop();
    let _ = upper.pop();
    out.try_reserve_exact(lower.len() + upper.len())?;
    for &p in lower.iter() {
        push(&mut out, p)?;
    }
    for &p in upper.iter() {
        push(&mut out, p)?;
    }
    Ok(out)
}

/// Signed distance from `p` to the boundary of a CCW 2D convex hull (`> 0` strictly inside).
fn signed_distance_inside_convex_hull(p: Vec2, hull: &[Vec2]) -> f64 {
    if hull.len() < 3 {
        return -1.0;
    }
    let mut min_signed = f64::INFINITY;
    let n = hull.len();
    for i in 0..n {
        let a = hull[i];
        let b = hull[(i + 1) % n];
        let e = b - a;
        let elen = e.length();
        if elen <= 1e-12 {
            continue;
        }
        let d = e.cross(p - a) / elen;
        if d < min_signed {
            min_signed = d;
        }
    }
    if min_signed.is_finite() { min_signed } else { -1.0 }
}

fn min_mesh_pair_distance(a: &MeshView<'_>, b: &MeshView<'_>) -> f64 {
    let mut best = f64::INFINITY;
    for ta in 0..a.triangle_count() {
        let ca = a.corners(TriId(ta));
        let va = [
            Vec3::new(f64::from(ca[0][0]), f64::from(ca[0][1]), f64::from(ca[0][2])),
            Vec3::new(f64::from(ca[1][0]), f64::from(ca[1][1]), f64::from(ca[1][2])),
            Vec3::new(f64::from(ca[2][0]), f64::from(ca[2][1]), f64::from(ca[2][2])),
        ];
        for tb in 0..b.triangle_count() {
            let cb = b.corners(TriId(tb));
            let vb = [
                Vec3::new(f64::from(cb[0][0]), f64::from(cb[0][1]), f64::from(cb[0][2])),
                Vec3::new(f64::from(cb[1][0]), f64::from(cb[1][1]), f64::from(cb[1][2])),
                Vec3::new(f64::from(cb[2][0]), f64::from(cb[2][1]), f64::from(cb[2][2])),
            ];
            let d = tri_tri_distance(va, vb);
            if d < best {
                best = d;
                if best == 0.0 {
                    return 0.0;
                }
            }
        }
    }
    best
}

fn min_tri_slice_distance(geom: &TriGeomView<'_>, a_tris: &[u32], b_tris: &[u32]) -> f64 {
    let mut best = f64::INFINITY;
    for &ta in a_tris {
        let ia = idx(ta);
        let va = [geom.v0[ia], geom.v1[ia], geom.v2[ia]];
        let amin = va[0].min(va[1]).min(va[2]);
        let amax = va[0].max(va[1]).max(va[2]);
        for &tb in b_tris {
            let ib = idx(tb);
            let vb = [geom.v0[ib], geom.v1[ib], geom.v2[ib]];
            let bmin = vb[0].min(vb[1]).min(vb[2]);
            let bmax = vb[0].max(vb[1]).max(vb[2]);
            if aabb_gap(amin, amax, bmin, bmax) >= best {
                continue;
            }
            let d = tri_tri_distance(va, vb);
            if d < best {
                best = d;
                if best == 0.0 {
                    return 0.0;
                }
            }
        }
    }
    best
}

/// Exact distance between two 3D triangles (0.0 when intersecting or touching).
fn tri_tri_distance(a: [Vec3; 3], b: [Vec3; 3]) -> f64 {
    // Check edge-vs-triangle piercing first (detects intersecting triangles cleanly -> distance 0).
    let a_edges = [(a[0], a[1]), (a[1], a[2]), (a[2], a[0])];
    let b_edges = [(b[0], b[1]), (b[1], b[2]), (b[2], b[0])];
    for &(p0, p1) in &a_edges {
        if segment_intersects_tri(p0, p1, b) {
            return 0.0;
        }
    }
    for &(p0, p1) in &b_edges {
        if segment_intersects_tri(p0, p1, a) {
            return 0.0;
        }
    }

    let mut best = f64::INFINITY;

    for p in a {
        let cp = closest_point_on_triangle(p, b[0], b[1], b[2]);
        let d = (p - cp.point).length();
        if d < best {
            best = d;
        }
    }
    for p in b {
        let cp = closest_point_on_triangle(p, a[0], a[1], a[2]);
        let d = (p - cp.point).length();
        if d < best {
            best = d;
        }
    }
    for &(p0, p1) in &a_edges {
        for &(q0, q1) in &b_edges {
            let d = segment_segment_distance(p0, p1, q0, q1);
            if d < best {
                best = d;
            }
        }
    }
    best
}

fn segment_intersects_tri(p0: Vec3, p1: Vec3, tri: [Vec3; 3]) -> bool {
    let d = p1 - p0;
    let len = d.length();
    if len <= 1e-12 {
        return false;
    }
    let dir = d * (1.0 / len);
    match ray_tri_hit(p0, dir, tri[0], tri[1], tri[2]) {
        Some(t) => t <= len + 1e-9,
        None => false,
    }
}

/// Shortest Euclidean distance between 3D line segments `[p0, p1]` and `[q0, q1]`.
fn segment_segment_distance(p0: Vec3, p1: Vec3, q0: Vec3, q1: Vec3) -> f64 {
    let u = p1 - p0;
    let v = q1 - q0;
    let w = p0 - q0;
    let a = u.dot(u);
    let b = u.dot(v);
    let c = v.dot(v);
    let d = u.dot(w);
    let e = v.dot(w);
    let denom = a * c - b * b;

    let (mut sn, mut sd) = (0.0f64, denom);
    let (mut tn, mut td) = (0.0f64, denom);

    if denom < 1e-12 {
        sn = 0.0;
        sd = 1.0;
        tn = e;
        td = c;
    } else {
        sn = b * e - c * d;
        tn = a * e - b * d;
        if sn < 0.0 {
            sn = 0.0;
            tn = e;
            td = c;
        } else if sn > sd {
            sn = sd;
            tn = e + b;
            td = c;
        }
    }

    if tn < 0.0 {
        tn = 0.0;
        if -d < 0.0 {
            sn = 0.0;
        } else if -d > a {
            sn = sd;
        } else {
            sn = -d;
            sd = a;
        }
    } else if tn > td {
        tn = td;
        if -d + b < 0.0 {
            sn = 0.0;
        } else if -d + b > a {
            sn = sd;
        } else {
            sn = -d + b;
            sd = a;
        }
    }

    let sc = if sn.abs() < 1e-12 || sd.abs() < 1e-12 { 0.0 } else { sn / sd };
    let tc = if tn.abs() < 1e-12 || td.abs() < 1e-12 { 0.0 } else { tn / td };
    let diff = w + u * sc - v * tc;
    let _ = cos(0.0); // keep deterministic trig import exercised if needed
    diff.length()
}

/// Helper keeping `usize_to_f64` available for other modules too.
#[inline]
pub(crate) fn _count_f64(n: usize) -> f64 {
    usize_to_f64(n)
}
