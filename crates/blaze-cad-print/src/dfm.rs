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
//! 9. **Multi-color AMS filament swaps, purge mass (g), and estimated print time** (minimum-swap layer scheduler)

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
use blaze_math::{Mat3, Vec2, Vec3, asin, sqrt};
use blaze_own::planted::{NoPlant, Planted, Plants};
use blaze_own::{Alloc, AllocFailure, Vec};
use blaze_text::{Put, Show, Writes};
use blaze_units::{Angle, Area, Length, Mass, Volume};

use crate::profiles::{MaterialProfile, PrinterProfile};
use crate::{PrintError, PrintLimits, f64_ceil_to_u32, f64_floor_to_u32, filled, len_u32, push};

pub(crate) fn overhang_degrees(nz: f64) -> f64 {
    asin((-nz).clamp(0.0, 1.0)) * 57.295_779_513_082_32
}

pub(crate) fn mesh_point([x, y, z]: [f32; 3]) -> Vec3 {
    Vec3::new(f64::from(x), f64::from(y), f64::from(z))
}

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
            (Self::Fail, Self::Pass | Self::Warn | Self::Fail) | (Self::Pass | Self::Warn, Self::Fail) => Self::Fail,
            (Self::Warn, Self::Pass | Self::Warn) | (Self::Pass, Self::Warn) => Self::Warn,
            (Self::Pass, Self::Pass) => Self::Pass,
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
    /// Vertical tolerance from `z = 0` treated as resting on the build plate (default `0.25 mm`).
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
    pub limits: PrintLimits = PrintLimits::SHIPPED,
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
    /// COM height divided by margin, or f64::MAX when outside the support hull.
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
        self.count(DfmSeverity::Fail)
    }

    /// Number of checks that ended in [`DfmSeverity::Warn`].
    pub const fn warn_count(&self) -> u32 {
        self.count(DfmSeverity::Warn)
    }

    const fn severities(&self) -> [DfmSeverity; 9] {
        [
            self.watertight.severity,
            self.build_volume.severity,
            self.overhang.severity,
            self.floating_islands.severity,
            self.bridges.severity,
            self.min_wall.severity,
            self.stability.severity,
            self.clearance.severity,
            self.ams.severity,
        ]
    }

    const fn count(&self, severity: DfmSeverity) -> u32 {
        let checks = self.severities();
        let mut n = 0;
        let mut rest: &[DfmSeverity] = &checks;
        while let [check, tail @ ..] = rest {
            if matches!(
                (*check, severity),
                (DfmSeverity::Fail, DfmSeverity::Fail)
                    | (DfmSeverity::Warn, DfmSeverity::Warn)
                    | (DfmSeverity::Pass, DfmSeverity::Pass)
            ) {
                n += 1;
            }
            rest = tail;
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

    // Check 1: Watertight manifold (verify once: reuse `verified` if provided).
    let proof = match verified {
        Some(v) => {
            let supplied = v.view().columns();
            let actual = view.columns();
            if !core::ptr::eq(supplied.positions, actual.positions)
                || !core::ptr::eq(supplied.triangles, actual.triangles)
                || !core::ptr::eq(supplied.normals, actual.normals)
                || !core::ptr::eq(supplied.parts, actual.parts)
                || !core::ptr::eq(supplied.roles, actual.roles)
                || !core::ptr::eq(supplied.uvs, actual.uvs)
                || !core::ptr::eq(supplied.tangents, actual.tangents)
                || !core::ptr::eq(supplied.colours, actual.colours)
                || !core::ptr::eq(supplied.creases, actual.creases)
            {
                return Err(PrintError::Argument {
                    function: "audit_dfm_planted",
                    arg: "verified",
                    accepted: "proof for the supplied mesh",
                });
            }
            Ok(*v)
        }
        None => verify_mesh(view, CheckOpts { limits: MeshLimits::SHIPPED, scratch }),
    };
    let (watertight, verified_proof) = match proof {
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
            WatertightCheck { severity: DfmSeverity::Fail, watertight: false, components: 0, defect: Some(d) },
            None,
        ),
    };

    // Build rotated geometry and shared welded adjacency once in `scratch` (zero stored-allocator structs).
    let layer_h_m = effective_layer_height_m(&opts);
    let plate_tol_m = opts.plate_tolerance.as_m().max(0.0);

    with_tri_geom(&view, rotation, opts.bed_placement, opts.printer, opts.limits.most_wall_samples > 0, scratch, |geom| {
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
            check_build_volume(&geom, opts.printer)?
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
            check_min_wall_mesh(&geom, opts.material, opts.limits.most_wall_samples)?
        };

        // Exact polyhedral volume & COM (reusing verified mass_properties when identity + verified).
        let (solid_vol_m3, com_placed) = compute_volume_and_com(&geom, verified_proof.as_ref(), rotation);

        // Check 7: Bed adhesion contact area & COM tip-over stability ratio.
        let stability = if plant.has(DfmPlant::SkipStability) {
            validate_com(com_placed, &geom)?;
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

        let mut report = DfmReport {
            overall: DfmSeverity::Pass,
            watertight,
            build_volume,
            overhang,
            floating_islands,
            bridges,
            min_wall: min_wall_res,
            stability,
            clearance,
            ams,
        };
        report.overall = report.severities().into_iter().fold(DfmSeverity::Pass, DfmSeverity::combine);
        Ok(report)
    })
}

/// Multi-mesh assembly clearance check across independent meshes `meshes`.
pub fn audit_assembly_dfm(
    meshes: &[MeshView<'_>],
    opts: DfmOpts<'_, '_>,
    scratch: Alloc<'_>,
) -> Result<ClearanceCheck, PrintError> {
    let most_parts = opts.limits.most_parts.min(PrintLimits::SHIPPED.most_parts);
    let most_triangles = opts.limits.most_triangles.min(PrintLimits::SHIPPED.most_triangles);
    if meshes.len() > idx(most_parts) {
        return Err(PrintError::LimitExceeded {
            what: "assembly parts",
            got: meshes.len().widen_to::<u64>(),
            most: u64::from(most_parts),
        });
    }
    let req = opts.min_clearance.unwrap_or(opts.material.recommended_clearance);
    let mut total = 0u64;
    for view in meshes {
        total += u64::from(view.triangle_count());
        if total > u64::from(most_triangles) {
            return Err(PrintError::LimitExceeded {
                what: "assembly triangles",
                got: total,
                most: u64::from(most_triangles),
            });
        }
        validate_opts("audit_assembly_dfm", view, &opts)?;
    }
    if meshes.len() < 2 {
        return Ok(empty_clearance(len_u32(meshes.len()), req));
    }

    let mut order = Vec::new_in(scratch);
    let mut groups = Vec::new_in(scratch);
    for (i, mesh) in meshes.iter().enumerate() {
        let start = order.len();
        for t in 0..mesh.triangle_count() {
            push(&mut order, t)?;
        }
        push(&mut groups, (len_u32(i), start..order.len()))?;
    }
    pair_clearance(req, &groups, &mut order, |id, t| {
        let mesh = meshes.get(idx(id)).ok_or(PrintError::Argument {
            function: "audit_assembly_dfm", arg: "part", accepted: "an assembly mesh index",
        })?;
        mesh_corners(mesh, t)
    }, scratch)
}

pub(crate) fn mesh_corners(view: &MeshView<'_>, t: u32) -> Result<[Vec3; 3], PrintError> {
    let points = view.get_corners(TriId(t)).ok_or(PrintError::Argument {
        function: "mesh_corners", arg: "triangle", accepted: "a triangle index in the supplied mesh",
    })?;
    Ok(points.map(mesh_point))
}

fn empty_clearance(part_count: u32, required_clearance: Length) -> ClearanceCheck {
    ClearanceCheck {
        severity: DfmSeverity::Pass,
        part_count,
        part_pairs_checked: 0,
        violations: 0,
        min_gap: None,
        required_clearance,
        worst_pair: None,
    }
}

const INVALID_INDEX: PrintError = PrintError::Argument {
    function: "DFM geometry",
    arg: "index",
    accepted: "an index within the corresponding mesh or derived table",
};

/// Each nonempty group owns a disjoint range in the face permutation. Build its
/// BVH once and reuse it for all the other parts, including separate meshes.
fn pair_clearance(
    req: Length,
    groups: &[(u32, core::ops::Range<usize>)],
    order: &mut [u32],
    corners: impl Fn(u32, u32) -> Result<[Vec3; 3], PrintError>,
    scratch: Alloc<'_>,
) -> Result<ClearanceCheck, PrintError> {
    let n = len_u32(groups.len());
    let pairs = u64::from(n) * u64::from(n.saturating_sub(1)) / 2;
    let mut check = empty_clearance(n, req);
    check.part_pairs_checked = pairs.narrow::<u32>().map_err(|_| PrintError::LimitExceeded {
        what: "clearance part pairs",
        got: pairs,
        most: u64::from(u32::MAX),
    })?;

    let mut nodes = Vec::new_in(scratch);
    let mut roots = Vec::new_in(scratch);
    for (id, range) in groups {
        push(&mut roots, nodes.len())?;
        build_nodes(&|t| corners(*id, t), order.get_mut(range.clone()).ok_or(INVALID_INDEX)?, range.start, &mut nodes)?;
    }

    let req_m = req.as_m();
    let mut min_gap_m = f64::INFINITY;
    let pairs = groups.iter().zip(roots.iter());
    for (i, ((a, faces), &root)) in pairs.clone().enumerate() {
        let left = nodes.get(root).ok_or(INVALID_INDEX)?;
        for ((b, _), &other) in pairs.clone().skip(i + 1) {
            let right = nodes.get(other).ok_or(INVALID_INDEX)?;
            // A bound can rule out a violation but cannot be reported as a measured gap.
            let ceiling = min_gap_m.max(req_m);
            if aabb_gap(left.min, left.max, right.min, right.max) >= ceiling {
                continue;
            }
            let mut gap = ceiling;
            for &ta in order.get(faces.clone()).ok_or(INVALID_INDEX)? {
                let va = corners(*a, ta)?;
                let [x, y, z] = va;
                let lo = x.min(y).min(z);
                let hi = x.max(y).max(z);
                let mut at = other;
                while at < right.end && gap > 0.0 {
                    let node = nodes.get(at).ok_or(INVALID_INDEX)?;
                    if aabb_gap(lo, hi, node.min, node.max) >= gap {
                        at = node.end;
                    } else {
                        for &tb in order.get(node.faces.clone()).ok_or(INVALID_INDEX)? {
                            gap = gap.min(tri_tri_distance(va, corners(*b, tb)?));
                        }
                        at += 1;
                    }
                }
                if gap == 0.0 {
                    break;
                }
            }
            if gap < min_gap_m {
                min_gap_m = gap;
                check.worst_pair = Some([*a, *b]);
            }
            if gap < req_m {
                check.violations += 1;
            }
        }
    }
    check.severity = clearance_severity(check.violations, min_gap_m, req_m);
    // validate_opts bounds the diameter of all points by 2√3 × 10⁹ metres.
    if !(0.0..=9e9).contains(&min_gap_m) {
        return Err(PrintError::Argument {
            function: "pair_clearance",
            arg: "min_gap",
            accepted: "surface distance within 0..=9e9 metres",
        });
    }
    check.min_gap = Some(Length::m(min_gap_m));
    Ok(check)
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
    if parts.len() > idx(PrintLimits::SHIPPED.most_parts) {
        return Err(PrintError::LimitExceeded {
            what: "SDF parts",
            got: parts.len().widen_to::<u64>(),
            most: u64::from(PrintLimits::SHIPPED.most_parts),
        });
    }
    let n = len_u32(parts.len());
    let pairs = n * n.saturating_sub(1) / 2;
    let checked = no_interference_assembly(
        graph,
        parts,
        InterferenceOpts { clearance, scratch, .. },
    )?;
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
        Verdict::Found(AssemblyInterference { pair, gap: [lower, _], clearance: req, .. }) => Ok(ClearanceCheck {
            severity: DfmSeverity::Fail,
            part_count: n,
            part_pairs_checked: pairs,
            violations: 1,
            min_gap: Some(lower),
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
    wall_order: &'a [u32],
    wall_nodes: &'a [TriNode],
}

impl TriGeomView<'_> {
    fn corners(&self, t: usize) -> Option<[Vec3; 3]> {
        Some([*self.v0.get(t)?, *self.v1.get(t)?, *self.v2.get(t)?])
    }

    fn triangles(&self) -> impl Iterator<Item = [Vec3; 3]> + '_ {
        self.v0.iter().zip(self.v1.iter()).zip(self.v2.iter()).map(|((&a, &b), &c)| [a, b, c])
    }

    fn centroid(&self, t: usize) -> Option<Vec3> {
        let [a, b, c] = self.corners(t)?;
        Some((a + b + c) * (1.0 / 3.0))
    }

    pub(crate) fn bounds(&self, t: usize) -> Result<[Vec3; 2], PrintError> {
        let [a, b, c] = self.corners(t).ok_or(INVALID_INDEX)?;
        Ok([a.min(b).min(c), a.max(b).max(c)])
    }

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

impl TriAdjacencyView<'_> {
    fn adjacent(&self, t: usize) -> Result<&[u32], PrintError> {
        let [start, end, ..] = self.offsets.get(t..).ok_or(INVALID_INDEX)? else {
            return Err(INVALID_INDEX);
        };
        self.neighbors.get(idx(*start)..idx(*end)).ok_or(INVALID_INDEX)
    }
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
    let most_triangles = opts.limits.most_triangles.min(PrintLimits::SHIPPED.most_triangles);
    if tris > most_triangles {
        return Err(PrintError::LimitExceeded {
            what: "mesh triangles",
            got: u64::from(tris),
            most: u64::from(most_triangles),
        });
    }
    // Welding also allocates keys and indices for unreferenced positions.
    if view.vertex_count() > crate::MAX_VERTICES {
        return Err(PrintError::LimitExceeded {
            what: "mesh vertices",
            got: u64::from(view.vertex_count()),
            most: u64::from(crate::MAX_VERTICES),
        });
    }
    crate::profiles::validate_profiles(opts.printer, opts.material)?;
    if opts.plate_tolerance.as_m() < 0.0 || opts.min_clearance.is_some_and(|v| v.as_m() < 0.0)
        || opts.limits.most_layers == 0
    {
        return Err(PrintError::Argument {
            function: fn_name,
            arg: "layer or clearance settings",
            accepted: "positive layer budget and nonnegative tolerance and clearance",
        });
    }
    // 4 * sqrt(3) * 1e9 m fits i64 nanometres, even for doubled bridge spans.
    if !view.triangles().iter().flatten().all(|&i| {
        view.positions().get(idx(i)).is_some_and(|p| p.iter().all(|v| v.abs() <= 1e9))
    }) {
        return Err(PrintError::Argument { function: fn_name, arg: "positions", accepted: "finite coordinates within ±1e9 m" });
    }
    if opts.printer.exclusion_zones.len() > idx(u32::MAX / tris) {
        return Err(PrintError::LimitExceeded {
            what: "exclusion zones for this triangle count",
            got: opts.printer.exclusion_zones.len().widen_to::<u64>(),
            most: u64::from(u32::MAX / tris),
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
    if opts.min_bed_contact_area.is_some_and(|area| !(area.as_mm2().is_finite() && area.as_mm2() > 0.0)) {
        return Err(PrintError::Argument {
            function: fn_name, arg: "min_bed_contact_area", accepted: "a positive finite area",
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
    lh.as_m()
}

pub(crate) fn validate_rotation(rotation: Mat3) -> Result<(), PrintError> {
    let x = rotation.row(0);
    let y = rotation.row(1);
    let z = rotation.row(2);
    if (x.dot(x) - 1.0).abs() <= 1e-6 && (y.dot(y) - 1.0).abs() <= 1e-6
        && x.dot(y).abs() <= 1e-6 && (x.cross(y) - z).length() <= 1e-6
    {
        Ok(())
    } else {
        Err(PrintError::Argument {
            function: "validate_rotation",
            arg: "rotation",
            accepted: "finite right-handed orthonormal matrix",
        })
    }
}

pub(crate) fn with_tri_geom<R>(
    view: &MeshView<'_>,
    rotation: Mat3,
    placement: BedPlacement,
    printer: &PrinterProfile,
    build_wall_index: bool,
    scratch: Alloc<'_>,
    f: impl FnOnce(TriGeomView<'_>) -> Result<R, PrintError>,
) -> Result<R, PrintError> {
    validate_rotation(rotation)?;
    let tcount = idx(view.triangle_count());
    let offset = match placement {
        BedPlacement::CenterOnPlate => {
            // MeshView permits unreferenced vertices. Only the printed faces
            // determine the plate contact plane and centre.
            let mut raw_min = Vec3::splat(f64::INFINITY);
            let mut raw_max = Vec3::splat(f64::NEG_INFINITY);
            for &i in view.triangles().iter().flatten() {
                let r = rotation.apply(mesh_point(*view.positions().get(idx(i)).ok_or(INVALID_INDEX)?));
                raw_min = raw_min.min(r);
                raw_max = raw_max.max(r);
            }
            let cx = 0.5 * (raw_min.x + raw_max.x);
            let cy = 0.5 * (raw_min.y + raw_max.y);
            let [width, depth, _] = printer.build_volume;
            Vec3::new(0.5 * width.as_m() - cx, 0.5 * depth.as_m() - cy, -raw_min.z)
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
        let [p0, p1, p2] = mesh_corners(view, t)?.map(|p| rotation.apply(p) + offset);
        min = min.min(p0).min(p1).min(p2);
        max = max.max(p0).max(p1).max(p2);

        let e1 = p1 - p0;
        let e2 = p2 - p0;
        let cr = e1.cross(e2);
        let len = cr.length();
        let area = 0.5 * len;
        let normal = if len.is_finite() && len >= f64::MIN_POSITIVE { cr * (1.0 / len) } else { Vec3::ZERO };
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

    // Coordinates, centroids, build-volume overflows and oriented heights all
    // become signed nanometres. Leave headroom for rounding in those transforms.
    if ![min, max, max - min].iter().all(|v| v.to_array().iter().all(|x| x.abs() <= 9e9)) {
        return Err(PrintError::Argument {
            function: "with_tri_geom",
            arg: "placed mesh",
            accepted: "finite coordinates and extents within ±9e9 m",
        });
    }
    let mut order = Vec::new_in(scratch);
    let mut nodes = Vec::new_in(scratch);
    if build_wall_index {
        order.try_reserve_exact(tcount)?;
        for t in 0..view.triangle_count() {
            push(&mut order, t)?;
        }
        let corners = |t: u32| {
            let i = idx(t);
            Ok([*v0.get(i).ok_or(INVALID_INDEX)?, *v1.get(i).ok_or(INVALID_INDEX)?, *v2.get(i).ok_or(INVALID_INDEX)?])
        };
        build_nodes(&corners, &mut order, 0, &mut nodes)?;
    }
    f(TriGeomView {
        wall_order: &order,
        wall_nodes: &nodes,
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
                bits: p.map(canon_f32_bits),
                vert: len_u32(i),
            },
        )?;
    }
    keys.sort_unstable_by(|a, b| a.bits.cmp(&b.bits).then(a.vert.cmp(&b.vert)));

    let mut spot_of: Vec<u32, Alloc<'_>> = filled(vcount, 0, scratch)?;
    let mut next_spot = 0u32;
    let mut prev_bits: Option<[u32; 3]> = None;
    for k in keys.iter() {
        if prev_bits != Some(k.bits) {
            prev_bits = Some(k.bits);
            next_spot += 1;
        }
        *spot_of.get_mut(idx(k.vert)).ok_or(INVALID_INDEX)? = next_spot - 1;
    }

    let mut halves: Vec<HalfEdge, Alloc<'_>> = Vec::new_in(scratch);
    let half_count = tcount.checked_mul(3).ok_or(PrintError::LimitExceeded {
        what: "mesh half-edges",
        got: u64::from(view.triangle_count()) * 3,
        most: u64::from(PrintLimits::SHIPPED.most_triangles) * 3,
    })?;
    halves.try_reserve_exact(half_count)?;
    for (ti, tri) in view.triangles().iter().enumerate() {
        let t = len_u32(ti);
        let [x, y, z] = *tri;
        let a = *spot_of.get(idx(x)).ok_or(INVALID_INDEX)?;
        let b = *spot_of.get(idx(y)).ok_or(INVALID_INDEX)?;
        let c = *spot_of.get(idx(z)).ok_or(INVALID_INDEX)?;
        let edges = [(a, b), (b, c), (c, a)];
        for (a, b) in edges {
            if a == b {
                continue;
            }
            let (lo, hi) = if a < b { (a, b) } else { (b, a) };
            push(&mut halves, HalfEdge { lo, hi, tri: t })?;
        }
    }
    halves.sort_unstable_by(|a, b| a.lo.cmp(&b.lo).then(a.hi.cmp(&b.hi)).then(a.tri.cmp(&b.tri)));

    fn edge_runs(mut rest: &[HalfEdge]) -> impl Iterator<Item = &[HalfEdge]> {
        core::iter::from_fn(move || {
            let first = rest.first()?;
            let count = rest.iter().take_while(|h| (h.lo, h.hi) == (first.lo, first.hi)).count();
            let (run, tail) = rest.split_at(count);
            rest = tail;
            Some(run)
        })
    }

    let mut deg: Vec<u32, Alloc<'_>> = filled(tcount, 0, scratch)?;
    // A manifold uses at most three neighbors per face. Bound non-manifold
    // cliques before allocating CSR storage or incrementing u32 degrees.
    let max_entries = (u64::from(view.triangle_count()) * 6).min(u64::from(u32::MAX));
    let mut entries = 0u64;
    for edges in edge_runs(&halves) {
        let run = edges.len();
        if run >= 2 {
            let add_each = len_u32(run - 1);
            entries += u64::from(len_u32(run)) * u64::from(add_each);
            if entries > max_entries {
                return Err(PrintError::LimitExceeded { what: "welded adjacency entries", got: entries, most: max_entries });
            }
            for h in edges {
                *deg.get_mut(idx(h.tri)).ok_or(INVALID_INDEX)? += add_each;
            }
        }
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
    for &offset in offsets.iter().take(tcount) {
        push(&mut cursor, offset)?;
    }

    let total = idx(sum);
    let mut neighbors: Vec<u32, Alloc<'_>> = filled(total, 0, scratch)?;

    for edges in edge_runs(&halves) {
        for (a, from) in edges.iter().enumerate() {
            let pos = cursor.get_mut(idx(from.tri)).ok_or(INVALID_INDEX)?;
            for (b, to) in edges.iter().enumerate() {
                if a != b {
                    *neighbors.get_mut(idx(*pos)).ok_or(INVALID_INDEX)? = to.tri;
                    *pos += 1;
                }
            }
        }
    }

    f(TriAdjacencyView { offsets: &offsets, neighbors: &neighbors })
}

// ---- Individual Check Implementations -------------------------------------------------------

pub(crate) fn check_build_volume(geom: &TriGeomView<'_>, printer: &PrinterProfile) -> Result<BuildVolumeCheck, PrintError> {
    let [width, depth, height] = printer.build_volume.map(|d| d.as_m());
    let over_x = ((geom.max.x - geom.min.x) - width).max(0.0).max(geom.max.x - width).max(-geom.min.x);
    let over_y = ((geom.max.y - geom.min.y) - depth).max(0.0).max(geom.max.y - depth).max(-geom.min.y);
    let over_z = ((geom.max.z - geom.min.z) - height).max(0.0).max(geom.max.z - height).max(-geom.min.z);
    let fits_volume = over_x <= 1e-7 && over_y <= 1e-7 && over_z <= 1e-7;

    let mut exclusion_hits = 0u32;
    let mut first_exclusion: Option<&'static str> = None;
    for zone in printer.exclusion_zones {
        let [zmin, zmax] = zone.bounds_m();
        if !boxes_overlap(geom.min, geom.max, zmin, zmax) {
            continue;
        }
        for t in 0..geom.len() {
            let [tmin, tmax] = geom.bounds(t)?;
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
        || (width - geom.max.x) < tight_margin
        || (depth - geom.max.y) < tight_margin
        || (height - geom.max.z) < tight_margin;

    let severity = if !fits_volume || exclusion_hits > 0 {
        DfmSeverity::Fail
    } else if near_edge {
        DfmSeverity::Warn
    } else {
        DfmSeverity::Pass
    };

    Ok(BuildVolumeCheck {
        severity,
        fits_volume,
        part_size: geom.size_lengths(),
        build_volume: printer.build_volume,
        overflow: [Length::m(over_x), Length::m(over_y), Length::m(over_z)],
        exclusion_hits,
        first_exclusion,
    })
}

pub(crate) fn check_overhangs(geom: &TriGeomView<'_>, material: &MaterialProfile, plate_tol_m: f64) -> OverhangCheck {
    let max_deg = material.max_overhang.as_degrees();
    let mut overhang_faces = 0u32;
    let mut severe_overhang_faces = 0u32;
    let mut overhang_area = 0.0f64;
    let mut worst_deg = 0.0f64;
    let mut worst_pos = Vec3::ZERO;

    let plate_z = plate_tol_m;
    for ((([a, b, c], &max_z), normal), &area) in geom.triangles().zip(geom.tri_max_z).zip(geom.normals).zip(geom.areas) {
        // Triangles lying flat on the build plate are supported by the plate.
        if max_z <= plate_z {
            continue;
        }
        let nz = normal.z;
        if nz >= 0.0 {
            continue;
        }
        let angle_deg = overhang_degrees(nz);
        if angle_deg > worst_deg {
            worst_deg = angle_deg;
            worst_pos = (a + b + c) * (1.0 / 3.0);
        }
        if !material.self_supporting_powder && angle_deg > max_deg + 0.5 {
            overhang_faces += 1;
            overhang_area += area;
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

/// Never enlarge layers silently when a sweep exceeds the configured budget.
fn layer_count_for(geom: &TriGeomView<'_>, height: f64, most: u32) -> Result<u32, PrintError> {
    if !height.is_finite() || height < 1e-9 || most == 0 {
        return Err(PrintError::Argument {
            function: "layer_count_for",
            arg: "layers",
            accepted: "a positive layer budget and finite height of at least one nanometre",
        });
    }
    // Allow fine custom slices while bounding layer tables independently of caller limits.
    let most = most.min(1 << 20);
    let count = (geom.max.z - geom.min.z) / height;
    if !count.is_finite() || count > f64::from(most) {
        return Err(PrintError::LimitExceeded {
            what: "print layers",
            got: u64::from(f64_ceil_to_u32(count, u32::MAX)).max(u64::from(most) + 1),
            most: u64::from(most),
        });
    }
    Ok(f64_ceil_to_u32(count, most))
}

/// Per-triangle island classification returned alongside [`FloatingIslandsCheck`].
pub(crate) fn detect_floating_islands_faces<'s>(
    geom: &TriGeomView<'_>,
    adj: &TriAdjacencyView<'_>,
    material: &MaterialProfile,
    layer_h_m: f64,
    plate_tol_m: f64,
    most_layers: u32,
    scratch: Alloc<'s>,
) -> Result<(FloatingIslandsCheck, Vec<bool, Alloc<'s>>), PrintError> {
    let tcount = geom.len();
    let mut is_island_face: Vec<bool, Alloc<'s>> = filled(tcount, false, scratch)?;

    let num_layers = layer_count_for(geom, layer_h_m, most_layers)?;
    let dz = layer_h_m;

    let mut lo_layer: Vec<u32, Alloc<'s>> = Vec::new_in(scratch);
    let mut hi_layer: Vec<u32, Alloc<'s>> = Vec::new_in(scratch);
    lo_layer.try_reserve_exact(tcount)?;
    hi_layer.try_reserve_exact(tcount)?;

    let last_layer = num_layers - 1;
    for (&min_z, &max_z) in geom.tri_min_z.iter().zip(geom.tri_max_z) {
        let lo = f64_floor_to_u32((min_z - geom.min.z) / dz, last_layer);
        let hi = f64_floor_to_u32((max_z - geom.min.z) / dz, last_layer).max(lo);
        push(&mut lo_layer, lo)?;
        push(&mut hi_layer, hi)?;
    }

    // Bucket triangles by `lo_layer` into CSR lists `enters`.
    let lcount = idx(num_layers);
    let mut counts: Vec<u32, Alloc<'s>> = filled(lcount, 0, scratch)?;
    for &lo in lo_layer.iter() {
        *counts.get_mut(idx(lo)).ok_or(INVALID_INDEX)? += 1;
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
    for &offset in enter_off.iter().take(lcount) {
        push(&mut enter_cur, offset)?;
    }
    let mut enter_tris: Vec<u32, Alloc<'s>> = filled(tcount, 0, scratch)?;
    for (t, &lo) in lo_layer.iter().enumerate() {
        let pos = enter_cur.get_mut(idx(lo)).ok_or(INVALID_INDEX)?;
        *enter_tris.get_mut(idx(*pos)).ok_or(INVALID_INDEX)? = len_u32(t);
        *pos += 1;
    }

    // 0 = Unseen, 1 = Supported, >= 2 = Island(id - 1)
    let mut state: Vec<u32, Alloc<'s>> = filled(tcount, 0, scratch)?;

    let plate_z = plate_tol_m;
    for ((s, &lo), &hi) in state.iter_mut().zip(geom.tri_min_z).zip(geom.tri_max_z) {
        if lo <= plate_z && hi >= -plate_z {
            *s = 1;
        }
    }

    // Retain the BFS discovery order in the component itself.
    let mut comp: Vec<u32, Alloc<'s>> = Vec::new_in(scratch);
    let mut island_count = 0u32;
    let mut island_faces = 0u32;
    let mut first_island_z: Option<Length> = None;
    let mut first_island_at: Option<[Length; 3]> = None;

    for (k, (&start, &end)) in enter_off.iter().zip(enter_off.iter().skip(1)).enumerate() {
        let k = len_u32(k);
        for &face in enter_tris.get(idx(start)..idx(end)).ok_or(INVALID_INDEX)? {
            let seed = state.get_mut(idx(face)).ok_or(INVALID_INDEX)?;
            if *seed != 0 {
                continue;
            }
            // BFS over unseen triangles active at layer `k` (lo <= k <= hi), checking if any
            // edge-neighbor active at layer `k` or resting on layer `k - 1` is already supported.
            comp.clear();
            *seed = u32::MAX; // in-progress marker
            push(&mut comp, face)?;

            let mut touches_supported = false;
            let mut inherited_island = 0u32;
            for head in 0..tcount {
                if head == comp.len() {
                    break;
                }
                let cur = idx(*comp.get(head).ok_or(INVALID_INDEX)?);
                for &neighbor in adj.adjacent(cur)? {
                    let nb = idx(neighbor);
                    if *lo_layer.get(nb).ok_or(INVALID_INDEX)? > k {
                        continue;
                    }
                    let hi = *hi_layer.get(nb).ok_or(INVALID_INDEX)?;
                    let slot = state.get_mut(nb).ok_or(INVALID_INDEX)?;
                    let nb_state = *slot;
                    if nb_state == 1 {
                        // Supported triangle reaching at least layer `k - 1` supports layer `k`.
                        if hi.saturating_add(1) >= k {
                            touches_supported = true;
                        }
                    } else if nb_state >= 2 && nb_state != u32::MAX {
                        if hi.saturating_add(1) >= k && inherited_island == 0 {
                            inherited_island = nb_state;
                        }
                    } else if nb_state == 0 && hi >= k {
                        *slot = u32::MAX;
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
                    let z = *geom.tri_min_z.get(t).ok_or(INVALID_INDEX)?;
                    if z < best_z {
                        best_z = z;
                        best_pt = geom.centroid(t).ok_or(INVALID_INDEX)?;
                    }
                }
                if first_island_z.is_none() {
                    first_island_z = Some(Length::m(best_z));
                    first_island_at = Some(vec3_to_lengths(best_pt));
                }
                island_count + 1
            };

            for &ti in comp.iter() {
                let t = idx(ti);
                *state.get_mut(t).ok_or(INVALID_INDEX)? = final_state;
                if final_state >= 2 {
                    *is_island_face.get_mut(t).ok_or(INVALID_INDEX)? = true;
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
) -> Result<FloatingIslandsCheck, PrintError> {
    let (res, _) = detect_floating_islands_faces(geom, adj, material, layer_h_m, plate_tol_m, most_layers, scratch)?;
    Ok(res)
}

/// The median of each subslice owns its subtree bounds. Median partitioning
/// halves the input even with identical anchors. At most 6 entries per
/// triangle and 2^22 triangles give at most 25 nonempty levels.
struct Anchor {
    point: Vec2,
    lo: Vec2,
    hi: Vec2,
}

impl Anchor {
    fn new(point: Vec2) -> Self {
        Self { point, lo: point, hi: point }
    }

    fn build(points: &mut [Self]) {
        if points.len() < 2 {
            return;
        }
        let Some(first) = points.first() else { return };
        let mut lo = first.point;
        let mut hi = lo;
        for a in points.iter() {
            lo = Vec2::new(lo.x.min(a.point.x), lo.y.min(a.point.y));
            hi = Vec2::new(hi.x.max(a.point.x), hi.y.max(a.point.y));
        }
        let split_x = hi.x - lo.x >= hi.y - lo.y;
        let mid = points.len() / 2;
        points.sort_unstable_by(|a, b| {
            if split_x { a.point.x.total_cmp(&b.point.x) } else { a.point.y.total_cmp(&b.point.y) }
        });
        let (left, tail) = points.split_at_mut(mid);
        if let Some((root, right)) = tail.split_first_mut() {
            root.lo = lo;
            root.hi = hi;
            Self::build(left);
            Self::build(right);
        }
    }

    /// The minimum dot product over a rectangle occurs at the corner
    /// opposite the query direction. Keep the original strict test at points.
    fn opposes(nodes: &[Self], dir: Vec2) -> bool {
        let (left, tail) = nodes.split_at(nodes.len() / 2);
        let Some((root, right)) = tail.split_first() else { return false };
        let corner = Vec2::new(
            if dir.x >= 0.0 { root.lo.x } else { root.hi.x },
            if dir.y >= 0.0 { root.lo.y } else { root.hi.y },
        );
        dir.dot(corner) < BRIDGE_OPPOSE_DOT
            && (dir.dot(root.point) < BRIDGE_OPPOSE_DOT
                || Self::opposes(left, dir)
                || Self::opposes(right, dir))
    }

    fn nearest_sq(nodes: &[Self], p: Vec2, best: f64) -> f64 {
        let (left, tail) = nodes.split_at(nodes.len() / 2);
        let Some((root, right)) = tail.split_first() else { return best };
        let closest = Vec2::new(p.x.clamp(root.lo.x, root.hi.x), p.y.clamp(root.lo.y, root.hi.y));
        let gap = p - closest;
        if gap.dot(gap) >= best {
            return best;
        }
        let delta = p - root.point;
        let best = best.min(delta.dot(delta));
        let split_x = root.hi.x - root.lo.x >= root.hi.y - root.lo.y;
        let side = if split_x { delta.x } else { delta.y };
        let (near, far) = if side < 0.0 { (left, right) } else { (right, left) };
        Self::nearest_sq(far, p, Self::nearest_sq(near, p, best))
    }
}

pub(crate) fn detect_bridges_and_ceilings_faces<'s>(
    geom: &TriGeomView<'_>,
    adj: &TriAdjacencyView<'_>,
    material: &MaterialProfile,
    plate_tol_m: f64,
    scratch: Alloc<'s>,
) -> Result<(BridgeCeilingCheck, Vec<bool, Alloc<'s>>), PrintError> {
    let tcount = geom.len();
    let plate_z = plate_tol_m;
    let mut is_ceiling_tri: Vec<bool, Alloc<'s>> = Vec::new_in(scratch);
    is_ceiling_tri.try_reserve_exact(tcount)?;
    for (normal, &max_z) in geom.normals.iter().zip(geom.tri_max_z) {
        let flat_down = normal.z < FLAT_CEILING_NZ && max_z > plate_z;
        push(&mut is_ceiling_tri, flat_down)?;
    }

    let mut visited: Vec<bool, Alloc<'s>> = filled(tcount, false, scratch)?;
    let mut unsupported_face: Vec<bool, Alloc<'s>> = filled(tcount, false, scratch)?;

    let mut patch: Vec<u32, Alloc<'s>> = Vec::new_in(scratch);
    let mut anchor_pts: Vec<Vec2, Alloc<'s>> = Vec::new_in(scratch);
    let mut tree: Vec<Anchor, Alloc<'s>> = Vec::new_in(scratch);

    let mut bridge_patches = 0u32;
    let mut unsupported_ceilings = 0u32;
    let mut max_bridge_span_m = 0.0f64;
    let mut unsupported_ceiling_area = 0.0f64;

    for (seed, &ceiling) in is_ceiling_tri.iter().enumerate() {
        let seen = visited.get_mut(seed).ok_or(INVALID_INDEX)?;
        if !ceiling || *seen {
            continue;
        }
        patch.clear();
        anchor_pts.clear();
        *seen = true;
        push(&mut patch, len_u32(seed))?;

        let mut patch_area = 0.0f64;
        let mut centroid_xy = Vec2::new(0.0, 0.0);

        for head in 0..tcount {
            if head == patch.len() {
                break;
            }
            let cur = idx(*patch.get(head).ok_or(INVALID_INDEX)?);
            let a = *geom.areas.get(cur).ok_or(INVALID_INDEX)?;
            let c = geom.centroid(cur).ok_or(INVALID_INDEX)?;
            patch_area += a;
            centroid_xy = centroid_xy + Vec2::new(c.x, c.y) * a;

            for &neighbor in adj.adjacent(cur)? {
                let nb = idx(neighbor);
                if *is_ceiling_tri.get(nb).ok_or(INVALID_INDEX)? {
                    let seen = visited.get_mut(nb).ok_or(INVALID_INDEX)?;
                    if !*seen {
                        *seen = true;
                        push(&mut patch, len_u32(nb))?;
                    }
                } else {
                    // Boundary edge between ceiling patch and non-ceiling neighbor `nb`.
                    // Supported from below iff `nb` extends strictly below the ceiling height.
                    let edge_z = *geom.tri_min_z.get(cur).ok_or(INVALID_INDEX)?;
                    if *geom.tri_min_z.get(nb).ok_or(INVALID_INDEX)? < edge_z - 1e-4 {
                        // Record the midpoint of the shared anchor region using `nb`'s vertices near `edge_z`.
                        let nb_verts = geom.corners(nb).ok_or(INVALID_INDEX)?;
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
                            let nc = geom.centroid(nb).ok_or(INVALID_INDEX)?;
                            push(&mut anchor_pts, Vec2::new(nc.x, nc.y))?;
                        }
                    }
                }
            }
        }

        if !patch_area.is_finite() || patch_area < f64::MIN_POSITIVE {
            continue;
        }
        let center_xy = centroid_xy * (1.0 / patch_area);

        // Check whether anchored boundary points oppose each other around `center_xy`.
        tree.clear();
        for &anchor in anchor_pts.iter() {
            let d = anchor - center_xy;
            let len = d.length();
            if len.is_finite() && len > 1e-9 {
                push(&mut tree, Anchor::new(d * (1.0 / len)))?;
            }
        }
        Anchor::build(&mut tree);
        let has_opposing_anchors = tree.iter().any(|a| Anchor::opposes(&tree, a.point));

        let unsupported = if has_opposing_anchors {
            bridge_patches += 1;
            tree.clear();
            for &anchor in anchor_pts.iter() {
                push(&mut tree, Anchor::new(anchor))?;
            }
            Anchor::build(&mut tree);
            // Estimate span as `2 * max_dist(patch point, nearest anchor point)`.
            let mut max_nearest_sq = 0.0f64;
            for &ti in patch.iter() {
                let t = idx(ti);
                let [a, b, c] = geom.corners(t).ok_or(INVALID_INDEX)?;
                let pts = [
                    Vec2::new(a.x, a.y),
                    Vec2::new(b.x, b.y),
                    Vec2::new(c.x, c.y),
                    Vec2::new((a.x + b.x + c.x) / 3.0, (a.y + b.y + c.y) / 3.0),
                ];
                for p in pts {
                    max_nearest_sq = max_nearest_sq.max(Anchor::nearest_sq(&tree, p, f64::INFINITY));
                }
            }
            let span = 2.0 * sqrt(max_nearest_sq.max(0.0));
            if !(0.0..=9e9).contains(&span) {
                return Err(PrintError::Argument {
                    function: "detect_bridges_and_ceilings_faces",
                    arg: "span",
                    accepted: "a bridge span within 0..=9e9 m",
                });
            }
            if span > max_bridge_span_m {
                max_bridge_span_m = span;
            }
            span > material.max_bridge_span.as_m()
        } else {
            unsupported_ceilings += 1;
            unsupported_ceiling_area += patch_area;
            true
        };
        if !material.self_supporting_powder && unsupported {
            for &ti in patch.iter() {
                *unsupported_face.get_mut(idx(ti)).ok_or(INVALID_INDEX)? = true;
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
) -> Result<BridgeCeilingCheck, PrintError> {
    let (res, _) = detect_bridges_and_ceilings_faces(geom, adj, material, plate_tol_m, scratch)?;
    Ok(res)
}

/// Classify a measured wall in metres, before rounding to the Length grid.
pub(crate) fn wall_severity(measured_m: f64, required_m: f64) -> DfmSeverity {
    if measured_m < required_m * 0.99 {
        DfmSeverity::Fail
    } else if measured_m < required_m * 1.15 {
        DfmSeverity::Warn
    } else {
        DfmSeverity::Pass
    }
}

pub(crate) fn check_min_wall_mesh(
    geom: &TriGeomView<'_>,
    material: &MaterialProfile,
    most_samples: u32,
) -> Result<MinWallCheck, PrintError> {
    let tcount = len_u32(geom.len());
    let samples = tcount.min(most_samples);
    let req_m = material.min_wall.as_m();

    let mut min_wall_m = f64::INFINITY;
    let mut thin_faces = 0u32;
    let mut samples_cast = 0u32;
    let mut worst_at: Option<[Length; 3]> = None;

    // Sample the first face in each equal partition. A zero budget visits no faces.
    for i in 0..samples {
        let t = idx((u64::from(i) * u64::from(tcount) / u64::from(samples)).saturate::<u32>());
        let Some(sample) = wall_sample(geom, t)? else {
            continue;
        };
        samples_cast += 1;
        if let Some(best_hit) = sample.distance_m {
            if best_hit < min_wall_m {
                min_wall_m = best_hit;
                worst_at = Some(vec3_to_lengths(sample.origin));
            }
            if best_hit < req_m {
                thin_faces += 1;
            }
        }
    }

    // A miss contributes no thickness. Warn when no sample measured a wall.
    let severity = if min_wall_m.is_finite() {
        wall_severity(min_wall_m, req_m)
    } else {
        DfmSeverity::Warn
    };

    let min_measured_wall = if !min_wall_m.is_finite() {
        None
    } else if (0.0..=9e9).contains(&min_wall_m) {
        Some(Length::m(min_wall_m))
    } else {
        return Err(PrintError::Argument {
            function: "check_min_wall_mesh",
            arg: "wall thickness",
            accepted: "a measured thickness within 0..=9e9 m",
        });
    };
    Ok(MinWallCheck {
        severity,
        min_measured_wall,
        min_required_wall: material.min_wall,
        thin_faces,
        samples_cast,
        worst_at,
    })
}

// Preorder BVH. Halving at most 2^22 faces down to leaves of 8 takes
// at most 19 splits. A missed box skips its whole subtree.
struct TriNode {
    min: Vec3,
    max: Vec3,
    end: usize,
    faces: core::ops::Range<usize>,
}

fn build_nodes(
    corners: &impl Fn(u32) -> Result<[Vec3; 3], PrintError>,
    order: &mut [u32],
    first: usize,
    nodes: &mut Vec<TriNode, Alloc<'_>>,
) -> Result<(), PrintError> {
    let mut min = Vec3::splat(f64::INFINITY);
    let mut max = Vec3::splat(f64::NEG_INFINITY);
    for &face in order.iter() {
        let [a, b, c] = corners(face)?;
        min = min.min(a).min(b).min(c);
        max = max.max(a).max(b).max(c);
    }
    // Include the barycentric tolerance used by ray_tri_hit at shared edges.
    let extent = max - min;
    let pad = extent * 3e-7 + (-min).max(max) * 1e-14;
    let node = nodes.len();
    let leaf = order.len() <= 8;
    let faces = if leaf { first..first + order.len() } else { 0..0 };
    push(nodes, TriNode { min: min - pad, max: max + pad, end: node + 1, faces })?;
    if !leaf {
        let center = |t: u32| {
            corners(t).map(|[a, b, c]| {
                let sum = a + b + c;
                if extent.x >= extent.y && extent.x >= extent.z {
                    sum.x
                } else if extent.y >= extent.z {
                    sum.y
                } else {
                    sum.z
                }
            })
        };
        let mid = order.len() / 2;
        // The bounds pass resolved every face. Keep a total order and propagate
        // any lookup failure even though the comparator cannot return it.
        let mut failure = None;
        order.sort_unstable_by(|&i, &j| {
            match (center(i), center(j)) {
                (Ok(a), Ok(b)) => a.total_cmp(&b).then(i.cmp(&j)),
                (Err(e), Ok(_)) => { failure = Some(e); core::cmp::Ordering::Less }
                (Ok(_), Err(e)) => { failure = Some(e); core::cmp::Ordering::Greater }
                (Err(e), Err(_)) => { failure = Some(e); i.cmp(&j) }
            }
        });
        if let Some(e) = failure {
            return Err(e);
        }
        let (left, right) = order.split_at_mut(mid);
        build_nodes(corners, left, first, nodes)?;
        build_nodes(corners, right, first + mid, nodes)?;
        let end = nodes.len();
        nodes.get_mut(node).ok_or(INVALID_INDEX)?.end = end;
    }
    Ok(())
}

impl TriNode {
    fn hit(&self, origin: Vec3, dir: Vec3, mut far: f64) -> bool {
        let mut near = 0.0f64;
        for ((d, lo), hi) in dir.to_array().into_iter().zip((self.min - origin).to_array()).zip((self.max - origin).to_array()) {
            if !d.is_finite() {
                return false;
            }
            // Mesh diameter plus padding is below 1e10 m. Treat directions
            // that could overflow a slab quotient as parallel.
            if d.abs() <= 1e10 / f64::MAX {
                if lo > 0.0 || hi < 0.0 {
                    return false;
                }
            } else {
                let a = lo / d;
                let b = hi / d;
                near = near.max(a.min(b));
                far = far.min(a.max(b));
                if near > far {
                    return false;
                }
            }
        }
        true
    }
}

struct WallSample {
    origin: Vec3,
    distance_m: Option<f64>,
}

/// A degenerate face casts no ray. A miss still counts as a sample.
fn wall_sample(geom: &TriGeomView<'_>, t: usize) -> Result<Option<WallSample>, PrintError> {
    let n = *geom.normals.get(t).ok_or(INVALID_INDEX)?;
    if n.dot(n) < 0.5 {
        return Ok(None);
    }
    // The source face is excluded by ID. A fixed offset would jump over
    // micron-scale walls and bias every measured distance.
    let origin = geom.centroid(t).ok_or(INVALID_INDEX)?;
    let dir = -n;
    let mut best_hit = f64::INFINITY;
    let mut next = 0;
    while next < geom.wall_nodes.len() {
        let node = geom.wall_nodes.get(next).ok_or(INVALID_INDEX)?;
        if !node.hit(origin, dir, best_hit) {
            next = node.end;
            continue;
        }
        next += 1;
        for &face in geom.wall_order.get(node.faces.clone()).ok_or(INVALID_INDEX)? {
            let u = idx(face);
            if u != t && geom.normals.get(u).ok_or(INVALID_INDEX)?.dot(n) < WALL_OPPOSE_DOT {
                let [a, b, c] = geom.corners(u).ok_or(INVALID_INDEX)?;
                if let Some(dist) = ray_tri_hit(origin, dir, a, b, c) {
                    best_hit = best_hit.min(dist);
                }
            }
        }
    }
    Ok(Some(WallSample { origin, distance_m: best_hit.is_finite().then_some(best_hit) }))
}

pub(crate) fn measure_face_wall_m(geom: &TriGeomView<'_>, t: usize) -> Result<Option<f64>, PrintError> {
    Ok(wall_sample(geom, t)?.and_then(|sample| sample.distance_m))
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
    for triangle in geom.triangles() {
        let [a, b, c] = triangle.map(|p| p - o);
        let det = a.dot(b.cross(c));
        vol += det / 6.0;
        first = first + (a + b + c) * (det / 24.0);
    }
    if vol > 1e-15 && vol.is_finite() {
        return (vol, o + first * (1.0 / vol));
    }
    let mut weighted = Vec3::ZERO;
    for ([a, b, c], &area) in geom.triangles().zip(geom.areas) {
        let center = (a + b + c) * (1.0 / 3.0);
        weighted = weighted + center * area;
    }
    let com = if geom.total_area.is_finite() && geom.total_area >= f64::MIN_POSITIVE {
        weighted * (1.0 / geom.total_area)
    } else {
        o
    };
    (0.0, com)
}

// Signed tetrahedra on open or self-intersecting geometry can cancel to
// almost zero, moving the estimated COM far outside the Length grid.
fn validate_com(com: Vec3, geom: &TriGeomView<'_>) -> Result<(), PrintError> {
    if com.to_array().iter().all(|v| v.abs() <= 9e9)
        && (com - geom.min).length() <= 9e9 && (com - geom.max).length() <= 9e9
    {
        Ok(())
    } else {
        Err(PrintError::Argument {
            function: "check_stability",
            arg: "mesh",
            accepted: "a representable center of mass and support distances",
        })
    }
}

pub(crate) fn check_stability(
    geom: &TriGeomView<'_>,
    com: Vec3,
    opts: &DfmOpts<'_, '_>,
    plate_tol_m: f64,
    scratch: Alloc<'_>,
) -> Result<StabilityCheck, PrintError> {
    validate_com(com, geom)?;
    let plate_z = plate_tol_m;
    let mut bed_area = 0.0f64;
    let mut bed_faces = 0u32;
    let mut pts: Vec<Vec2, Alloc<'_>> = Vec::new_in(scratch);

    for (t, triangle) in geom.triangles().enumerate() {
        let lo = *geom.tri_min_z.get(t).ok_or(INVALID_INDEX)?;
        let hi = *geom.tri_max_z.get(t).ok_or(INVALID_INDEX)?;
        if lo >= -plate_z && hi <= plate_z && geom.normals.get(t).ok_or(INVALID_INDEX)?.z < BED_CONTACT_NZ {
            bed_area += *geom.areas.get(t).ok_or(INVALID_INDEX)?;
            bed_faces += 1;
            for v in triangle {
                push(&mut pts, Vec2::new(v.x, v.y))?;
            }
        }
    }

    // If no flat downward triangles touch the plate (e.g. a sphere or cone tip), collect all
    // vertices within `plate_tol_m` of the build plate so point/edge contact is still evaluated honestly.
    if pts.is_empty() {
        for triangle in geom.triangles() {
            for v in triangle {
                if v.z.abs() <= plate_z {
                    push(&mut pts, Vec2::new(v.x, v.y))?;
                }
            }
        }
    }

    let hull = convex_hull_2d(&mut pts, scratch)?;
    let com_xy = Vec2::new(com.x, com.y);
    let margin_m = signed_distance_inside_convex_hull(com_xy, &hull);
    // A hull edge can lie near a mixed corner (min.x, max.y), farther
    // from an off-mesh COM than either diagonal endpoint in validate_com.
    if !margin_m.is_finite() || margin_m.abs() > 9e9 {
        return Err(PrintError::Argument {
            function: "check_stability",
            arg: "mesh",
            accepted: "a support margin within ±9e9 m",
        });
    }
    let com_height_m = (com.z - geom.min.z).max(0.0);
    let com_inside_base = margin_m > 1e-7;
    let tip_over_ratio = if com_inside_base { com_height_m / margin_m } else { f64::MAX };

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
        support_margin: Length::m(margin_m),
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
    let most_parts = most_parts.min(PrintLimits::SHIPPED.most_parts);
    let parts = view.parts();
    let Some(first) = parts.first() else {
        return Ok(empty_clearance(0, req));
    };
    if most_parts > 0 && parts.iter().all(|p| p.0 == first.0) {
        return Ok(empty_clearance(1, req));
    }
    let mut order = Vec::new_in(scratch);
    order.try_reserve_exact(parts.len())?;
    for t in 0..view.triangle_count() {
        push(&mut order, t)?;
    }
    let part_id = |t: u32| parts.get(idx(t)).map(|p| p.0);
    order.sort_unstable_by_key(|&t| part_id(t));
    let mut groups = Vec::new_in(scratch);
    let mut start = 0;
    while start < order.len() {
        if groups.len() >= idx(most_parts) {
            return Err(PrintError::LimitExceeded {
                what: "parts in mesh",
                got: u64::from(most_parts) + 1,
                most: u64::from(most_parts),
            });
        }
        let id = part_id(*order.get(start).ok_or(INVALID_INDEX)?).ok_or(INVALID_INDEX)?;
        let mut end = start + 1;
        while let Some(&next) = order.get(end) {
            if part_id(next).ok_or(INVALID_INDEX)? != id {
                break;
            }
            end += 1;
        }
        push(&mut groups, (id, start..end))?;
        start = end;
    }
    pair_clearance(req, &groups, &mut order, |_, t| {
        geom.corners(idx(t)).ok_or(INVALID_INDEX)
    }, scratch)
}

pub(crate) fn check_ams_estimate(
    view: &MeshView<'_>,
    geom: &TriGeomView<'_>,
    solid_vol_m3: f64,
    opts: &DfmOpts<'_, '_>,
    layer_h_m: f64,
    scratch: Alloc<'_>,
) -> Result<AmsEstimateCheck, PrintError> {
    let roles = view.roles();
    let mut unique_roles: Vec<u32, Alloc<'_>> = Vec::new_in(scratch);
    for &r in roles {
        if !unique_roles.contains(&r.0) {
            if unique_roles.len() == 64 {
                return Err(PrintError::LimitExceeded { what: "AMS roles", got: 65, most: 64 });
            }
            push(&mut unique_roles, r.0)?;
        }
    }
    unique_roles.sort_unstable();
    let color_count = len_u32(unique_roles.len()).max(1);

    let layer_count = layer_count_for(geom, layer_h_m, opts.limits.most_layers)?;
    if layer_count > u32::MAX / color_count {
        return Err(PrintError::LimitExceeded {
            what: "AMS layer roles", got: u64::from(layer_count) * u64::from(color_count), most: u64::from(u32::MAX),
        });
    }
    let dz = layer_h_m;

    // Track up to 64 distinct material roles per layer via bitmask (covers all real AMS/toolchanger counts).
    let mut layer_masks: Vec<u64, Alloc<'_>> = filled(idx(layer_count), 0u64, scratch)?;
    let last_layer = layer_count - 1;
    // Merge overlapping spans. Each layer is written at most once per role,
    // even when every triangle spans the entire build height.
    let mut spans = Vec::new_in(scratch);
    spans.try_reserve_exact(geom.len())?;
    for (t, (&min_z, &max_z)) in geom.tri_min_z.iter().zip(geom.tri_max_z).enumerate() {
        let role = roles.get(t).ok_or(INVALID_INDEX)?;
        let r_idx = unique_roles.binary_search(&role.0).map_err(|_| PrintError::Argument {
            function: "check_ams_estimate", arg: "roles", accepted: "a known material role",
        })?;
        let lo = f64_floor_to_u32((min_z - geom.min.z) / dz, last_layer);
        let hi = f64_floor_to_u32((max_z - geom.min.z) / dz, last_layer).max(lo);
        push(&mut spans, (len_u32(r_idx), lo, hi))?;
    }
    spans.sort_unstable();
    let mut covered = [0u32; 64];
    for &(role, lo, hi) in spans.iter() {
        let next = covered.get_mut(idx(role)).ok_or(INVALID_INDEX)?;
        let start = lo.max(*next);
        if start <= hi {
            for mask in layer_masks.get_mut(idx(start)..=idx(hi)).ok_or(INVALID_INDEX)? {
                *mask |= 1u64 << role;
            }
            // hi <= last_layer = layer_count - 1
            *next = hi + 1;
        }
    }

    // Keep every possible final role of a minimum-swap schedule. Picking just
    // one can overcount, e.g. layers AB, AB, A need only two swaps (AB, BA, A).
    let mut swaps = 0u32;
    let mut endings = 0u64;
    for &mask in layer_masks.iter() {
        if mask == 0 {
            continue;
        }
        let m = mask.count_ones();
        let shared = endings & mask;
        swaps += m - 1;
        if endings != 0 && shared == 0 {
            swaps += 1;
        }
        // A forced first role cannot also finish a multicolor layer without
        // an extra swap. With two or more starts any final role is possible.
        endings = if m > 1 && shared.is_power_of_two() {
            mask & !shared
        } else {
            mask
        };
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

    if !total_g.is_finite() || !estimated_print_time_s.is_finite() {
        return Err(PrintError::Argument {
            function: "check_ams_estimate",
            arg: "mass or time",
            accepted: "finite mass and time estimates",
        });
    }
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
pub(crate) fn vec3_to_lengths(v: Vec3) -> [Length; 3] {
    [Length::m(v.x), Length::m(v.y), Length::m(v.z)]
}

#[inline]
pub(crate) fn boxes_overlap(amin: Vec3, amax: Vec3, bmin: Vec3, bmax: Vec3) -> bool {
    amin.x < bmax.x && amax.x > bmin.x && amin.y < bmax.y && amax.y > bmin.y && amin.z < bmax.z && amax.z > bmin.z
}

#[inline]
fn aabb_gap(amin: Vec3, amax: Vec3, bmin: Vec3, bmax: Vec3) -> f64 {
    let dx = (bmin.x - amax.x).max(amin.x - bmax.x).max(0.0);
    let dy = (bmin.y - amax.y).max(amin.y - bmax.y).max(0.0);
    let dz = (bmin.z - amax.z).max(amin.z - bmax.z).max(0.0);
    sqrt((dx * dx + dy * dy + dz * dz).max(0.0))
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
    if !det.is_finite() || det.abs() <= (1e-14 * e1.length() * e2.length()).max(f64::MIN_POSITIVE) {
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
    if !v.is_finite() || v < -1e-7 || u + v > 1.0 + 1e-7 {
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
        return Ok(unique);
    }

    // Append both monotone chains, omitting each chain's final (shared) endpoint.
    fn append_chain(
        out: &mut Vec<Vec2, Alloc<'_>>,
        points: impl Iterator<Item = Vec2>,
    ) -> Result<(), AllocFailure> {
        let start = out.len();
        for p in points {
            while out.len() >= start + 2 {
                let Some(&[.., a, b]) = out.get(start..) else { break };
                if (b - a).cross(p - a) <= 0.0 {
                    let _ = out.pop();
                } else {
                    break;
                }
            }
            push(out, p)?;
        }
        let _ = out.pop();
        Ok(())
    }
    append_chain(&mut out, unique.iter().copied())?;
    append_chain(&mut out, unique.iter().rev().copied())?;
    Ok(out)
}

/// Signed distance from `p` to the boundary of a CCW 2D convex hull (`> 0` strictly inside).
fn signed_distance_inside_convex_hull(p: Vec2, hull: &[Vec2]) -> f64 {
    if hull.len() < 3 {
        return -1.0;
    }
    let mut min_signed = f64::INFINITY;
    for (&a, &b) in hull.iter().zip(hull.iter().cycle().skip(1)) {
        let e = b - a;
        let elen = e.length();
        if !elen.is_finite() || elen <= 1e-12 {
            continue;
        }
        let d = e.cross(p - a) / elen;
        if d < min_signed {
            min_signed = d;
        }
    }
    if min_signed.is_finite() { min_signed } else { -1.0 }
}

/// Minimum distance between two 3D triangle surfaces.
fn tri_tri_distance(a: [Vec3; 3], b: [Vec3; 3]) -> f64 {
    let edges = |[x, y, z]: [Vec3; 3]| [(x, y), (y, z), (z, x)];
    let a_edges = edges(a);
    let b_edges = edges(b);
    for (edges, [v0, v1, v2]) in [(&a_edges, b), (&b_edges, a)] {
        for &(p0, p1) in edges {
            let d = p1 - p0;
            let len = d.length();
            if len.is_finite() && len >= f64::MIN_POSITIVE {
                let dir = d * (1.0 / len);
                if ray_tri_hit(p0, dir, v0, v1, v2).is_some_and(|t| t <= len) {
                    return 0.0;
                }
            }
        }
    }

    let mut best = f64::INFINITY;
    for (points, [v0, v1, v2]) in [(a, b), (b, a)] {
        for p in points {
            let cp = closest_point_on_triangle(p, v0, v1, v2);
            best = best.min((p - cp.point).length());
        }
    }

    // Endpoints (including parallel and zero-length edges) were covered by the
    // vertex-face projections. Only a closest pair interior to both edges can
    // improve them. Compare unnormalised parameters before dividing: a fixed
    // epsilon on |u × v|² discards even perpendicular sub-millimetre edges.
    for &(p0, p1) in &a_edges {
        for &(q0, q1) in &b_edges {
            let u = p1 - p0;
            let v = q1 - q0;
            let n = u.cross(v);
            let denom = n.dot(n);
            let w = q0 - p0;
            let s = w.cross(v).dot(n);
            let t = w.cross(u).dot(n);
            if s > 0.0 && s < denom && t > 0.0 && t < denom {
                best = best.min((u * (s / denom) - v * (t / denom) - w).length());
            }
        }
    }
    best
}
