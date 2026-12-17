//! The library's promises, each an oracle over drawn models with the planted bug its control
//! must catch:
//!
//! - PLACEMENT IS NOT GEOMETRY: two parts made from one solid placed two ways have equal tape
//!   digests, and the assembly is, point for point, the placed solid. Planted `PlacementKept`
//!   (the placement left in the solid), caught as `KeyMoved`.
//! - ROUNDED EDGES ARE WHERE THEY SHOULD BE: a cube rounded by `r` has its face where the cube's
//!   was and its corner `r` from the eroded cube's corner, within two grid steps. Planted
//!   `GrowShort`, caught as `RoundWrong`.
//! - MASS: a meshed sphere's volume within its stated bound of `4/3 pi R^3`, its mass the density
//!   times it, its centre at the origin, its inertia `2/5 m R^2` on the diagonal. Planted
//!   `InertiaUnscaled`, caught as `MassWrong`.
//! - MIN WALL: a plate thinner than the wall (0.4 to 0.8 of it) is found, with a thickness within
//!   a tolerance of the plate's; one thicker (1.2 to 2 times) passes, with or without a hole
//!   through it; a solid cube passes at any wall a millimetre or more under its side (its 90-degree
//!   edges and corners are not thin). Planted `TangentBall` (thin where a ball of the wall's
//!   diameter does not fit, which flags every convex edge), caught as `WallWrong { thin: false }`.
//!   And in every case a ring frame (a thick annulus of thickness `T` cut by a taller cylinder),
//!   alone or repeated along its axis: found at a wall over `T`, a pass under it, never
//!   unsettled, and at most `POINTS_PER_SAMPLE` field evaluations a sample on any part. Planted
//!   `NoBracket` (Newton's steps alone, the bracketing removed), caught as `WallOpen`.
//! - NO INTERFERENCE: two spheres of known gap: a pass only when the gap is at least the clearance,
//!   a finding only when it is under it, unknown only on a starved budget or a gap at the
//!   clearance. Planted `UnknownPasses`, caught as `InterferenceWrong`.
//! - FITS WITHIN: a box in a box: a pass only when it is inside with room, a finding only when it
//!   sticks out. Planted `Reversed`, caught as `FitWrong { inside: true }`.

use core::f64::consts::PI;
use core::fmt;

use blaze_cad_field::{
    Axis, Bound, BoxOpts, CompileOpts, ConeOpts, CylinderOpts, Detail, Graph, GraphOpts, GyroidOpts, Inside, Name, Placement, RepeatOpts,
    Scratch, Solid, SphereOpts, compile, eval_point,
};
use blaze_cad_picture::{PictureOpts, Projection, View};
use blaze_math::Vec3;
use blaze_own::{Alloc, DropWith, FixedString, LinearGuard, cap::Vec};
use blaze_sim::{Broken, Config, NoPlant, Planted, Tape, check, controls};
use blaze_units::{Angle, Density, Length};

use crate::{
    AlignAnchor, AlignAxis, AssetBakeOpts, AssetPreset, AttachmentFrame, BakeOpts, BudgetInput, CameraFidelityOpts,
    CameraFidelityPlant, ColliderMode, ContactKind, ContactOpts, Curve2dPoint, Decal, DecalMaterial, DecalOpts,
    DecalProjection, DecalShape, DecalSpec, DecimatePartOpts, DraftFace, DraftOpts, DraftPlant, EdgeWearMask, ExportLodOpts,
    ExportOpts, ExportStlOpts, FeatureKind, FeatureProtect, FeatureRegion, FeatureSpec, FeatureTarget, FeatureTargetOpts,
    FidelityFinding, FidelityOpts, FidelityPlant, FinishAssignment, FitOpts, FitPlant, GameAssetOpts, GameCameraRig,
    GlbPreviewOpts, Interference, InterferenceOpts, InterferencePlant, LintKind, LintOpts, LintPlant, MassPlant, Material,
    MaterialRegion, MaterialRole, MaterialRule, MeshPartOpts, MeshPictureOpts, MinWallOpts, Model, ModelError, ModelOpts,
    ModelTx, NamedCamera, Overhang, OverhangFace, OverhangOpts, OverhangPlant, PanelOpts, Part, PartBudget, PartDecal,
    PartFeature, PartMaterialRegion, PartOpts, PartPlant, PartSocket, PatternOpts, PbrMeshOpts, ProjectCurveOpts,
    PublishCheckOpts, PublishFailure, PublishPlant, PublishProof, QuadOpts, RegionSelector, RoundEdgesOpts, RoundPlant,
    STEEL, STEEL_ONLY, SeamSpec, SectionMetricsOpts, SectionSvgOpts, SelectedRoundOpts, Shown, StlUnit, SurfaceFinish,
    SurfacePattern, SurfaceRegion, SurfaceRegionOpts, SurfaceSweepOpts, Target, ThinWall, TriangleBudget, TrimMode, Verdict,
    WallPlant, Wireframe, align_part, allocate_budgets, assemble, bake_surface_maps, build_game_asset,
    build_game_asset_planted, check_camera_fidelity, check_camera_fidelity_planted, check_mesh_fidelity_planted,
    compare_glb_revisions, contact_graph, decimate_mesh, derive_panel, draft_angle_check, draft_angle_check_planted,
    exact_bounds, export_glb, export_section_svg, export_stl, fill_region_pattern, fits_within_planted, gyroid, i64_f64,
    intersect_all, lint_model, lint_model_planted, mass_properties_planted, mesh_part, min_wall, min_wall_planted, mm3,
    no_interference, no_interference_planted, overhang_check, overhang_check_planted, part_tape, picture, picture_mesh,
    picture_studio, place_on, placed_tape, project_curve_to_surface, publish_game_asset, quad_preview_png, resolve_region,
    round_edges_planted, round_selected_edges, section_metrics, sweep_on_surface, union_all,
};

#[track_caller]
fn ok<T, E: fmt::Debug>(context: &str, result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{context}: {error:?}"),
    }
}

#[track_caller]
fn some<T>(context: &str, value: Option<T>) -> T {
    match value {
        Some(value) => value,
        None => panic!("missing {context}"),
    }
}

#[track_caller]
fn failure<T, E>(context: &str, result: Result<T, E>) -> E {
    match result {
        Err(error) => error,
        Ok(_) => panic!("{context}"),
    }
}

/// The test's allocator (D102): the process heap's handle, never `Global`.
fn heap() -> Alloc<'static> {
    blaze_own::testing::heap().alloc()
}

// The simulator chooses the harness message type. Local diagnostics use fixed buffers.
pub(super) fn test_text<T: Default + fmt::Write>(args: fmt::Arguments<'_>) -> T {
    let mut text = T::default();
    ok("test diagnostic must fit", fmt::write(&mut text, args));
    text
}

fn harness(e: impl fmt::Debug) -> Broken<CadBroken> {
    Broken::Harness(test_text(format_args!("{e:?}")))
}

#[derive(Clone, PartialEq, Debug)]
enum CadBroken {
    /// Two placements of one solid gave parts of different digests.
    KeyMoved { a: [u8; 32], b: [u8; 32] },
    /// The assembly differs from the placed solid at a point.
    PlacedWrong { at: [f64; 3], got: f64, want: f64 },
    /// A rounded cube's field is off at a probe.
    RoundWrong { probe: &'static str, got: f64, want: f64, bound: f64 },
    /// A mass property is off.
    MassWrong { what: &'static str, got: f64, want: f64, bound: f64 },
    /// A wall check's verdict disagrees with the plate's thickness.
    WallWrong { thin: bool, verdict: Verdict<ThinWall> },
    /// A wall check left places unsettled on a part where every place settles.
    WallOpen { verdict: Verdict<ThinWall> },
    /// A wall check made more field evaluations than its bound for its samples.
    WallCost { points: u64, samples: u64, bound: u64 },
    /// An interference verdict disagrees with the true gap.
    InterferenceWrong { gap: f64, clearance: f64, verdict: Verdict<Interference> },
    /// A fit verdict disagrees with the boxes.
    FitWrong { inside: bool, verdict: Verdict<Overhang> },
    /// An overhang DFM verdict disagrees with the geometry.
    OverhangWrong { should_fail: bool, verdict: Verdict<OverhangFace> },
    /// A draft-angle DFM verdict disagrees with the geometry.
    DraftWrong { should_fail: bool, verdict: Verdict<DraftFace> },
    /// A mesh fidelity check missed a lost hole or lost bevel (or falsely rejected a good mesh).
    FidelityWrong { what: &'static str, verdict: Verdict<FidelityFinding> },
    /// Strict export validation or the publish gate silently accepted an invalid/failing export.
    UnknownPartResult { got: Result<u32, ModelError> },
    PublishWrong { what: &'static str, got: Result<PublishProof, PublishFailure> },
}

impl fmt::Display for CadBroken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl blaze_sim::Plant<CadBroken> for FidelityPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[
        Self::SkipVoidSubdivision,
        Self::IgnoreNormalDeviation,
        Self::IgnoreFeatureTargets,
    ];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::SkipVoidSubdivision => "SkipVoidSubdivision",
            Self::IgnoreNormalDeviation => "IgnoreNormalDeviation",
            Self::IgnoreFeatureTargets => "IgnoreFeatureTargets",
        }
    }

    fn breaks(self) -> blaze_sim::Expect<CadBroken> {
        match self {
            Self::None => blaze_sim::Expect::new("no invariant", |_| false),
            Self::SkipVoidSubdivision => blaze_sim::Expect::new(
                stringify!(CadBroken::FidelityWrong { what: "off-center lost hole", .. }),
                |broken| matches!(broken, CadBroken::FidelityWrong { what: "off-center lost hole", .. }),
            ),
            Self::IgnoreNormalDeviation => blaze_sim::Expect::new(
                stringify!(CadBroken::FidelityWrong { what: "lost bevel", .. }),
                |broken| matches!(broken, CadBroken::FidelityWrong { what: "lost bevel", .. }),
            ),
            Self::IgnoreFeatureTargets => blaze_sim::Expect::new(
                stringify!(CadBroken::FidelityWrong { what: "critical feature target", .. }),
                |broken| matches!(broken, CadBroken::FidelityWrong { what: "critical feature target", .. }),
            ),
        }
    }
}

impl blaze_sim::Plant<CadBroken> for PublishPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[
        Self::IgnoreUnknownFeaturePart,
        Self::AllowPartialFeatures,
        Self::AllowFailedFeature,
        Self::AllowOverBudget,
    ];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::IgnoreUnknownFeaturePart => "IgnoreUnknownFeaturePart",
            Self::AllowPartialFeatures => "AllowPartialFeatures",
            Self::AllowFailedFeature => "AllowFailedFeature",
            Self::AllowOverBudget => "AllowOverBudget",
        }
    }

    fn breaks(self) -> blaze_sim::Expect<CadBroken> {
        match self {
            Self::None => blaze_sim::Expect::new("no invariant", |_| false),
            Self::IgnoreUnknownFeaturePart => blaze_sim::Expect::new(
                stringify!(CadBroken::UnknownPartResult { .. }),
                |broken| matches!(broken, CadBroken::UnknownPartResult { .. }),
            ),
            Self::AllowPartialFeatures => blaze_sim::Expect::new(
                stringify!(CadBroken::PublishWrong { what: "partial features", .. }),
                |broken| matches!(broken, CadBroken::PublishWrong { what: "partial features", .. }),
            ),
            Self::AllowFailedFeature => blaze_sim::Expect::new(
                stringify!(CadBroken::PublishWrong { what: "failed feature", .. }),
                |broken| matches!(broken, CadBroken::PublishWrong { what: "failed feature", .. }),
            ),
            Self::AllowOverBudget => blaze_sim::Expect::new(
                stringify!(CadBroken::PublishWrong { what: "over budget", .. }),
                |broken| matches!(broken, CadBroken::PublishWrong { what: "over budget", .. }),
            ),
        }
    }
}

fn mm(x: i64) -> Length {
    Length::mm(i64_f64(x))
}

/// A shift of whole millimetres after a quarter turn about `z`.
fn placement(tape: &Tape) -> Placement {
    let turns = i64_f64(tape.int_in(0..=3i64, "quarter turns"));
    let mut at = [0i64; 3];
    for c in &mut at {
        *c = tape.int_in(-100..=100i64, "shift mm");
    }
    Placement::shift(mm(at[0]), mm(at[1]), mm(at[2])).then_after(&Placement::rotation(Axis::Z, Angle::degrees(90.0 * turns)))
}

fn part_case(tape: &Tape, plant: impl Planted<PartPlant> + Copy) -> Result<(), Broken<CadBroken>> {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let size = tape.int_in(5..=40i64, "size mm");
    let blob = if tape.coin("sphere") {
        g.sphere(SphereOpts { radius: mm(size), .. })
    } else {
        g.cuboid(BoxOpts { size: [mm(size), mm(size + 3), mm(size + 7)], .. })
    }
    .map_err(harness)?;
    let p1 = placement(tape);
    // A second placement that differs from the first by at least a millimetre.
    let p2 = Placement::shift(mm(tape.int_in(1..=50i64, "moved mm")), Length::ZERO, Length::ZERO).then_after(&p1);
    let s1 = g.place(blob, p1).map_err(harness)?;
    let s2 = g.place(blob, p2).map_err(harness)?;
    let a = Part::new_planted(&mut g, PartOpts { solid: s1, name: "a" }, plant).map_err(harness)?;
    let b = Part::new_planted(&mut g, PartOpts { solid: s2, name: "b" }, plant).map_err(harness)?;
    let da = part_tape(&g, &a, Detail::Full, heap()).map_err(harness)?.digest();
    let db = part_tape(&g, &b, Detail::Full, heap()).map_err(harness)?.digest();
    if da != db {
        return Err(Broken::Oracle(CadBroken::KeyMoved { a: da, b: db }));
    }
    let whole = assemble(&mut g, &[a.weaken()]).map_err(harness)?;
    let tw = compile(&g, whole.id(), CompileOpts { alloc: heap(), .. }).map_err(harness)?;
    let ts = compile(&g, s1.id(), CompileOpts { alloc: heap(), .. }).map_err(harness)?;
    let mut sc = Scratch::new(heap());
    for _ in 0..16 {
        let mut at = [0.0f64; 3];
        for c in &mut at {
            *c = i64_f64(tape.int_in(-200..=200i64, "probe mm")) / 1000.0;
        }
        let p = Vec3::new(at[0], at[1], at[2]);
        let (got, want) = (eval_point(&tw, p, &mut sc).map_err(harness)?, eval_point(&ts, p, &mut sc).map_err(harness)?);
        if !((got - want).abs() <= 1e-9) {
            return Err(Broken::Oracle(CadBroken::PlacedWrong { at, got, want }));
        }
    }
    Ok(())
}

impl blaze_sim::Plant<CadBroken> for PartPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::PlacementKept];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::PlacementKept => "PlacementKept",
        }
    }

    fn breaks(self) -> blaze_sim::Expect<CadBroken> {
        match self {
            Self::None => blaze_sim::Expect::new("no invariant", |_| false),
            Self::PlacementKept => blaze_sim::Expect::new(
                stringify!(CadBroken::KeyMoved { .. }),
                |broken| matches!(broken, CadBroken::KeyMoved { .. }),
            ),
        }
    }
}

#[test]
fn placement_is_not_geometry() {
    check(Config::cases(80), |tape| part_case(tape, NoPlant));
}

#[test]
fn part_plants_are_caught() {
    controls(Config::cases(40), |tape, plant: PartPlant| part_case(tape, plant));
}

fn round_case(tape: &Tape, plant: impl Planted<RoundPlant> + Copy) -> Result<(), Broken<CadBroken>> {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    // Small enough for a debug run in a second a case. The bound is two grid steps: a face's
    // distance is exact at the grid (its foot is a crossing) and a corner's is off by under a
    // step (the nearest crossing is within a step of the corner); the plant moves both by
    // `r / 2`, at least two and a half steps.
    let side = i64_f64(tape.int_in(20..=26i64, "side mm"));
    let r = i64_f64(tape.int_in(5..=7i64, "radius mm"));
    let step = 1.0;
    let cube = g.cuboid(BoxOpts { size: [Length::mm(side); 3], .. }).map_err(harness)?;
    let o = RoundEdgesOpts { radius: Length::mm(r), step: Length::mm(step), scratch: heap(), .. };
    let rounded = round_edges_planted(&mut g, cube, o, plant).map_err(harness)?;
    let t = compile(&g, rounded.id(), CompileOpts { alloc: heap(), .. }).map_err(harness)?;
    let mut sc = Scratch::new(heap());
    let bound = 2.0 * step / 1000.0;
    let h = side / 2.0;
    let sign = |tape: &Tape, label| if tape.coin(label) { 1.0 } else { -1.0 };

    // A face centre: on the surface.
    let axis = tape.index(3, "face axis");
    let mut f = [0.0f64; 3];
    f[axis] = sign(tape, "face side") * h / 1000.0;
    let got = eval_point(&t, Vec3::new(f[0], f[1], f[2]), &mut sc).map_err(harness)?;
    if !(got.abs() <= bound) {
        return Err(Broken::Oracle(CadBroken::RoundWrong { probe: "face centre", got, want: 0.0, bound }));
    }

    // Along a corner's diagonal, two millimetres past the rounded surface.
    let s = [sign(tape, "corner x"), sign(tape, "corner y"), sign(tape, "corner z")];
    let out = (r + 2.0) / 3.0f64.sqrt();
    let c: [f64; 3] = core::array::from_fn(|i| s[i] * (h - r + out) / 1000.0);
    let got = eval_point(&t, Vec3::new(c[0], c[1], c[2]), &mut sc).map_err(harness)?;
    let want = 0.002;
    if !((got - want).abs() <= bound) {
        return Err(Broken::Oracle(CadBroken::RoundWrong { probe: "corner diagonal", got, want, bound }));
    }
    Ok(())
}

impl blaze_sim::Plant<CadBroken> for RoundPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::GrowShort];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::GrowShort => "GrowShort",
        }
    }

    fn breaks(self) -> blaze_sim::Expect<CadBroken> {
        match self {
            Self::None => blaze_sim::Expect::new("no invariant", |_| false),
            Self::GrowShort => blaze_sim::Expect::new(
                stringify!(CadBroken::RoundWrong { .. }),
                |broken| matches!(broken, CadBroken::RoundWrong { .. }),
            ),
        }
    }
}

#[test]
fn rounded_edges_are_placed_right() {
    check(Config::cases(6), |tape| round_case(tape, NoPlant));
}

#[test]
fn round_plants_are_caught() {
    controls(Config::cases(6), |tape, plant: RoundPlant| round_case(tape, plant));
}

fn mass_case(tape: &Tape, plant: impl Planted<MassPlant> + Copy) -> Result<(), Broken<CadBroken>> {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let r_mm = i64_f64(tape.int_in(20..=40i64, "radius mm"));
    let rho = i64_f64(tape.int_in(500..=8000i64, "density kg/m3"));
    let ball = g.sphere(SphereOpts { radius: Length::mm(r_mm), .. }).map_err(harness)?;
    let part = Part::new(&mut g, PartOpts { solid: ball, name: "ball" }).map_err(harness)?;
    // A fortieth of the radius (half a millimetre to one): a debug run in a second a case; every
    // bound below is in tolerances.
    let tol = r_mm / 40.0;
    let meshed = mesh_part(&g, &part, MeshPartOpts { alloc: heap(), scratch: heap(), tolerance: Length::mm(tol), .. }, None).map_err(harness)?;
    let m = mass_properties_planted(&meshed.verified(), Density::kg_per_m3(rho), plant);

    let r = r_mm / 1000.0;
    let v_true = 4.0 / 3.0 * PI * r * r * r;
    // Every vertex within two tolerances of the sphere, so every point of the mesh within that
    // and a chord's sag (under a tolerance at these sizes) of it.
    let v_bound = 4.0 * PI * r * r * (3.0 * tol / 1000.0);
    let v = m.volume.as_m3();
    if !((v - v_true).abs() <= v_bound) {
        return Err(Broken::Oracle(CadBroken::MassWrong { what: "volume", got: v, want: v_true, bound: v_bound }));
    }
    let mass = m.mass.as_kg();
    if !((mass - rho * v).abs() <= 1e-9 * rho * v) {
        return Err(Broken::Oracle(CadBroken::MassWrong { what: "mass", got: mass, want: rho * v, bound: 1e-9 * rho * v }));
    }
    for (i, c) in m.centre.iter().enumerate() {
        let got = c.as_m();
        let bound = 2.0 * tol / 1000.0;
        if !(got.abs() <= bound) {
            let what = ["centre x", "centre y", "centre z"][i];
            return Err(Broken::Oracle(CadBroken::MassWrong { what, got, want: 0.0, bound }));
        }
    }
    let i_true = 0.4 * rho * v_true * r * r;
    for i in 0..3 {
        let got = m.inertia[i][i];
        if !((got - i_true).abs() <= 0.2 * i_true) {
            return Err(Broken::Oracle(CadBroken::MassWrong { what: "inertia diagonal", got, want: i_true, bound: 0.2 * i_true }));
        }
        for j in 0..3 {
            if j != i && !(m.inertia[i][j].abs() <= 0.05 * i_true) {
                let got = m.inertia[i][j];
                return Err(Broken::Oracle(CadBroken::MassWrong { what: "inertia off the diagonal", got, want: 0.0, bound: 0.05 * i_true }));
            }
        }
    }
    Ok(())
}

impl blaze_sim::Plant<CadBroken> for MassPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::InertiaUnscaled];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::InertiaUnscaled => "InertiaUnscaled",
        }
    }

    fn breaks(self) -> blaze_sim::Expect<CadBroken> {
        match self {
            Self::None => blaze_sim::Expect::new("no invariant", |_| false),
            Self::InertiaUnscaled => blaze_sim::Expect::new(
                stringify!(CadBroken::MassWrong { .. }),
                |broken| matches!(broken, CadBroken::MassWrong { .. }),
            ),
        }
    }
}

#[test]
fn mass_of_a_sphere() {
    check(Config::cases(6), |tape| mass_case(tape, NoPlant));
}

#[test]
fn mass_plants_are_caught() {
    controls(Config::cases(6), |tape, plant: MassPlant| mass_case(tape, plant));
}

/// The most field evaluations a sample may average (module documentation of `check`, COST: about
/// three on a thick face, a bracket's corners and bisection, a ray marched along an edge's face
/// now and then); the planted `NoBracket` spends the whole step budget (4096) on each place it
/// leaves open.
const POINTS_PER_SAMPLE: u64 = 64;

fn wall_case(tape: &Tape, plant: impl Planted<WallPlant> + Copy) -> Result<(), Broken<CadBroken>> {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    // Sizes keep a debug run to about a second a case: the surface is sampled every half wall.
    let first: (Solid<Inside>, f64, bool, f64) = if tape.coin("cube") {
        // A solid cube: no wall under its side, edges and corners included.
        let side_mm = tape.int_in(10..=30i64, "cube side mm");
        let side = i64_f64(side_mm);
        let w = i64_f64(tape.int_in(3..=(side_mm - 1), "wall mm"));
        let cube = g.cuboid(BoxOpts { size: [Length::mm(side); 3], .. }).map_err(harness)?;
        (cube.weaken::<Inside>(), w, false, side)
    } else {
        let w = i64_f64(tape.int_in(2..=6i64, "wall mm"));
        let thin = tape.coin("thin");
        let tenths = if thin { tape.int_in(4..=8i64, "thickness / wall, tenths") } else { tape.int_in(12..=20i64, "thickness / wall, tenths") };
        let t = w * i64_f64(tenths) / 10.0;
        let plate = g.cuboid(BoxOpts { size: [Length::mm(30.0), Length::mm(30.0), Length::mm(t)], .. }).map_err(harness)?;
        let solid: Solid<Inside> = if tape.coin("hole") {
            let hole = g.cylinder(CylinderOpts { radius: Length::mm(6.0), height: Length::mm(t + 10.0), .. }).map_err(harness)?;
            g.difference(plate, hole).map_err(harness)?
        } else {
            plate.weaken::<Inside>()
        };
        (solid, w, thin, t)
    };
    // A ring frame (a thick annulus of radial thickness `t`, axial `2t`), cut as the hull's
    // frames are: by an inner cylinder taller than the ring by a margin under a sampling cell,
    // so a sampling cell in the hole can straddle both caps' planes, where Newton's steps on the
    // difference's bound go back and forth (the frames' unsettled places); one copy, or two
    // along its axis (the repeat's cells across the plane between them are loose).
    let w = i64_f64(tape.int_in(2..=4i64, "ring wall mm"));
    let thin = tape.coin("ring thin");
    let tenths = if thin { tape.int_in(4..=8i64, "ring thickness / wall, tenths") } else { tape.int_in(12..=20i64, "ring thickness / wall, tenths") };
    let t = w * i64_f64(tenths) / 10.0;
    let r = i64_f64(tape.int_in(4..=8i64, "ring inner radius mm"));
    let margin = w / 2.0 * i64_f64(tape.int_in(1..=4i64, "cutter margin / sampling cell, tenths")) / 10.0;
    let outer = g.cylinder(CylinderOpts { radius: Length::mm(r + t), height: Length::mm(2.0 * t), .. }).map_err(harness)?;
    let inner = g.cylinder(CylinderOpts { radius: Length::mm(r), height: Length::mm(2.0 * t + 2.0 * margin), .. }).map_err(harness)?;
    let ring = g.difference(outer, inner).map_err(harness)?;
    let copies = tape.int_in(1..=2u32, "ring copies");
    let gap = w * i64_f64(tape.int_in(1..=3i64, "ring gap / wall"));
    let step = Length::mm(2.0 * t + gap);
    let rings: Solid<Inside> = g.linear_repeat(ring, RepeatOpts { axis: Axis::Z, step, count: copies, .. }).map_err(harness)?;

    for (solid, w, thin, least) in [first, (rings, w, thin, t)] {
        let placed = g.place(solid, placement(tape)).map_err(harness)?;
        let part = Part::new(&mut g, PartOpts { solid: placed, name: "wall" }).map_err(harness)?;
        let got = min_wall_planted(&g, &part, MinWallOpts { wall: Length::mm(w), scratch: heap(), .. }, plant).map_err(harness)?;
        match (thin, &got.verdict) {
            // A found wall is at least the thinnest the part has, and under the wall.
            (true, Verdict::Found(f)) if f.thickness.as_m() * 1000.0 >= least - 0.01 && f.thickness.as_m() * 1000.0 < w => {}
            (false, Verdict::Pass) => {}
            (_, v @ Verdict::Unknown(_)) => return Err(Broken::Oracle(CadBroken::WallOpen { verdict: *v })),
            (_, v) => return Err(Broken::Oracle(CadBroken::WallWrong { thin, verdict: *v })),
        }
        let bound = POINTS_PER_SAMPLE * got.samples.max(1);
        if got.points > bound {
            return Err(Broken::Oracle(CadBroken::WallCost { points: got.points, samples: got.samples, bound }));
        }
    }
    Ok(())
}

impl blaze_sim::Plant<CadBroken> for WallPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::TangentBall, Self::NoBracket];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::TangentBall => "TangentBall",
            Self::NoBracket => "NoBracket",
        }
    }

    fn breaks(self) -> blaze_sim::Expect<CadBroken> {
        match self {
            Self::None => blaze_sim::Expect::new("no invariant", |_| false),
            Self::TangentBall => blaze_sim::Expect::new(
                stringify!(CadBroken::WallWrong { thin: false, .. }),
                |broken| matches!(broken, CadBroken::WallWrong { thin: false, .. }),
            ),
            Self::NoBracket => blaze_sim::Expect::new(
                stringify!(CadBroken::WallOpen { .. }),
                |broken| matches!(broken, CadBroken::WallOpen { .. }),
            ),
        }
    }
}

#[test]
fn thin_walls_are_found_and_thick_ones_pass() {
    check(Config::cases(16), |tape| wall_case(tape, NoPlant));
}

#[test]
fn wall_plants_are_caught() {
    controls(Config::cases(16), |tape, plant: WallPlant| wall_case(tape, plant));
}

fn interference_case(tape: &Tape, plant: impl Planted<InterferencePlant> + Copy) -> Result<(), Broken<CadBroken>> {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let r1 = tape.int_in(5..=30i64, "radius a mm");
    let r2 = tape.int_in(5..=30i64, "radius b mm");
    let d = tape.int_in(0..=100i64, "centres apart mm");
    let c = i64_f64(tape.int_in(1..=20i64, "clearance mm"));
    let axis = tape.index(3, "axis");
    let starved = tape.coin("starved budget");
    // Starved: a handful of boxes, so the gap is often still open (`Unknown`) with the parts
    // nearer than the clearance, the case the planted `UnknownPasses` turns into a false pass
    // (from 8 boxes up two spheres' gap settled in every one of 120 cases: the control missed).
    let most_boxes = if starved { tape.int_in(1..=12u32, "boxes") } else { 1 << 20 };
    let a = g.sphere(SphereOpts { radius: mm(r1), .. }).map_err(harness)?;
    let b = g.sphere(SphereOpts { radius: mm(r2), .. }).map_err(harness)?;
    let mut at = [Length::ZERO; 3];
    at[axis] = mm(d);
    let b = g.place(b, Placement::shift(at[0], at[1], at[2])).map_err(harness)?;
    let shape = CompileOpts { alloc: heap(), detail: Detail::Shape, .. };
    let ta = compile(&g, a.id(), shape).map_err(harness)?;
    let tb = compile(&g, b.id(), shape).map_err(harness)?;
    let o = InterferenceOpts { clearance: Length::mm(c), scratch: heap(), most_boxes, .. };
    let got = no_interference_planted(&ta, &tb, o, plant).map_err(harness)?;
    let gap = i64_f64(d - r1 - r2).max(0.0);
    let margin = 0.05;
    let right = match got.verdict {
        Verdict::Pass => gap >= c - margin,
        Verdict::Found(_) => gap <= c + margin,
        Verdict::Unknown(_) => starved || (gap - c).abs() <= margin,
    };
    if right {
        Ok(())
    } else {
        Err(Broken::Oracle(CadBroken::InterferenceWrong { gap, clearance: c, verdict: got.verdict }))
    }
}

impl blaze_sim::Plant<CadBroken> for InterferencePlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::UnknownPasses];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::UnknownPasses => "UnknownPasses",
        }
    }

    fn breaks(self) -> blaze_sim::Expect<CadBroken> {
        match self {
            Self::None => blaze_sim::Expect::new("no invariant", |_| false),
            Self::UnknownPasses => blaze_sim::Expect::new(
                stringify!(CadBroken::InterferenceWrong { .. }),
                |broken| matches!(broken, CadBroken::InterferenceWrong { .. }),
            ),
        }
    }
}

#[test]
fn interference_is_never_a_false_pass() {
    check(Config::cases(80), |tape| interference_case(tape, NoPlant));
}

#[test]
fn interference_plants_are_caught() {
    controls(Config::cases(120), |tape, plant: InterferencePlant| interference_case(tape, plant));
}

fn fit_case(tape: &Tape, plant: impl Planted<FitPlant> + Copy) -> Result<(), Broken<CadBroken>> {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let mut size = [0i64; 3];
    let mut at = [0i64; 3];
    for i in 0..3 {
        size[i] = tape.int_in(10..=40i64, "size mm");
        at[i] = tape.int_in(-60..=60i64, "shift mm");
    }
    // Room on the tightest side: the envelope is a 100 mm cube about the origin.
    let room = (0..3).map(|i| 50.0 - (i64_f64(at[i].abs()) + i64_f64(size[i]) / 2.0)).fold(f64::INFINITY, f64::min);
    let (inside, outside) = (room >= 2.0, room <= -2.0);
    let part = g.cuboid(BoxOpts { size: [mm(size[0]), mm(size[1]), mm(size[2])], .. }).map_err(harness)?;
    let part = g.place(part, Placement::shift(mm(at[0]), mm(at[1]), mm(at[2]))).map_err(harness)?;
    let envelope = g.cuboid(BoxOpts { size: [Length::mm(100.0); 3], .. }).map_err(harness)?;
    let got = fits_within_planted(&mut g, part.weaken(), envelope.weaken(), FitOpts { scratch: heap(), .. }, plant).map_err(harness)?;
    let right = match got.verdict {
        Verdict::Pass => !outside,
        Verdict::Found(_) => !inside,
        Verdict::Unknown(_) => !inside && !outside,
    };
    if right { Ok(()) } else { Err(Broken::Oracle(CadBroken::FitWrong { inside, verdict: got.verdict })) }
}

impl blaze_sim::Plant<CadBroken> for FitPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::Reversed];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::Reversed => "Reversed",
        }
    }

    fn breaks(self) -> blaze_sim::Expect<CadBroken> {
        match self {
            Self::None => blaze_sim::Expect::new("no invariant", |_| false),
            Self::Reversed => blaze_sim::Expect::new(
                stringify!(CadBroken::FitWrong { inside: true, .. }),
                |broken| matches!(broken, CadBroken::FitWrong { inside: true, .. }),
            ),
        }
    }
}

#[test]
fn fits_within_agrees_with_the_boxes() {
    check(Config::cases(60), |tape| fit_case(tape, NoPlant));
}

#[test]
fn fit_plants_are_caught() {
    controls(Config::cases(60), |tape, plant: FitPlant| fit_case(tape, plant));
}

/// The model builder refuses a second part of one name, and a moved part keeps its tape.
#[test]
fn model_names_are_unique_and_moves_keep_keys() {
    let mut model = Model::new(ModelOpts { alloc: heap(), .. });
    let ball = ok("a sphere", model.graph().sphere(SphereOpts { radius: Length::mm(10.0), .. }));
    let (id, part) = ok("a part", model.add(PartOpts { solid: ball, name: "ball" }));
    let again = model.add(PartOpts { solid: ball, name: "ball" });
    assert!(matches!(again, Err(ModelError::DuplicateName { .. })), "{again:?}");
    let before = ok("a tape", part_tape(model.graph_ref(), &part, Detail::Full, heap())).digest();
    ok("a move", model.move_part(id, Placement::shift(Length::mm(5.0), Length::ZERO, Length::ZERO)));
    let moved = *ok("the part", model.part(id));
    let after = ok("a tape", part_tape(model.graph_ref(), &moved, Detail::Full, heap())).digest();
    assert_eq!(before, after);
}

// ---- SOTA E2E export tests: GPU-ready GLB, Binary STL, 2D Vector SVG ---------------------

fn glb_json_chunk(glb: &[u8]) -> &str {
    assert!(glb.len() >= 20, "glb too short");
    assert_eq!(&glb[0..4], b"glTF");
    assert_eq!(u32::from_le_bytes(ok("four-byte field", glb[4..8].try_into())), 2);
    assert_eq!(ok("GLB byte length", usize::try_from(u32::from_le_bytes(ok("four-byte field", glb[8..12].try_into())))), glb.len());
    let json_len = ok("GLB byte length", usize::try_from(u32::from_le_bytes(ok("four-byte field", glb[12..16].try_into()))));
    assert_eq!(&glb[16..20], b"JSON");
    ok("valid utf8 gltf json", core::str::from_utf8(&glb[20..20 + json_len]))
}

#[test]
fn exported_child_keeps_assembly_frame_under_mirrored_parent() {
    let alloc = heap();
    let mut model = Model::new(ModelOpts { alloc, .. });
    let block = ok("block", model.graph().cuboid(BoxOpts { size: mm3(24.0, 32.0, 16.0), .. }));
    let (base, _) = ok("base", model.add(PartOpts { solid: block, name: "base" }));
    let (child, _) = ok("child", model.add(PartOpts { solid: block, name: "child" }));
    let parent_frame = Placement::shift(Length::mm(50.0), Length::ZERO, Length::ZERO)
        .then_after(&Placement::mirror(Axis::X));
    ok("mirror", model.move_part(base, parent_frame));
    ok("move", model.move_part(child, Placement::shift(Length::mm(10.0), Length::ZERO, Length::ZERO)));
    ok("attach", model.set_parent(child, Some(base)));
    let exported = ok("export", export_glb(
        model.graph_ref(), model.parts(),
        ExportOpts { alloc, scratch: alloc, tolerance: Length::mm(1.0), .. }, None,
    ));
    let scene = ok("read", blaze_cad_out::read_glb(&exported.get().glb, blaze_cad_out::GlbReadOpts {
        up: blaze_cad_out::Up::Z, limits: blaze_cad_out::Limits::SHIPPED, alloc, scratch: alloc,
    }));
    let scene = LinearGuard::new(scene, |value| value.drop_with(alloc));
    assert_eq!(scene.parts[1].parent, Some(0));
    assert!(scene.parts[1].local_matrix().det() < 0.0);
    let world = scene.world_matrix(1);
    assert!(world.det() > 0.0);
    assert!((world.translation[0] - 0.010).abs() < 1e-9);
}

#[test]
fn export_glb_gpu_optimized_lods_colliders_materials_and_hierarchy() {
    let mut model = Model::new(ModelOpts { alloc: heap(), .. });
    let base_solid = ok("base", model.graph().cuboid(BoxOpts { size: mm3(40.0, 40.0, 20.0), .. }));
    let cap_solid = ok("cap", model.graph().sphere(SphereOpts { radius: Length::mm(18.0), .. }));
    let cap_solid = ok("placed cap", model
        .graph()
        .place(cap_solid, Placement::shift(Length::ZERO, Length::ZERO, Length::mm(22.0))));

    let (base_id, _) = ok("add base", model.add(PartOpts { solid: base_solid, name: "base" }));
    let (cap_id, _) = ok("add cap", model.add(PartOpts { solid: cap_solid, name: "cap" }));
    ok("set material", model.set_material(cap_id, MaterialRole(1)));
    ok("set parent", model.set_parent(cap_id, Some(base_id)));

    // Forward parent reference must be rejected to keep the scene hierarchy a forest.
    assert!(matches!(model.set_parent(base_id, Some(cap_id)), Err(ModelError::Argument { .. })));

    const COPPER: Material<'static> = Material {
        name: "copper",
        base_colour: [0.85, 0.45, 0.25, 1.0],
        metallic: 1.0,
        roughness: 0.3,
        ..
    };
    let materials = [STEEL, COPPER];
    let steel = Density::kg_per_m3(7850.0);

    let opts = ExportOpts {
        alloc: heap(),
        scratch: heap(),
        tolerance: Length::mm(1.0),
        density: Some(steel),
        materials: &materials,
        optimize_gpu: true,
        vertex_cache_size: 32,
        lods: Some(ExportLodOpts { ratio: 0.5, fewest_triangles: 12, .. }),
        colliders: Some(ColliderMode::ConvexHull),
        ..
    };

    let out1 = ok("export glb", export_glb(model.graph_ref(), model.parts(), opts, None));
    let out2 = ok("export glb deterministic", export_glb(model.graph_ref(), model.parts(), opts, None));
    assert_eq!(out1.get().glb.as_slice(), out2.get().glb.as_slice(), "GLB export must be byte-identical");
    assert_eq!(out1.get().counts.len(), 2);
    assert!(out1.get().triangles() > 0);

    let json = glb_json_chunk(&out1.get().glb);
    assert!(json.contains("\"steel\""), "missing steel material: {json}");
    assert!(json.contains("\"copper\""), "missing copper material: {json}");
    assert!(json.contains("\"children\":[1]"), "missing parent->child hierarchy: {json}");
    assert!(json.contains("\"material\":1"), "missing role 1 material binding: {json}");
    assert!(json.contains("\"lod\":["), "missing LOD chain metadata: {json}");
    assert!(json.contains("\"collider\":{\"kind\":\"hulls\""), "missing convex hull collider: {json}");
    assert!(json.contains("\"mass\":"), "missing mass facts: {json}");

    // Also verify convex decomposition collider mode on a concave part (L-shape).
    let mut m2 = Model::new(ModelOpts { alloc: heap(), .. });
    let arm_a = ok("arm a", m2.graph().cuboid(BoxOpts { size: mm3(40.0, 12.0, 12.0), .. }));
    let arm_b = ok("arm b", m2.graph().cuboid(BoxOpts { size: mm3(12.0, 40.0, 12.0), .. }));
    let arm_b = ok("placed arm b", m2
        .graph()
        .place(arm_b, Placement::shift(Length::mm(-14.0), Length::mm(14.0), Length::ZERO)));
    let bracket = ok("L bracket", m2.graph().union(arm_a, arm_b));
    ok("add bracket", m2.add(PartOpts { solid: bracket, name: "bracket" }));

    let decomp_out = ok("export decomposed collider glb", export_glb(
        m2.graph_ref(),
        m2.parts(),
        ExportOpts {
            alloc: heap(),
            scratch: heap(),
            tolerance: Length::mm(1.5),
            colliders: Some(ColliderMode::Decompose { concavity: 0.05, rays: 16 }),
            ..
        },
        None,
    ));
    let decomp_json = glb_json_chunk(&decomp_out.get().glb);
    assert!(decomp_json.contains("\"collider\":{\"kind\":\"hulls\""), "missing decomposed collider: {decomp_json}");

    // Verify Tipsify vertex-cache optimization directly reduces or keeps low ACMR on a meshed sphere.
    let cap_part = *ok("cap part", model.part(cap_id));
    let meshed = ok("mesh sphere", mesh_part(model.graph_ref(), &cap_part, MeshPartOpts { alloc: heap(), scratch: heap(), tolerance: Length::mm(0.8), .. }, None));
    let raw_acmr = ok("raw acmr", blaze_cad_mesh::acmr(&meshed.mesh.view(), blaze_cad_mesh::AcmrOpts { cache_size: 32, scratch: heap() }));
    let cached = ok("tipsify", blaze_cad_mesh::optimize_vertex_cache(
        &meshed.mesh.view(),
        blaze_cad_mesh::CacheOpts { cache_size: 32, alloc: heap(), scratch: heap() },
    ));
    let fetched = ok("fetch", blaze_cad_mesh::optimize_vertex_fetch(&cached.view(), blaze_cad_mesh::FetchOpts { alloc: heap(), scratch: heap() }));
    let opt_acmr = ok("opt acmr", blaze_cad_mesh::acmr(&fetched.view(), blaze_cad_mesh::AcmrOpts { cache_size: 32, scratch: heap() }));
    assert!(opt_acmr <= raw_acmr + 1e-6, "GPU vertex-cache optimization regressed ACMR: raw={raw_acmr}, opt={opt_acmr}");
    assert!(opt_acmr < 1.1, "Tipsify ACMR should be near optimal (< 1.1), got {opt_acmr}");
}

#[test]
fn export_stl_binary_valid_units_and_deterministic() {
    let mut model = Model::new(ModelOpts { alloc: heap(), .. });
    let ball = ok("sphere", model.graph().sphere(SphereOpts { radius: Length::mm(20.0), .. }));
    let (_, part) = ok("part", model.add(PartOpts { solid: ball, name: "ball" }));

    let export_mm = || export_stl(
        model.graph_ref(),
        &part,
        ExportStlOpts { alloc: heap(), scratch: heap(), tolerance: Length::mm(1.0), unit: StlUnit::Millimetres, .. },
        None,
    );
    let mm_out1 = ok("stl mm", export_mm());
    let mm_out1 = LinearGuard::new(mm_out1, |value| value.drop_with(heap()));
    let mm_out2 = ok("stl mm deterministic", export_mm());
    let identical = mm_out1.stl.as_slice() == mm_out2.stl.as_slice();
    mm_out2.drop_with(heap());
    assert!(identical, "STL export must be byte-identical");

    let bytes = &mm_out1.stl;
    assert!(bytes.starts_with(b"blaze-cad binary stl (mm): ball"), "unexpected header");
    assert!(!bytes.starts_with(b"solid "), "binary STL header must never begin with 'solid '");
    let n_tris = u32::from_le_bytes(ok("four-byte field", bytes[80..84].try_into()));
    assert_eq!(n_tris, mm_out1.count.written);
    assert!(n_tris >= 8);
    assert_eq!(bytes.len(), 84 + ok("STL triangle count", usize::try_from(n_tris)) * 50);

    // Check first vertex magnitude is ~20 mm in Millimetres mode, ~0.02 m in Metres mode.
    let first_radius = |data: &[u8]| {
        let vx = f32::from_le_bytes(ok("four-byte field", data[96..100].try_into()));
        let vy = f32::from_le_bytes(ok("four-byte field", data[100..104].try_into()));
        let vz = f32::from_le_bytes(ok("four-byte field", data[104..108].try_into()));
        (vx * vx + vy * vy + vz * vz).sqrt()
    };
    let r_mm = first_radius(bytes);
    assert!((r_mm - 20.0).abs() <= 1.5, "expected ~20 mm radius in mm STL, got {r_mm}");

    let m_out = ok("stl m", export_stl(
        model.graph_ref(),
        &part,
        ExportStlOpts { alloc: heap(), scratch: heap(), tolerance: Length::mm(1.0), unit: StlUnit::Metres, title: "custom", .. },
        None,
    ));
    let m_out = LinearGuard::new(m_out, |value| value.drop_with(heap()));
    assert!(m_out.stl.starts_with(b"blaze-cad binary stl (m): custom"));
    let r_m = first_radius(&m_out.stl);
    assert!((r_m - 0.02).abs() <= 0.0015, "expected ~0.02 m radius in m STL, got {r_m}");
}

#[test]
fn export_section_svg_box_with_hole_produces_two_contours() {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let plate = ok("plate", g.cuboid(BoxOpts { size: mm3(60.0, 40.0, 20.0), .. }));
    let hole = ok("hole", g.cylinder(CylinderOpts { radius: Length::mm(10.0), height: Length::mm(40.0), .. }));
    let solid = ok("plate with hole", g.difference(plate, hole));

    let export = || export_section_svg(
        &g,
        solid,
        SectionSvgOpts { alloc: heap(), scratch: heap(), step: Length::mm(1.0), title: "plate section", .. },
    );
    let svg1 = ok("section svg", export());
    let svg1 = LinearGuard::new(svg1, |value| value.drop_with(heap()));
    let svg2 = ok("section svg deterministic", export());
    let identical = svg1.as_slice() == svg2.as_slice();
    svg2.drop_with(heap());
    assert!(identical, "SVG section export must be byte-identical");

    let text = ok("utf8 svg", core::str::from_utf8(&svg1));
    assert!(text.starts_with("<?xml version=\"1.0\""), "missing xml header");
    assert!(text.contains("<title>plate section</title>"), "missing title");
    assert!(text.contains("fill-rule=\"evenodd\""), "missing evenodd fill rule");
    assert!(text.contains("id=\"dimensions\""), "missing dimensions");
    assert!(text.contains("id=\"scale-bar\""), "missing scale bar");

    // Extract the `silhouette` path's `d="..."` attribute and verify it has 2 closed loops
    // (outer 60×40 rectangle + inner r=10 circular hole).
    let sil_start = some("silhouette path", text.find("id=\"silhouette\" d=\"")) + "id=\"silhouette\" d=\"".len();
    let sil_end = some("end of d attr", text[sil_start..].find('"'));
    let d_attr = &text[sil_start..sil_start + sil_end];
    let z_count = d_attr.matches('Z').count();
    assert_eq!(z_count, 2, "expected 2 closed contours (box + hole), got {z_count} in d={d_attr}");
}

// ---- Early-exit no_interference & no_interference_assembly -------------------------------

#[test]
fn no_interference_early_exit_terminates_in_tiny_box_budget() {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    // Exact/Outside multi-primitive parts (union preserves Outside distance).
    let body_a = ok("body a", g.cuboid(BoxOpts { size: mm3(40.0, 40.0, 10.0), round: Length::mm(3.0), .. }));
    let boss_a = ok("boss a", g.cylinder(CylinderOpts { radius: Length::mm(10.0), height: Length::mm(24.0), .. }));
    let part_a = ok("part a", g.union(body_a, boss_a));

    // 1) Far apart (gap = 60 mm >> clearance = 5 mm): AABB lower bound >= clearance exits in 0 boxes!
    let far_b = ok("far b", g.place(part_a, Placement::shift(Length::mm(100.0), Length::ZERO, Length::ZERO)));
    let shape = CompileOpts { alloc: heap(), detail: Detail::Shape, .. };
    let ta = ok("ta", compile(&g, part_a.id(), shape));
    let tb_far = ok("tb_far", compile(&g, far_b.id(), shape));
    let c_far = ok("far check", no_interference(
        &ta,
        &tb_far,
        InterferenceOpts { clearance: Length::mm(5.0), scratch: heap(), most_boxes: 4, .. },
    ));
    assert!(c_far.verdict.passed(), "far parts should pass in <= 4 boxes, got {:?}", c_far.verdict);

    // 2) Overlapping (gap = 0 < clearance = 5 mm): early-exit stop_below settles immediately!
    let hit_b = ok("hit b", g.place(part_a, Placement::shift(Length::mm(10.0), Length::ZERO, Length::ZERO)));
    let tb_hit = ok("tb_hit", compile(&g, hit_b.id(), shape));
    let c_hit = ok("hit check", no_interference(
        &ta,
        &tb_hit,
        InterferenceOpts { clearance: Length::mm(5.0), scratch: heap(), most_boxes: 4, .. },
    ));
    assert!(matches!(c_hit.verdict, Verdict::Found(_)), "overlapping parts should be Found in <= 4 boxes, got {:?}", c_hit.verdict);
}

#[test]
fn no_interference_assembly_prunes_broad_phase_and_finds_witness_pair() {
    // 1) 3×3 grid of well-separated cubes: all 36 pairs pruned in O(1) by AABB gap >= clearance.
    let mut m_ok = Model::new(ModelOpts { alloc: heap(), .. });
    let cube = ok("cube", m_ok.graph().cuboid(BoxOpts { size: mm3(20.0, 20.0, 20.0), .. }));
    let names = ["g0", "g1", "g2", "g3", "g4", "g5", "g6", "g7", "g8"];
    for (idx, name) in names.iter().enumerate() {
        let idx = ok("3x3 cube index", u32::try_from(idx));
        let gx = f64::from(idx % 3) * 50.0;
        let gy = f64::from(idx / 3) * 50.0;
        let s = ok("place", m_ok.graph().place(cube, Placement::shift(Length::mm(gx), Length::mm(gy), Length::ZERO)));
        ok("add", m_ok.add(PartOpts { solid: s, name }));
    }
    let res_ok = ok("assembly ok", m_ok
        .no_interference(InterferenceOpts { clearance: Length::mm(5.0), scratch: heap(), .. }));
    assert!(res_ok.verdict.passed(), "expected pass, got {:?}", res_ok.verdict);
    assert_eq!(res_ok.boxes, 0, "broad-phase AABB pruning should evaluate 0 boxes");

    // 2) 5 parts where pair (1, 3) is only 2 mm apart (< 5 mm clearance).
    let mut m_bad = Model::new(ModelOpts { alloc: heap(), .. });
    let box20 = ok("box20", m_bad.graph().cuboid(BoxOpts { size: mm3(20.0, 20.0, 20.0), .. }));
    let coords = [0.0, 100.0, 200.0, 122.0, 300.0];
    let pnames = ["p0", "p1", "p2", "p3", "p4"];
    for (x, name) in coords.iter().zip(pnames.iter()) {
        let s = ok("place", m_bad.graph().place(box20, Placement::shift(Length::mm(*x), Length::ZERO, Length::ZERO)));
        ok("add", m_bad.add(PartOpts { solid: s, name }));
    }
    let res_bad = ok("assembly bad", m_bad
        .no_interference(InterferenceOpts { clearance: Length::mm(5.0), scratch: heap(), .. }));
    match res_bad.verdict {
        Verdict::Found(f) => {
            assert_eq!(f.pair, [1, 3], "expected witness pair (1, 3), got {:?}", f.pair);
            assert_eq!(f.names, [Name::new("p1"), Name::new("p3")]);
            assert!(f.gap[1] < Length::mm(5.0));
            let msg: FixedString<1024> = test_text(format_args!("{}", Shown(&res_bad.verdict)));
            assert!(msg.contains("p1 and p3"), "unexpected Show message: {msg}");
        }
        Verdict::Pass | Verdict::Unknown(_) => {
            panic!("expected Verdict::Found for pair (1, 3), got {:?}", res_bad.verdict);
        }
    }
}

// ---- SOTA DFM checks: overhang_check & draft_angle_check ---------------------------------

#[test]
fn overhang_check_cube_passes_and_t_overhang_fails() {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    // 1) Solid cube resting on build plate: passes 45° overhang check.
    let cube = ok("cube", g.cuboid(BoxOpts { size: mm3(20.0, 20.0, 20.0), .. }));
    let cube_part = ok("cube part", Part::new(&mut g, PartOpts { solid: cube, name: "cube" }));
    let res_cube = ok("overhang cube", overhang_check(&g, &cube_part, OverhangOpts { scratch: heap(), .. }));
    assert!(res_cube.verdict.passed(), "cube must pass overhang check, got {:?}", res_cube.verdict);

    // 2) T-overhang: vertical stem (10×10×22 at z ∈ [0, 22]) unioned with wide top bar
    // (40×10×10 at z ∈ [20, 30]) — overlapped by 2 mm so the joint is solid with no internal seam.
    let stem = ok("stem", g.cuboid(BoxOpts { size: mm3(10.0, 10.0, 22.0), .. }));
    let stem = ok("placed stem", g.place(stem, Placement::shift(Length::ZERO, Length::ZERO, Length::mm(11.0))));
    let bar = ok("bar", g.cuboid(BoxOpts { size: mm3(40.0, 10.0, 10.0), .. }));
    let bar = ok("placed bar", g.place(bar, Placement::shift(Length::ZERO, Length::ZERO, Length::mm(25.0))));
    let tee = ok("T-shape", g.union(stem, bar));
    let tee_part = ok("tee part", Part::new(&mut g, PartOpts { solid: tee, name: "tee" }));

    let res_tee = ok("overhang tee", overhang_check(&g, &tee_part, OverhangOpts { scratch: heap(), .. }));
    match res_tee.verdict {
        Verdict::Found(f) => {
            assert!(f.angle.as_degrees() >= 85.0, "expected ~90 deg overhang, got {}", f.angle.as_degrees());
            assert!((f.at[2].as_mm() - 20.0).abs() <= 0.5, "expected witness at z ≈ 20 mm, got {:?}", f.at);
            let msg: FixedString<1024> = test_text(format_args!("{}", Shown(&res_tee.verdict)));
            assert!(msg.contains("overhang of 90 deg"), "unexpected Show output: {msg}");
        }
        Verdict::Pass | Verdict::Unknown(_) => {
            panic!("T-overhang must fail overhang_check, got {:?}", res_tee.verdict);
        }
    }

    // Translating the part preserves its overhang CheckKey.
    let shifted_tee = tee_part.moved_to(Placement::shift(Length::mm(50.0), Length::mm(-30.0), Length::mm(12.0)));
    let res_shifted = ok("shifted tee", overhang_check(&g, &shifted_tee, OverhangOpts { scratch: heap(), .. }));
    assert_eq!(res_tee.key, res_shifted.key, "translation must keep overhang CheckKey");

    // 3) Flipping the T-shape 180° around X puts the wide bar flat on the build plate: passes!
    let flipped_tee = tee_part.moved_to(Placement::rotation(Axis::X, Angle::degrees(180.0)));
    let res_flipped = ok("flipped tee", overhang_check(&g, &flipped_tee, OverhangOpts { scratch: heap(), .. }));
    assert!(res_flipped.verdict.passed(), "flipped T-shape must pass overhang check, got {:?}", res_flipped.verdict);
}

fn overhang_case(tape: &Tape, plant: impl Planted<OverhangPlant> + Copy) -> Result<(), Broken<CadBroken>> {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let has_overhang = tape.coin("T-overhang");
    let solid: Solid<Bound> = if has_overhang {
        let stem_w = i64_f64(tape.int_in(8..=12i64, "stem width mm"));
        let bar_w = stem_w + i64_f64(tape.int_in(14..=24i64, "overhang extra mm"));
        let stem_h = i64_f64(tape.int_in(12..=20i64, "stem height mm"));
        let bar_h = i64_f64(tape.int_in(8..=12i64, "bar height mm"));
        let stem = g.cuboid(BoxOpts { size: mm3(stem_w, stem_w, stem_h + 2.0), .. }).map_err(harness)?;
        let stem = g.place(stem, Placement::shift(Length::ZERO, Length::ZERO, Length::mm((stem_h + 2.0) / 2.0))).map_err(harness)?;
        let bar = g.cuboid(BoxOpts { size: mm3(bar_w, stem_w, bar_h), .. }).map_err(harness)?;
        let bar = g
            .place(bar, Placement::shift(Length::ZERO, Length::ZERO, Length::mm(stem_h + bar_h / 2.0)))
            .map_err(harness)?;
        g.union(stem, bar).map_err(harness)?.weaken()
    } else {
        let side = i64_f64(tape.int_in(14..=26i64, "cube side mm"));
        let h = i64_f64(tape.int_in(14..=26i64, "cube height mm"));
        g.cuboid(BoxOpts { size: mm3(side, side, h), .. }).map_err(harness)?.weaken()
    };
    let part = Part::new(&mut g, PartOpts { solid, name: "p" }).map_err(harness)?;
    let got = overhang_check_planted(
        &g,
        &part,
        OverhangOpts { max_angle: Angle::degrees(45.0), sample_size: Length::mm(3.0), scratch: heap(), .. },
        plant,
    )
    .map_err(harness)?;
    match (has_overhang, &got.verdict) {
        (true, Verdict::Found(f)) if f.angle.as_degrees() > 45.0 => Ok(()),
        (false, Verdict::Pass) => Ok(()),
        (_, v) => Err(Broken::Oracle(CadBroken::OverhangWrong { should_fail: has_overhang, verdict: *v })),
    }
}

impl blaze_sim::Plant<CadBroken> for OverhangPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::FlippedBuildDir];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::FlippedBuildDir => "FlippedBuildDir",
        }
    }

    fn breaks(self) -> blaze_sim::Expect<CadBroken> {
        match self {
            Self::None => blaze_sim::Expect::new("no invariant", |_| false),
            Self::FlippedBuildDir => blaze_sim::Expect::new(
                stringify!(CadBroken::OverhangWrong { .. }),
                |broken| matches!(broken, CadBroken::OverhangWrong { .. }),
            ),
        }
    }
}

#[test]
fn overhang_check_agrees_with_geometry() {
    check(Config::cases(20), |tape| overhang_case(tape, NoPlant));
}

#[test]
fn overhang_plants_are_caught() {
    controls(Config::cases(20), |tape, plant: OverhangPlant| overhang_case(tape, plant));
}

#[test]
fn draft_angle_check_cone_passes_box_and_undercut_fail() {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });

    // 1) Tapered frustum (bottom 20 mm, top 15 mm, height 30 mm -> ~9.46° draft): passes at 2°, fails at 15°.
    let frustum = ok("frustum", g
        .cone(ConeOpts { bottom: Length::mm(20.0), top: Length::mm(15.0), height: Length::mm(30.0), .. }));
    let frustum_part = ok("frustum part", Part::new(&mut g, PartOpts { solid: frustum, name: "frustum" }));
    let pass_2 = ok("draft pass 2 deg", draft_angle_check(
        &g,
        &frustum_part,
        DraftOpts { min_draft: Angle::degrees(2.0), scratch: heap(), .. },
    ));
    assert!(pass_2.verdict.passed(), "9.46 deg frustum must pass 2 deg draft check, got {:?}", pass_2.verdict);

    let fail_15 = ok("draft fail 15 deg", draft_angle_check(
        &g,
        &frustum_part,
        DraftOpts { min_draft: Angle::degrees(15.0), scratch: heap(), .. },
    ));
    match fail_15.verdict {
        Verdict::Found(f) => {
            assert!(!f.undercut, "9.46 deg frustum is insufficient draft, not undercut");
            assert!((f.angle.as_degrees() - 9.4623).abs() < 0.5, "unexpected angle {}", f.angle.as_degrees());
        }
        Verdict::Pass | Verdict::Unknown(_) => {
            panic!("expected insufficient draft at 15 deg, got {:?}", fail_15.verdict);
        }
    }

    // 2) Vertical box (0° draft on side walls): fails at 2°.
    let box_s = ok("box", g.cuboid(BoxOpts { size: mm3(20.0, 20.0, 20.0), .. }));
    let box_part = ok("box part", Part::new(&mut g, PartOpts { solid: box_s, name: "box" }));
    let fail_box = ok("draft box", draft_angle_check(&g, &box_part, DraftOpts { min_draft: Angle::degrees(2.0), scratch: heap(), .. }));
    match fail_box.verdict {
        Verdict::Found(f) => {
            assert!(!f.undercut, "vertical wall is 0 deg draft, not undercut");
            assert!(f.angle.as_degrees().abs() < 0.5, "expected ~0 deg draft, got {}", f.angle.as_degrees());
            let msg: FixedString<1024> = test_text(format_args!("{}", Shown(&fail_box.verdict)));
            assert!(msg.contains("insufficient draft"), "unexpected Show output: {msg}");
        }
        Verdict::Pass | Verdict::Unknown(_) => {
            panic!("vertical box must fail draft check, got {:?}", fail_box.verdict);
        }
    }

    // 3) Inverted cone (bottom 15 mm, top 20 mm, height 30 mm -> ~-9.46° undercut): fails with undercut = true!
    let undercut_cone = ok("inverted cone", g
        .cone(ConeOpts { bottom: Length::mm(15.0), top: Length::mm(20.0), height: Length::mm(30.0), .. }));
    let uc_part = ok("inverted part", Part::new(&mut g, PartOpts { solid: undercut_cone, name: "inverted" }));
    let fail_uc = ok("draft undercut", draft_angle_check(&g, &uc_part, DraftOpts { min_draft: Angle::degrees(2.0), scratch: heap(), .. }));
    match fail_uc.verdict {
        Verdict::Found(f) => {
            assert!(f.undercut, "inverted cone must be flagged as undercut");
            assert!(f.angle.as_degrees() < -8.0, "expected negative undercut angle, got {}", f.angle.as_degrees());
            let msg: FixedString<1024> = test_text(format_args!("{}", Shown(&fail_uc.verdict)));
            assert!(msg.contains("undercut of"), "unexpected Show output: {msg}");
        }
        Verdict::Pass | Verdict::Unknown(_) => {
            panic!("inverted cone must fail draft check as undercut, got {:?}", fail_uc.verdict);
        }
    }
}

fn draft_case(tape: &Tape, plant: impl Planted<DraftPlant> + Copy) -> Result<(), Broken<CadBroken>> {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let kind = tape.index(3, "shape kind");
    let h = i64_f64(tape.int_in(18..=30i64, "height mm"));
    let r_big = i64_f64(tape.int_in(16..=22i64, "big radius mm"));
    let delta = i64_f64(tape.int_in(4..=7i64, "taper delta mm"));
    let r_small = r_big - delta;
    let (solid, should_fail): (Solid<Bound>, bool) = match kind {
        0 => {
            // Properly drafted frustum (taper > 7° >> min_draft = 2°): passes.
            let c = g
                .cone(ConeOpts { bottom: Length::mm(r_big), top: Length::mm(r_small), height: Length::mm(h), .. })
                .map_err(harness)?;
            (c.weaken(), false)
        }
        1 => {
            // Inverted frustum (undercut < -7°): fails (caught by IgnoreUndercutSign plant!).
            let c = g
                .cone(ConeOpts { bottom: Length::mm(r_small), top: Length::mm(r_big), height: Length::mm(h), .. })
                .map_err(harness)?;
            (c.weaken(), true)
        }
        _ => {
            // Vertical cuboid (0° draft): fails.
            let b = g.cuboid(BoxOpts { size: mm3(r_big, r_big, h), .. }).map_err(harness)?;
            (b.weaken(), true)
        }
    };
    let part = Part::new(&mut g, PartOpts { solid, name: "molded" }).map_err(harness)?;
    let got = draft_angle_check_planted(
        &g,
        &part,
        DraftOpts { min_draft: Angle::degrees(2.0), sample_size: Length::mm(3.0), scratch: heap(), .. },
        plant,
    )
    .map_err(harness)?;
    match (should_fail, &got.verdict) {
        (true, Verdict::Found(_)) => Ok(()),
        (false, Verdict::Pass) => Ok(()),
        (_, v) => Err(Broken::Oracle(CadBroken::DraftWrong { should_fail, verdict: *v })),
    }
}

impl blaze_sim::Plant<CadBroken> for DraftPlant {
    const NONE: Self = Self::None;
    const ALL: &'static [Self] = &[Self::IgnoreUndercutSign];

    fn name(self) -> &'static str {
        match self {
            Self::None => "None",
            Self::IgnoreUndercutSign => "IgnoreUndercutSign",
        }
    }

    fn breaks(self) -> blaze_sim::Expect<CadBroken> {
        match self {
            Self::None => blaze_sim::Expect::new("no invariant", |_| false),
            Self::IgnoreUndercutSign => blaze_sim::Expect::new(
                stringify!(CadBroken::DraftWrong { should_fail: true, .. }),
                |broken| matches!(broken, CadBroken::DraftWrong { should_fail: true, .. }),
            ),
        }
    }
}

#[test]
fn draft_angle_check_agrees_with_geometry() {
    check(Config::cases(24), |tape| draft_case(tape, NoPlant));
}

#[test]
fn draft_plants_are_caught() {
    controls(Config::cases(24), |tape, plant: DraftPlant| draft_case(tape, plant));
}

// ---- Kernel & Studio picture ergonomics --------------------------------------------------

#[test]
fn gyroid_booleans_and_picture_studio() {
    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let lattice = ok("gyroid", gyroid(&mut g, GyroidOpts { period: Length::mm(10.0), thickness: Length::mm(2.0), .. }));
    let cube = ok("cube", g.cuboid(BoxOpts { size: mm3(20.0, 20.0, 20.0), .. })).weaken::<Bound>();
    let gyroid_cube = ok("gyroid cube", intersect_all(&mut g, &[lattice, cube]));

    let s1 = ok("s1", g.sphere(SphereOpts { radius: Length::mm(8.0), .. }));
    let s2 = ok("s2", g.place(s1, Placement::shift(Length::mm(14.0), Length::ZERO, Length::ZERO)));
    let s3 = ok("s3", g.place(s1, Placement::shift(Length::mm(-14.0), Length::ZERO, Length::ZERO)));
    let beads = ok("union_all", union_all(&mut g, &[s1, s2, s3]));

    let scene = ok("combined", union_all(&mut g, &[gyroid_cube, beads.weaken()]));
    let view = View {
        eye: mm3(45.0, -50.0, 35.0),
        target: mm3(0.0, 0.0, 0.0),
        projection: Projection::Perspective { fov: Angle::degrees(35.0) },
        width: 48,
        height: 48,
        ..
    };

    let classic = ok("classic picture", picture(&g, scene, view, PictureOpts { alloc: heap(), scratch: heap(), .. }));
    let studio1 = ok("studio picture", picture_studio(&g, scene, view, PictureOpts { alloc: heap(), scratch: heap(), .. }));
    let studio2 = ok("studio picture 2", picture_studio(&g, scene, view, PictureOpts { alloc: heap(), scratch: heap(), .. }));

    assert!(classic.stats.hits > 50, "expected solid hits in classic render, got {}", classic.stats.hits);
    assert!(studio1.stats.hits > 50, "expected solid hits in studio render, got {}", studio1.stats.hits);
    assert_eq!(studio1.pixels(), studio2.pixels(), "picture_studio must be deterministic");
    assert_ne!(
        classic.pixels(),
        studio1.pixels(),
        "Studio shading + 2x2 supersampling should differ from classic Lambertian"
    );
}

#[test]
fn decimate_mesh_reduces_triangles_within_hausdorff_bound() {
    let mut model = Model::new(ModelOpts { alloc: heap(), .. });
    let s = ok("sphere", model.graph().sphere(SphereOpts { radius: Length::mm(25.0), .. }));
    let (_, part) = ok("add", model.add(PartOpts { solid: s, name: "ball" }));
    let meshed = ok("mesh", mesh_part(
        model.graph_ref(),
        &part,
        MeshPartOpts { alloc: heap(), scratch: heap(), tolerance: Length::mm(0.3), .. },
        None,
    ));
    let orig_tris = meshed.mesh.view().triangle_count();
    let max_err = Length::mm(1.0);
    let dec = ok("decimate", decimate_mesh(
        &meshed.verified(),
        DecimatePartOpts {
            target: Target::Error(max_err),
            alloc: heap(),
            scratch: heap(),
            ..
        },
    ));
    let dec_tris = dec.mesh.view().triangle_count();
    assert!(dec.verified().is_some(), "decimated mesh keeps Verified proof");
    assert!(dec_tris < orig_tris, "expected fewer triangles: {dec_tris} vs {orig_tris}");
    assert!(dec.error_bound <= max_err, "error_bound {:?} exceeded {:?}", dec.error_bound, max_err);
}

// ---- SOTA Game-Asset Workflow: Fidelity (Lost Holes & Bevels), Budgets, Report & Mesh Preview ----

fn fidelity_case(tape: &Tape, plant: impl Planted<FidelityPlant> + Copy) -> Result<(), Broken<CadBroken>> {
    use blaze_cad_mesh::{COS_32_DEGREES, DecimateOpts, MeshLimits, Source, Target, decimate};

    // 1) Off-center through-hole hidden inside a large flat plate's 2-triangle face:
    // the solid box mesh bridges the hole completely; its centroid sits on solid material, so
    // only interval-guided triangle subdivision catches the lost hole!
    let hole_r = i64_f64(tape.int_in(10..=15i64, "hole radius mm"));
    let hole_x = i64_f64(tape.int_in(42..=58i64, "hole offset x mm"));
    let hole_y = i64_f64(tape.int_in(38..=54i64, "hole offset y mm"));

    let mut g = Graph::new(GraphOpts { alloc: heap(), .. });
    let plate = g.cuboid(BoxOpts { size: mm3(200.0, 200.0, 20.0), .. }).map_err(harness)?;
    let cutter = g.cylinder(CylinderOpts { radius: Length::mm(hole_r), height: Length::mm(40.0), .. }).map_err(harness)?;
    let cutter = g
        .place(cutter, Placement::shift(Length::mm(hole_x), Length::mm(hole_y), Length::ZERO))
        .map_err(harness)?;
    let holed = g.difference(plate, cutter).map_err(harness)?;
    let holed_part = Part::new(&mut g, PartOpts { solid: holed, name: "holed_plate" }).map_err(harness)?;
    let solid_part = Part::new(&mut g, PartOpts { solid: plate, name: "solid_plate" }).map_err(harness)?;

    // Build a minimal 12-triangle sharp box mesh of the un-holed plate (giant wall faces).
    let raw_solid = mesh_part(&g, &solid_part, MeshPartOpts { alloc: heap(), scratch: heap(), tolerance: Length::mm(2.0), .. }, None)
        .map_err(harness)?;
    let simplify = |mesh: blaze_cad_mesh::Verified<'_>| decimate(
        Source::Verified(mesh),
        DecimateOpts {
            target: Target::Error(Length::mm(1.0)),
            cos_crease: COS_32_DEGREES,
            limits: MeshLimits::SHIPPED,
            alloc: heap(),
            scratch: heap(),
            ..
        },
    );
    let box_12 = simplify(raw_solid.verified()).map_err(harness)?;

    let res_hole = check_mesh_fidelity_planted(
        &g,
        &holed_part,
        &box_12.mesh.view(),
        None,
        FidelityOpts {
            hole_tolerance: Length::mm(3.0),
            surface_tolerance: Length::mm(3.0),
            min_hole_feature: Length::mm(6.0),
            scratch: heap(),
            ..
        },
        plant,
    )
    .map_err(harness)?;
    if !matches!(res_hole.verdict, Verdict::Found(FidelityFinding::LostHole { .. })) {
        return Err(Broken::Oracle(CadBroken::FidelityWrong {
            what: "off-center lost hole",
            verdict: res_hole.verdict,
        }));
    }

    // 2) Lost bevel whose positional corner offset `r*(sqrt(2)-1)` (~2.9..3.7 mm) is BELOW a
    // permissive 8 mm position tolerance, yet whose surface normal deviates by 45 deg!
    let bevel_r = i64_f64(tape.int_in(7..=9i64, "bevel radius mm"));
    let rounded = g
        .cuboid(BoxOpts { size: mm3(100.0, 100.0, 40.0), round: Length::mm(bevel_r), .. })
        .map_err(harness)?;
    let sharp = g.cuboid(BoxOpts { size: mm3(100.0, 100.0, 40.0), .. }).map_err(harness)?;
    let rounded_part = Part::new(&mut g, PartOpts { solid: rounded, name: "beveled" }).map_err(harness)?;
    let sharp_part = Part::new(&mut g, PartOpts { solid: sharp, name: "sharp" }).map_err(harness)?;

    let raw_sharp = mesh_part(&g, &sharp_part, MeshPartOpts { alloc: heap(), scratch: heap(), tolerance: Length::mm(1.5), .. }, None)
        .map_err(harness)?;
    let sharp_12 = simplify(raw_sharp.verified()).map_err(harness)?;

    let res_bevel = check_mesh_fidelity_planted(
        &g,
        &rounded_part,
        &sharp_12.mesh.view(),
        None,
        FidelityOpts {
            hole_tolerance: Length::mm(8.0),
            surface_tolerance: Length::mm(8.0),
            bevel_probe_tolerance: Some(Length::mm(0.5)),
            max_normal_error: Angle::degrees(18.0),
            min_hole_feature: Length::mm(4.0),
            scratch: heap(),
            ..
        },
        plant,
    )
    .map_err(harness)?;
    if !matches!(res_bevel.verdict, Verdict::Found(FidelityFinding::LostBevel { .. })) {
        return Err(Broken::Oracle(CadBroken::FidelityWrong {
            what: "lost bevel",
            verdict: res_bevel.verdict,
        }));
    }

    // 3) Per-feature critical target: mark the bridged off-center hole with a tight 1.5 mm
    // keyhole target even when the part-wide tolerances are super loose (25 mm, 60 deg) so ONLY
    // per-feature target enforcement catches it!
    let feat = [FeatureTarget::new(FeatureTargetOpts {
        name: "keyhole_a",
        kind: FeatureKind::Keyhole,
        region: FeatureRegion::Ball {
            center: blaze_math::Vec3::new(hole_x / 1000.0, hole_y / 1000.0, 0.010),
            radius: Length::mm(hole_r + 4.0),
        },
        max_error: Some(Length::mm(1.5)),
        max_normal_error: Some(Angle::degrees(45.0)),
        min_feature: Some(Length::mm(5.0)),
        protect: FeatureProtect::Pinned,
    })];
    let res_feat = check_mesh_fidelity_planted(
        &g,
        &holed_part,
        &box_12.mesh.view(),
        None,
        FidelityOpts {
            hole_tolerance: Length::mm(25.0),
            surface_tolerance: Length::mm(25.0),
            max_normal_error: Angle::degrees(60.0),
            min_hole_feature: Length::mm(20.0),
            features: &feat,
            scratch: heap(),
            ..
        },
        plant,
    )
    .map_err(harness)?;
    if !matches!(res_feat.verdict, Verdict::Found(FidelityFinding::FeatureMissed { .. })) {
        return Err(Broken::Oracle(CadBroken::FidelityWrong {
            what: "critical feature target",
            verdict: res_feat.verdict,
        }));
    }
    Ok(())
}

#[test]
fn fidelity_plants_are_caught() {
    controls(Config::cases(4), |tape, plant: FidelityPlant| fidelity_case(tape, plant));
}

#[test]
fn allocate_budgets_honors_explicit_caps_weights_and_total() {
    let inputs = [
        BudgetInput { natural_triangles: 10_000, explicit_cap: Some(3_000), weight: 1.0 },
        BudgetInput { natural_triangles: 20_000, explicit_cap: None, weight: 2.0 },
        BudgetInput { natural_triangles: 15_000, explicit_cap: None, weight: 1.0 },
        BudgetInput { natural_triangles: 40, explicit_cap: None, weight: 1.0 },
    ];
    let alloc = ok("allocate", allocate_budgets(&inputs, 10_000, 24, heap()));
    let alloc = LinearGuard::new(alloc, |value| value.drop_with(heap()));
    assert_eq!(alloc[0], 3_000, "explicit cap honored");
    assert!(alloc[1] > alloc[2], "higher weight & natural count gets more budget: {} vs {}", alloc[1], alloc[2]);
    assert!(alloc[3] >= 24 && alloc[3] <= 40, "small part keeps floor: {}", alloc[3]);
    let sum: u32 = alloc.iter().copied().sum();
    assert!(sum <= 10_000, "total {sum} exceeded budget 10000");

    // When natural total already fits, zero compression occurs.
    let easy = ok("easy", allocate_budgets(&inputs, 100_000, 24, heap()));
    let unchanged = easy.as_slice() == &[3_000, 20_000, 15_000, 40];
    easy.drop_with(heap());
    assert!(unchanged, "budgets changed despite fitting the total");
}

#[test]
fn game_asset_workflow_budgets_fidelity_report_and_mesh_preview() {
    let mut model = Model::new(ModelOpts { alloc: heap(), .. });

    // Meter-scale mini-cabin assembly:
    // 1. Walls shell (3.0 x 2.4 x 2.0 m) with 2 window cutouts + 1 door opening (genus = 3!)
    let g = model.graph();
    let outer = ok("outer", g.cuboid(BoxOpts { size: mm3(3000.0, 2400.0, 2000.0), round: Length::mm(20.0), .. }));
    let inner = ok("inner", g.cuboid(BoxOpts { size: mm3(2700.0, 2100.0, 2200.0), .. }));
    let shell = ok("shell", g.difference(outer, inner));
    let win_a = ok("win a", g.cuboid(BoxOpts { size: mm3(500.0, 600.0, 600.0), .. }));
    let win_a = ok("place win a", g.place(win_a, Placement::shift(Length::mm(-700.0), Length::mm(-1200.0), Length::mm(100.0))));
    let win_b = ok("win b", g.cuboid(BoxOpts { size: mm3(500.0, 600.0, 600.0), .. }));
    let win_b = ok("place win b", g.place(win_b, Placement::shift(Length::mm(700.0), Length::mm(-1200.0), Length::mm(100.0))));
    let door = ok("door", g.cuboid(BoxOpts { size: mm3(650.0, 600.0, 1200.0), .. }));
    let door = ok("place door", g.place(door, Placement::shift(Length::ZERO, Length::mm(1200.0), Length::mm(-200.0))));
    let cutouts = ok("cutouts", union_all(g, &[win_a, win_b, door]));
    let walls = ok("walls", g.difference(shell, cutouts));
    let walls = ok("place walls", g.place(walls, Placement::shift(Length::ZERO, Length::ZERO, Length::mm(1000.0))));

    // 2. Beveled roof slab resting atop the walls.
    let roof = ok("roof", g.cuboid(BoxOpts { size: mm3(3400.0, 2800.0, 220.0), round: Length::mm(25.0), .. }));
    let roof = ok("place roof", g.place(roof, Placement::shift(Length::ZERO, Length::ZERO, Length::mm(2110.0))));

    // 3. Stone chimney with a cylindrical through-flue (genus = 1!).
    let chim_body = ok("chim body", g.cuboid(BoxOpts { size: mm3(550.0, 550.0, 1400.0), .. }));
    let flue = ok("flue", g.cylinder(CylinderOpts { radius: Length::mm(120.0), height: Length::mm(1800.0), .. }));
    let chimney = ok("chimney", g.difference(chim_body, flue));
    let chimney = ok("place chimney", g.place(chimney, Placement::shift(Length::mm(950.0), Length::mm(550.0), Length::mm(2500.0))));

    let (walls_id, _) = ok("add walls", model.add(PartOpts { solid: walls, name: "walls" }));
    let (roof_id, _) = ok("add roof", model.add(PartOpts { solid: roof, name: "roof" }));
    let (chimney_id, _) = ok("add chimney", model.add(PartOpts { solid: chimney, name: "chimney" }));

    ok("mat walls", model.set_material(walls_id, MaterialRole(0)));
    ok("mat roof", model.set_material(roof_id, MaterialRole(1)));
    ok("mat chimney", model.set_material(chimney_id, MaterialRole(2)));

    ok("budget roof", model.set_budget(roof_id, PartBudget::max_triangles(1_500)));

    const WOOD: Material<'static> = Material {
        name: "wood.wall",
        base_colour: [0.46, 0.28, 0.14, 1.0],
        metallic: 0.0,
        roughness: 0.78,
        ..
    };
    const SLATE: Material<'static> = Material {
        name: "slate.roof",
        base_colour: [0.18, 0.21, 0.26, 1.0],
        metallic: 0.05,
        roughness: 0.65,
        ..
    };
    const STONE: Material<'static> = Material {
        name: "stone.chimney",
        base_colour: [0.42, 0.41, 0.39, 1.0],
        metallic: 0.0,
        roughness: 0.88,
        ..
    };
    let materials = [WOOD, SLATE, STONE];

    let asset = ok("build game asset", build_game_asset(
        model.graph_ref(),
        model.parts(),
        GameAssetOpts {
            alloc: heap(),
            scratch: heap(),
            preset: AssetPreset::Environment,
            total_budget: Some(TriangleBudget(6_000)),
            materials: &materials,
            lods: Some(ExportLodOpts { ratio: 0.5, fewest_triangles: 64, .. }),
            colliders: Some(ColliderMode::ConvexHull),
            ..
        },
        None,
    ));

    let report = &asset.get().report;
    assert!(report.budget_passed, "budget must pass:\n{}", Shown(report));
    assert!(asset.triangles() <= 6_000, "total {} exceeded 6000", asset.triangles());
    assert!(report.parts[1].written_triangles <= 1_500, "roof exceeded explicit 1500 cap");
    // Open-ended rectangular tube (top & bottom open) with 3 side cutouts (2 windows + door)
    // has 5 openings connecting inside to outside, so its exact topological genus is 5 - 1 = 4!
    assert_eq!(report.parts[0].holes, Some(4), "walls must preserve all openings (genus 4):\n{}", Shown(report));
    assert_eq!(report.parts[2].holes, Some(1), "chimney must preserve its flue hole:\n{}", Shown(report));
    assert!(report.fidelity_passed, "fidelity checks must pass:\n{}", Shown(report));

    // The first part's LOD and hull meshes precede the roof in the paired GLB.
    let walls = &report.parts[0];
    assert_eq!(walls.collider_hulls, 1);
    let roof_index = 1 + walls.lod_count + walls.collider_hulls;
    let prefab = ok("prefab", asset.export_flecs_prefab(&materials, &[], blaze_cad_out::FlecsOpts {
        prefab_name: "Cabin", asset_uri: "cabin.glb", alloc: heap(), scratch: heap(), ..
    }));
    let roof_ref: FixedString<64> = test_text(format_args!("node: \"roof\", mesh_index: {roof_index} }}"));
    assert!(ok("UTF-8", core::str::from_utf8(prefab.get().as_slice())).contains(roof_ref.as_str()));

    let report_text: FixedString<8192> = test_text(format_args!("{}", Shown(report)));
    assert!(report_text.contains("walls") && report_text.contains("roof") && report_text.contains("chimney"));
    assert!(report_text.contains("TOTAL (3 parts)"));
    assert!(report_text.contains("fidelity=PASS"));

    // Preview using the ACTUAL exported meshes (materials + wireframe overlay).
    let view = View {
        eye: mm3(4800.0, -5600.0, 3600.0),
        target: mm3(0.0, 0.0, 1400.0),
        projection: Projection::Perspective { fov: Angle::degrees(38.0) },
        width: 64,
        height: 48,
        ..
    };
    let preview = ok("preview exported asset", asset
        .preview(
            &materials,
            view,
            MeshPictureOpts {
                alloc: heap(),
                scratch: heap(),
                wireframe: Wireframe::Overlay { width_px: 1.0, colour: [24, 28, 34] },
                ..
            },
        ));
    assert!(preview.stats.hits > 400, "exported mesh preview must hit the cabin, got {} hits", preview.stats.hits);
    let part_col = ok("preview part colors", asset
        .preview_part_colors(view, MeshPictureOpts { alloc: heap(), scratch: heap(), .. }));
    assert_ne!(preview.pixels(), part_col.pixels(), "material+wireframe preview must differ from part-color preview");
}

#[test]
fn per_feature_fidelity_targets_preserve_geometry_report_and_highlight_misses() {
    use blaze_math::{Aabb3, Vec3};

    let mut model = Model::new(ModelOpts { alloc: heap(), .. });

    // Panel with a keyhole through-slot + 45-degree French cleat rail.
    let plate = ok("plate", model.graph().cuboid(BoxOpts { size: mm3(300.0, 18.0, 360.0), .. }));
    let bore = ok("bore", model.graph().cylinder(CylinderOpts { radius: Length::mm(7.0), height: Length::mm(30.0), .. }));
    let bore = ok("place bore", model
        .graph()
        .place(
            bore,
            Placement::shift(Length::mm(0.0), Length::ZERO, Length::mm(80.0))
                .then_after(&Placement::rotation(Axis::X, Angle::degrees(90.0))),
        ));
    let slot = ok("slot", model.graph().cuboid(BoxOpts { size: mm3(7.0, 30.0, 18.0), .. }));
    let slot = ok("place slot", model
        .graph()
        .place(slot, Placement::shift(Length::ZERO, Length::ZERO, Length::mm(90.0))));
    let keyhole = ok("keyhole", model.graph().union(bore, slot));
    let panel = ok("panel", model.graph().difference(plate, keyhole));
    let (panel_id, _) = ok("add panel", model.add(PartOpts { solid: panel, name: "panel" }));

    let cleat_raw = ok("cleat raw", model.graph().cuboid(BoxOpts { size: mm3(240.0, 20.0, 56.0), .. }));
    let cutter = ok("cutter", model.graph().cuboid(BoxOpts { size: mm3(260.0, 40.0, 80.0), .. }));
    let cutter = ok("place cutter", model
        .graph()
        .place(
            cutter,
            Placement::shift(Length::ZERO, Length::mm(14.0), Length::mm(32.0))
                .then_after(&Placement::rotation(Axis::X, Angle::degrees(45.0))),
        ));
    let cleat = ok("cleat", model.graph().difference(cleat_raw, cutter));
    let cleat = ok("place cleat", model
        .graph()
        .place(cleat, Placement::shift(Length::ZERO, Length::mm(20.0), Length::mm(-60.0))));
    let (cleat_id, _) = ok("add cleat", model.add(PartOpts { solid: cleat, name: "cleat" }));

    let kh_region = FeatureRegion::Box(Aabb3::new(Vec3::new(-0.012, -0.012, 0.068), Vec3::new(0.012, 0.012, 0.105)));
    let mating_region = FeatureRegion::Box(Aabb3::new(Vec3::new(-0.122, -0.012, 0.006), Vec3::new(0.122, 0.012, 0.030)));

    ok("mark keyhole", model
        .mark_feature(
            panel_id,
            FeatureTarget::new(FeatureTargetOpts {
                name: "keyhole_top",
                kind: FeatureKind::Keyhole,
                region: kh_region,
                max_error: Some(Length::mm(0.6)),
                max_normal_error: Some(Angle::degrees(22.0)),
                min_feature: Some(Length::mm(3.5)),
                protect: FeatureProtect::Pinned,
            }),
        ));
    ok("mark mating", model
        .mark_feature(
            cleat_id,
            FeatureTarget::new(FeatureTargetOpts {
                name: "mating_45",
                kind: FeatureKind::MatingSurface,
                region: mating_region,
                max_error: Some(Length::mm(0.5)),
                max_normal_error: Some(Angle::degrees(12.0)),
                protect: FeatureProtect::Pinned,
                ..
            }),
        ));

    // 1) Normal build: keyhole preserved (genus 1), 45-degree cleat passes with zero false normal
    // errors, both marked features pass, and missed_highlights is empty.
    let asset = ok("build protected asset", build_game_asset(
        model.graph_ref(),
        model.parts(),
        GameAssetOpts {
            alloc: heap(),
            scratch: heap(),
            preset: AssetPreset::GameProp,
            total_budget: Some(TriangleBudget(4_000)),
            features: model.features(),
            ..
        },
        None,
    ));
    let data = asset.get();
    let text: FixedString<8192> = test_text(format_args!("{}", Shown(&data.report)));
    assert!(data.report.budget_passed, "budget must pass:\n{text}");
    assert!(data.report.fidelity_passed, "fidelity must pass:\n{text}");
    assert_eq!(data.report.parts[0].holes, Some(1), "keyhole genus must stay 1:\n{text}");
    assert_eq!(data.report.features.len(), 2, "expected 2 feature reports:\n{text}");
    assert!(data.missed_highlights.is_empty(), "passing asset must have 0 missed highlights");
    assert_eq!(data.all_highlights.len(), 2, "all_highlights should include both passing outlines");
    assert!(text.contains("FEATURES") && text.contains("keyhole_top") && text.contains("mating_45"));

    // 2) Intentionally over-tight/starved target misses tolerance and auto-highlights in preview!
    let strict = [PartFeature::new(
        "panel",
        FeatureTarget::new(FeatureTargetOpts {
            name: "keyhole_impossible",
            kind: FeatureKind::Keyhole,
            region: kh_region,
            max_error: Some(Length::mm(0.01)),
            max_normal_error: Some(Angle::degrees(1.0)),
            protect: FeatureProtect::Critical,
            ..
        }),
    )];
    let missed = ok("build missed asset", build_game_asset(
        model.graph_ref(),
        model.parts(),
        GameAssetOpts {
            alloc: heap(),
            scratch: heap(),
            preset: AssetPreset::Environment,
            total_budget: Some(TriangleBudget(140)),
            features: &strict,
            ..
        },
        None,
    ));
    assert!(!missed.get().report.fidelity_passed, "impossible target must fail fidelity");
    assert_eq!(missed.get().missed_highlights.len(), 1, "missed feature must populate missed_highlights");

    let view = View {
        eye: mm3(0.0, -420.0, 80.0),
        target: mm3(0.0, 0.0, 80.0),
        projection: Projection::Orthographic { height: Length::mm(120.0) },
        width: 48,
        height: 48,
        ..
    };
    let auto_pic = ok("auto highlighted preview", missed
        .preview(STEEL_ONLY, view, MeshPictureOpts { alloc: heap(), scratch: heap(), .. }));
    let plain_pic = ok("plain mesh preview", picture_mesh(
        missed.get().parts[0].mesh.view(),
        STEEL_ONLY,
        view,
        MeshPictureOpts { alloc: heap(), scratch: heap(), .. },
    ));
    assert_ne!(
        auto_pic.pixels(),
        plain_pic.pixels(),
        "auto-highlighted export preview must visibly highlight the missed feature"
    );
}

fn publish_validation_case(tape: &Tape, plant: impl Planted<PublishPlant> + Copy) -> Result<(), Broken<CadBroken>> {
    use blaze_math::{Aabb3, Vec3};

    let side = i64_f64(tape.int_in(40..=60i64, "box side mm"));
    let mut model = Model::new(ModelOpts { alloc: heap(), .. });
    let cube = model
        .graph()
        .cuboid(BoxOpts { size: mm3(side, side, side), round: Length::mm(5.0), .. })
        .map_err(harness)?;
    model.add(PartOpts { solid: cube, name: "bracket" }).map_err(harness)?;

    let region = FeatureRegion::Box(Aabb3::new(Vec3::new(-0.015, -0.015, -0.015), Vec3::new(0.015, 0.015, 0.015)));

    // 1) Misspelled part name on a pinned feature target MUST be a hard error!
    let typo_feats = [PartFeature::new(
        "brackte",
        FeatureTarget::new(FeatureTargetOpts {
            name: "mount_pad",
            kind: FeatureKind::MatingSurface,
            region,
            protect: FeatureProtect::Pinned,
            ..
        }),
    )];
    let typo_res = build_game_asset_planted(
        model.graph_ref(),
        model.parts(),
        GameAssetOpts { alloc: heap(), scratch: heap(), features: &typo_feats, .. },
        None,
        plant,
    );
    if !matches!(typo_res, Err(ModelError::UnknownFeaturePart { .. })) {
        return Err(Broken::Oracle(CadBroken::UnknownPartResult {
            got: typo_res.map(|a| a.get().report.checked_features),
        }));
    }

    // 2) Partial feature coverage (`fidelity: None` with a requested feature target) MUST block publish!
    let valid_feat = [PartFeature::new(
        "bracket",
        FeatureTarget::new(FeatureTargetOpts {
            name: "bevel_edge",
            kind: FeatureKind::Bevel,
            region: FeatureRegion::Box(Aabb3::new(
                Vec3::new(-side / 2000.0, -side / 2000.0, side / 2000.0 - 0.01),
                Vec3::new(side / 2000.0, side / 2000.0, side / 2000.0 + 0.005),
            )),
            protect: FeatureProtect::Critical,
            ..
        }),
    )];
    let unchecked = build_game_asset(
        model.graph_ref(),
        model.parts(),
        GameAssetOpts { alloc: heap(), scratch: heap(), fidelity: None, features: &valid_feat, .. },
        None,
    )
    .map_err(harness)?;
    let partial_res = unchecked.get().report.check_publish_planted(
        PublishCheckOpts { require_fidelity: false, require_all_features: true, .. },
        plant,
    );
    if !matches!(partial_res, Err(PublishFailure::FeatureTargetMismatch { requested: 1, checked: 0, passed: 0 })) {
        return Err(Broken::Oracle(CadBroken::PublishWrong {
            what: "partial features",
            got: partial_res,
        }));
    }

    // 3) Failed requested feature target MUST block publish!
    let impossible = [PartFeature::new(
        "bracket",
        FeatureTarget::new(FeatureTargetOpts {
            name: "impossible_bevel",
            kind: FeatureKind::Bevel,
            region: FeatureRegion::Box(Aabb3::new(
                Vec3::new(-side / 2000.0, -side / 2000.0, side / 2000.0 - 0.01),
                Vec3::new(side / 2000.0, side / 2000.0, side / 2000.0 + 0.005),
            )),
            max_error: Some(Length::mm(0.001)),
            max_normal_error: Some(Angle::degrees(0.5)),
            protect: FeatureProtect::Critical,
            ..
        }),
    )];
    let failed_asset = build_game_asset(
        model.graph_ref(),
        model.parts(),
        GameAssetOpts {
            alloc: heap(),
            scratch: heap(),
            preset: AssetPreset::Environment,
            total_budget: Some(TriangleBudget(48)),
            features: &impossible,
            ..
        },
        None,
    )
    .map_err(harness)?;
    let fail_res = failed_asset.get().report
        .check_publish_planted(PublishCheckOpts { require_budget: false, require_all_features: true, .. }, plant);
    if !matches!(fail_res, Err(PublishFailure::FeatureFailed { .. })) {
        return Err(Broken::Oracle(CadBroken::PublishWrong {
            what: "failed feature",
            got: fail_res,
        }));
    }

    // 4) Over-budget part MUST block publish!
    let mut over_model = Model::new(ModelOpts { alloc: heap(), .. });
    let s2 = over_model
        .graph()
        .cuboid(BoxOpts { size: mm3(side, side, side), round: Length::mm(5.0), .. })
        .map_err(harness)?;
    let (id2, _) = over_model.add(PartOpts { solid: s2, name: "bracket" }).map_err(harness)?;
    over_model
        .set_budget(
            id2,
            PartBudget::Detailed {
                max_triangles: Some(TriangleBudget(4)),
                tolerance: None,
                min_feature: None,
                max_error: Some(Length::mm(0.5)),
                weight: 1.0,
            },
        )
        .map_err(harness)?;
    let over_asset = build_game_asset(
        over_model.graph_ref(),
        over_model.parts(),
        GameAssetOpts { alloc: heap(), scratch: heap(), .. },
        None,
    )
    .map_err(harness)?;
    let over_res = over_asset.get().report
        .check_publish_planted(PublishCheckOpts { require_fidelity: false, require_all_features: false, .. }, plant);
    if !matches!(over_res, Err(PublishFailure::BudgetExceeded { .. })) {
        return Err(Broken::Oracle(CadBroken::PublishWrong {
            what: "over budget",
            got: over_res,
        }));
    }

    Ok(())
}

#[test]
fn publish_validation_plants_are_caught() {
    controls(Config::cases(3), |tape, plant: PublishPlant| publish_validation_case(tape, plant));
}

#[test]
fn strict_export_validation_and_publish_gate_enforce_all_requested_targets() {
    use blaze_math::{Aabb3, Vec3};

    let mut model = Model::new(ModelOpts { alloc: heap(), .. });
    let body = ok("body", model.graph().cuboid(BoxOpts { size: mm3(100.0, 60.0, 20.0), .. }));
    let (body_id, _) = ok("add plate", model.add(PartOpts { solid: body, name: "plate" }));

    let valid_box = FeatureRegion::Box(Aabb3::new(Vec3::new(-0.02, -0.02, -0.015), Vec3::new(0.02, 0.02, 0.015)));
    let valid_target = FeatureTarget::new(FeatureTargetOpts {
        name: "top_face",
        kind: FeatureKind::MatingSurface,
        region: valid_box,
        max_error: Some(Length::mm(0.5)),
        max_normal_error: Some(Angle::degrees(10.0)),
        protect: FeatureProtect::Pinned,
        ..
    });

    // 1) Unknown / misspelled part name is a hard error naming both part and feature.
    let misspelled = [
        PartFeature::new("plate", valid_target),
        PartFeature::new(
            "pltae",
            FeatureTarget::new(FeatureTargetOpts {
                name: "pinned_hole",
                kind: FeatureKind::Keyhole,
                region: valid_box,
                protect: FeatureProtect::Pinned,
                ..
            }),
        ),
    ];
    let err = failure("misspelled part name must fail", build_game_asset(
        model.graph_ref(),
        model.parts(),
        GameAssetOpts { alloc: heap(), scratch: heap(), features: &misspelled, .. },
        None,
    ));
    assert_eq!(err, ModelError::UnknownFeaturePart { part: Name::new("pltae"), feature: Name::new("pinned_hole") });

    // 2) Duplicate feature name on the same part is a hard error (both on Model and build_game_asset).
    ok("first mark", model.mark_feature(body_id, valid_target));
    let dup_err = failure("duplicate feature name must fail", model.mark_feature(body_id, valid_target));
    assert_eq!(dup_err, ModelError::DuplicateFeatureName { part: Name::new("plate"), feature: Name::new("top_face") });

    // 3) Invalid region (zero radius / inverted box) is refused upfront.
    let bad_region = FeatureTarget::new(FeatureTargetOpts {
        name: "bad_ball",
        kind: FeatureKind::Keyhole,
        region: FeatureRegion::Ball { center: Vec3::ZERO, radius: Length::ZERO },
        ..
    });
    assert!(matches!(
        model.mark_feature(body_id, bad_region),
        Err(ModelError::InvalidFeatureTarget { .. })
    ));

    // 4) Passing asset with all requested targets mints a PublishProof and exposes publish_glb.
    let (asset, proof) = ok("all targets pass publish gate", publish_game_asset(
        model.graph_ref(),
        model.parts(),
        GameAssetOpts {
            alloc: heap(),
            scratch: heap(),
            preset: AssetPreset::HeroAsset,
            features: model.features(),
            ..
        },
        PublishCheckOpts { require_non_empty_features: true, .. },
        None,
    ));
    assert_eq!(proof.parts(), 1);
    assert_eq!(proof.requested_features(), 1);
    assert_eq!(proof.passed_features(), 1);
    assert_eq!(asset.publish_glb(proof).len(), asset.get().glb.len());
    let rep_text: FixedString<8192> = test_text(format_args!("{}", Shown(&asset.get().report)));
    assert!(rep_text.contains("features=1/1"), "report must show passed/requested features:\n{rep_text}");

    // 5) `require_non_empty_features` blocks publishing when no targets were declared.
    let bare = ok("bare build", build_game_asset(
        model.graph_ref(),
        model.parts(),
        GameAssetOpts { alloc: heap(), scratch: heap(), .. },
        None,
    ));
    assert_eq!(
        bare.check_publish(PublishCheckOpts { require_non_empty_features: true, .. }),
        Err(PublishFailure::NoFeaturesDeclared)
    );
}

#[test]
fn feature_spec_derives_physical_mesh_budgets() {
    use blaze_math::{Aabb3, Vec3};

    let region = FeatureRegion::Box(Aabb3::new(Vec3::new(-0.02, -0.01, -0.01), Vec3::new(0.02, 0.01, 0.01)));
    let groove = FeatureTarget::from_spec("g", region, FeatureSpec::Groove { width: Length::mm(1.8), depth: Length::mm(1.2) });
    let bevel = FeatureTarget::from_spec("b", region, FeatureSpec::Bevel { radius: Length::mm(3.0) });
    let seam = FeatureTarget::from_spec("s", region, FeatureSpec::PanelSeam { gap: Length::mm(1.0), depth: Length::mm(2.5) });
    let stencil = FeatureTarget::from_spec("st", region, FeatureSpec::Stencil { stroke_width: Length::mm(2.0) });
    let slot = FeatureTarget::from_spec("sl", region, FeatureSpec::Slot { width: Length::mm(2.4) });

    assert!(some("min_feature", groove.min_feature) <= Length::mm(0.65));
    assert!(some("max_error", bevel.max_error) <= Length::mm(0.12));
    assert_eq!(seam.protect, FeatureProtect::Pinned);
    assert!(some("min_feature", seam.min_feature) <= Length::mm(0.45));
    assert!(some("min_feature", stencil.min_feature) <= Length::mm(1.05));
    assert_eq!(slot.kind, FeatureKind::Keyhole);
}

#[test]
fn camera_fidelity_checks_silhouette_seams_decals_and_catches_plants() {
    use blaze_cad_field::compile;
    use blaze_cad_mesh::{MeshOpts, mesh};
    use blaze_cad_picture::{Projection, View};
    use blaze_math::{Aabb3, Vec3};

    let mut model = Model::new(ModelOpts { alloc: heap(), .. });
    let cyl = ok("cyl", model
        .graph()
        .cylinder(CylinderOpts { radius: Length::mm(40.0), height: Length::mm(80.0), .. }));
    let (_, part) = ok("add", model.add(PartOpts { solid: cyl, name: "cell" }));
    let tape = ok("tape", compile(model.graph_ref(), part.solid.id(), blaze_cad_field::CompileOpts { alloc: heap(), .. }));

    // Deliberately coarse mesh so silhouette visibly shifts at close range.
    let coarse = ok("coarse", mesh(&tape, MeshOpts { alloc: heap(), scratch: heap(), tolerance: Length::mm(3.5), .. }));
    let view = View {
        eye: [Length::ZERO, Length::mm(-220.0), Length::ZERO],
        target: [Length::ZERO; 3],
        projection: Projection::Perspective { fov: Angle::degrees(38.0) },
        width: 480,
        height: 480,
        ..
    };
    let cams = [NamedCamera::new("inspect", view)];
    let tiny_seam = [SeamSpec::new(
        "micro_seam",
        FeatureRegion::Box(Aabb3::new(Vec3::new(-0.002, -0.042, -0.002), Vec3::new(0.002, -0.038, 0.002))),
        Length::mm(0.05),
        Length::mm(0.2),
    )];
    let tiny_decal = [DecalSpec::new(
        "micro_07",
        Vec3::new(0.0, -0.040, 0.0),
        Vec3::new(0.0, -1.0, 0.0),
        Length::mm(0.10),
        Some(100.0),
    )];
    let opts = CameraFidelityOpts {
        cameras: &cams,
        seams: &tiny_seam,
        decals: &tiny_decal,
        max_silhouette_shift_px: 0.5,
        min_seam_px: 1.0,
        min_decal_stroke_px: 1.5,
        min_decal_texel_ratio: 0.75,
        alloc: heap(),
        scratch: heap(),
    };

    let clean = ok("clean check", check_camera_fidelity(&tape, &part.placement, &[coarse.mesh.view()], opts));
    assert!(!clean.passed, "coarse mesh with sub-pixel seam/decal must fail camera fidelity");
    assert!(!clean.rows().silhouette_issues.is_empty(), "must flag silhouette shift");
    assert!(clean.rows().seam_checks.iter().any(|s| !s.visible), "must flag disappearing seam");
    assert!(clean.rows().decal_checks.iter().any(|d| !d.legible), "must flag illegible decal");
    let shown: FixedString<8192> = test_text(format_args!("{}", Shown(&clean)));
    assert!(shown.contains("inspect"), "Shown report must name camera:\n{shown}");

    // Planted bug controls: each plant hides its own defect class.
    let p_sil = ok("plant sil", check_camera_fidelity_planted(
        &tape,
        &part.placement,
        &[coarse.mesh.view()],
        opts,
        CameraFidelityPlant::IgnoreSilhouetteShift,
    ));
    assert!(p_sil.rows().silhouette_issues.is_empty(), "IgnoreSilhouetteShift must drop silhouette issues");

    let p_seam = ok("plant seam", check_camera_fidelity_planted(
        &tape,
        &part.placement,
        &[coarse.mesh.view()],
        opts,
        CameraFidelityPlant::IgnoreSeamLoss,
    ));
    assert!(p_seam.rows().seam_checks.iter().all(|s| s.visible), "IgnoreSeamLoss must falsely mark seams visible");

    let p_decal = ok("plant decal", check_camera_fidelity_planted(
        &tape,
        &part.placement,
        &[coarse.mesh.view()],
        opts,
        CameraFidelityPlant::IgnoreDecalBreakup,
    ));
    assert!(p_decal.rows().decal_checks.iter().all(|d| d.legible), "IgnoreDecalBreakup must falsely mark decals legible");
}

#[test]
fn atlas_composites_decals_as_straight_alpha_and_preserves_linear_channels() {
    let mesh = ok("triangle", blaze_cad_mesh::MeshView::new(blaze_cad_mesh::Columns {
        positions: &[[0.0; 3], [0.01, 0.0, 0.0], [0.0, 0.01, 0.0]],
        normals: &[[0.0, 0.0, 1.0]; 3],
        tangents: &[[1.0, 0.0, 0.0, 1.0]; 3],
        uvs: &[[0.0, 0.0], [1.0, 0.0], [0.0, 1.0]],
        triangles: &[[0, 1, 2]],
        roles: &[MaterialRole(0)],
        parts: &[blaze_cad_mesh::PartId(0)],
        colours: &[],
        creases: &[],
    }));
    let decal = Decal::new(DecalOpts {
        name: "ink",
        frame: AttachmentFrame::from_surface_point(
            Name::new("plane"), Vec3::ZERO, Vec3::new(0.0, 0.0, 1.0), Vec3::new(0.0, 1.0, 0.0), 0.0, 0.0,
        ),
        shape: DecalShape::Circle { radius: Length::mm(20.0) },
        material: DecalMaterial { base_colour: [1.0, 0.0, 0.0, 0.5], roughness: 0.0, metallic: 1.0, relief: None },
        ..
    });
    let clear = Material { base_colour: [0.0, 0.0, 1.0, 0.0], ..STEEL };
    let opts = BakeOpts { size: 4, gutter_px: 0, alloc: heap(), scratch: heap(), .. };
    let maps = ok("baked", bake_surface_maps(&mesh, &[clear], None, &[decal], &[], opts));
    assert_eq!(&maps.base_colour.get().rgba[..4], &[255, 0, 0, 128]);
    assert_eq!(&maps.metallic_roughness.get().rgba[..4], &[255, 0, 255, 255]);
    let bad = Material { metallic: f64::NAN, ..clear };
    assert!(matches!(bake_surface_maps(&mesh, &[bad], None, &[], &[], opts), Err(ModelError::Argument { .. })));
}

#[test]
fn power_cell_milestone_curvature_edit_keeps_cover_decal_and_highlights_aligned() {
    use blaze_cad_field::{
        EdgeSelect, GuideRail, GuidedLoftOpts, GuidedStation, LoftContinuity, Profile, ProfileOpts, RadiusProfile, RailPoint,
        Scratch, SweepCrossSection, VariableBlendOpts, compile, eval_point,
    };
    use blaze_cad_out::{GlbReadOpts, Material, Up, read_glb};
    use blaze_cad_picture::StripLight;
    use blaze_math::Vec3;

    const MATS: [Material<'static>; 3] = [
        Material {
            name: "ceramic",
            base_colour: [0.76, 0.75, 0.71, 0.75],
            metallic: 0.0,
            roughness: 0.45,
            ..
        },
        Material {
            name: "graphite",
            base_colour: [0.16, 0.17, 0.19, 1.0],
            metallic: 0.15,
            roughness: 0.68,
            ..
        },
        Material {
            name: "titanium",
            base_colour: [0.64, 0.67, 0.71, 1.0],
            metallic: 0.90,
            roughness: 0.25,
            ..
        },
    ];

    let build_rev = |flare_mm: f64| {
        let mut model = Model::new(ModelOpts { alloc: heap(), .. });
        let prof = ok("prof", model
            .graph()
            .profile(ProfileOpts {
                profile: Profile::RoundedRect { width: Length::mm(64.0), height: Length::mm(40.0), radius: Length::mm(10.0) },
                name: None,
            }));
        let stations = [
            GuidedStation { z: Length::mm(-60.0), profile: prof, .. },
            GuidedStation { z: Length::mm(0.0), profile: prof, .. },
            GuidedStation { z: Length::mm(60.0), profile: prof, .. },
        ];
        let side_pts = [
            RailPoint { z: Length::mm(-60.0), value: Length::mm(29.0), tangent: Some(0.05) },
            RailPoint { z: Length::mm(15.0), value: Length::mm(32.0 + flare_mm * 0.6), tangent: None },
            RailPoint { z: Length::mm(60.0), value: Length::mm(26.0), tangent: Some(-0.18) },
        ];
        let ridge_pts = [
            RailPoint { z: Length::mm(-60.0), value: Length::mm(18.0), tangent: Some(0.05) },
            RailPoint { z: Length::mm(15.0), value: Length::mm(20.0 + flare_mm), tangent: None },
            RailPoint { z: Length::mm(60.0), value: Length::mm(16.0), tangent: Some(-0.16) },
        ];
        let shell = ok("loft", model
            .graph()
            .guided_loft(GuidedLoftOpts {
                stations: &stations,
                side_rail: Some(GuideRail { points: &side_pts }),
                ridge_rail: Some(GuideRail { points: &ridge_pts }),
                continuity: LoftContinuity::CurvatureC2,
                cap_round: Length::mm(4.0),
                ..
            }));

        // Selective variable-radius notch on upper +X edge.
        let notch = ok("notch", model.graph().cuboid(BoxOpts { size: mm3(16.0, 22.0, 28.0), .. }));
        let notch = ok("place notch", model
            .graph()
            .place(notch, Placement::shift(Length::mm(34.0 + flare_mm * 0.4), Length::ZERO, Length::mm(16.0))));
        let shell = ok("var round diff", model
            .graph()
            .variable_round_difference(
                shell,
                notch,
                VariableBlendOpts {
                    profile: RadiusProfile::Linear {
                        from: mm3(24.0, 0.0, 2.0),
                        to: mm3(24.0, 0.0, 30.0),
                        r0: Length::mm(1.5),
                        r1: Length::mm(4.5),
                    },
                    select: EdgeSelect::Box { lo: mm3(14.0, -24.0, -4.0), hi: mm3(52.0, 24.0, 42.0), fade: Length::mm(3.0) },
                    ..
                },
            ));

        let shell_tape = ok("tape", compile(model.graph_ref(), shell.id(), blaze_cad_field::CompileOpts { alloc: heap(), .. }));
        let mut sc = Scratch::new(heap());

        let outer_reg = SurfaceRegion::new(SurfaceRegionOpts {
            name: "cell.outer_face",
            selector: RegionSelector::Extremal { dir: [0.0, -1.0, 0.0], at_frac: [0.5, 0.0, 0.38] },
            ..
        });
        let shoulder_reg = SurfaceRegion::new(SurfaceRegionOpts {
            name: "cell.shoulder",
            selector: RegionSelector::Extremal { dir: [0.0, -1.0, 0.0], at_frac: [0.5, 0.0, 0.72] },
            ..
        });
        let outer_frame = ok("outer frame", resolve_region(&shell_tape, &outer_reg, heap()));
        let shoulder_frame = ok("shoulder frame", resolve_region(&shell_tape, &shoulder_reg, heap()));
        assert!(ok("field sample", eval_point(&shell_tape, outer_frame.origin, &mut sc)).abs() < 1e-4);
        assert!(ok("field sample", eval_point(&shell_tape, shoulder_frame.origin, &mut sc)).abs() < 1e-4);

        let derived = ok("derive panel", derive_panel(
            model.graph(),
            shell,
            &outer_frame,
            PanelOpts {
                outline: Profile::RoundedRect { width: Length::mm(34.0), height: Length::mm(28.0), radius: Length::mm(4.0) },
                gap: Length::mm(1.5),
                cover_thickness: Length::mm(3.0),
                pocket_depth: Length::mm(5.0),
                lip_width: Length::mm(2.0),
                lip_thickness: Length::mm(2.0),
                name: "bay",
                ..
            },
        ));

        // Compound surface curve + tapered groove.
        let cpts = [
            Curve2dPoint { u: Length::mm(-18.0), v: Length::mm(20.0), width: Length::mm(2.4), depth: Length::mm(1.5) },
            Curve2dPoint { u: Length::ZERO, v: Length::mm(23.0), width: Length::mm(2.8), depth: Length::mm(1.8) },
            Curve2dPoint { u: Length::mm(18.0), v: Length::mm(20.0), width: Length::mm(2.4), depth: Length::mm(1.5) },
        ];
        let curve = ok("curve", project_curve_to_surface(&shell_tape, &outer_frame, &cpts, ProjectCurveOpts {
            samples_per_segment: 3,
            alloc: heap(),
            scratch: heap(),
            ..
        }));
        let groove = ok("sweep", sweep_on_surface(
            model.graph(),
            &curve,
            SurfaceSweepOpts {
                section: SweepCrossSection::Channel,
                taper_start: Length::mm(5.0),
                taper_end: Length::mm(5.0),
                name: "groove",
                scratch: heap(),
                ..
            },
        ));
        let host = ok("cut groove", model.graph().difference(derived.host_with_pocket, groove.solid));

        // Bounded grip pattern on the -X face.
        let grip_reg = SurfaceRegion::new(SurfaceRegionOpts {
            name: "cell.grip",
            selector: RegionSelector::Extremal { dir: [-1.0, 0.0, 0.0], at_frac: [0.0, 0.5, 0.45] },
            ..
        });
        let grip_frame = ok("grip frame", resolve_region(&shell_tape, &grip_reg, heap()));
        let poly = [
            [Length::mm(-8.0), Length::mm(-16.0)],
            [Length::mm(8.0), Length::mm(-16.0)],
            [Length::mm(6.0), Length::mm(16.0)],
            [Length::mm(-6.0), Length::mm(16.0)],
        ];
        let pat = ok("pattern", fill_region_pattern(
            model.graph(),
            shell,
            &shell_tape,
            &grip_frame,
            PatternOpts {
                boundary: Profile::Polygon { points: &poly },
                border: Length::mm(1.5),
                pattern: SurfacePattern::Ribs {
                    pitch: Length::mm(6.0),
                    width: Length::mm(2.0),
                    depth: Length::mm(1.2),
                    angle: Angle::ZERO,
                },
                trim: TrimMode::Clip,
                raised: true,
                name: "grip",
                scratch: heap(),
                ..
            },
        ));
        assert!(pat.element_count >= 2);
        let host = ok("add grip", model.graph().union(host, pat.solid));

        let (hid, _) = ok("add host", model.add(PartOpts { solid: host, name: "housing" }));
        ok("hmat", model.set_material(hid, MaterialRole(0)));
        let (cid, _) = ok("add cover", model.add(PartOpts { solid: derived.flush_cover, name: "cover" }));
        ok("cmat", model.set_material(cid, MaterialRole(2)));

        // Cover must fit cleanly inside derived pocket with zero interference!
        let clear = ok("clearance", model
            .no_interference(InterferenceOpts { clearance: Length::mm(0.2), scratch: heap(), .. }));
        assert!(clear.verdict.passed(), "derived cover interfered at flare={flare_mm}mm: {}", Shown(&clear.verdict));

        // Multi-material regions + physical finishes + surface-conforming "07" + SVG chevron decal.
        let mregs = [PartMaterialRegion::new(
            "housing",
            MaterialRegion {
                role: MaterialRole(1),
                rule: MaterialRule::RecessDepth { outer_shell: shell, min_depth: Length::mm(1.8) },
            },
        )];
        let finishes = [
            FinishAssignment {
                role: MaterialRole(0),
                finish: Some(SurfaceFinish::MoldedGrain {
                    grain_size: Length::mm(0.8),
                    depth: Length::mm(0.03),
                    roughness_variation: 0.08,
                }),
                wear: Some(EdgeWearMask {
                    substrate_colour: [0.64, 0.67, 0.71],
                    substrate_metallic: 0.85,
                    substrate_roughness: 0.30,
                    curvature_threshold: 20.0,
                    intensity: 0.5,
                    noise_scale: Length::mm(3.0),
                }),
            },
            FinishAssignment {
                role: MaterialRole(2),
                finish: Some(SurfaceFinish::BrushedMetal {
                    direction: [1.0, 0.0, 0.0],
                    pitch: Length::mm(0.5),
                    depth: Length::mm(0.025),
                    roughness_variation: 0.12,
                }),
                wear: None,
            },
        ];
        let stencil = Decal::new(DecalOpts {
            name: "stencil_07",
            frame: shoulder_frame,
            shape: DecalShape::Text {
                text: "07",
                height: Length::mm(16.0),
                stroke_width: Length::mm(2.4),
                tracking: 0.18,
            },
            material: DecalMaterial {
                base_colour: [0.88, 0.28, 0.08, 1.0],
                roughness: 0.35,
                metallic: 0.05,
                relief: Some(Length::mm(0.08)),
            },
            projection: DecalProjection::ConformalArcLength,
            clip_role: Some(MaterialRole(0)),
            ..
        });
        let svg_mark = Decal::new(DecalOpts {
            name: "svg_arrow",
            frame: outer_frame,
            shape: DecalShape::SvgPath {
                d: "M -6 -2 L 0 4 L 6 -2 Z",
                scale: Length::mm(1.0),
                filled: true,
                stroke_width: Length::mm(1.0),
            },
            material: DecalMaterial { base_colour: [0.12, 0.12, 0.14, 1.0], roughness: 0.4, metallic: 0.1, relief: None },
            ..
        });
        let decals = [PartDecal::new("housing", stencil), PartDecal::new("cover", svg_mark)];

        let asset = ok("build asset", build_game_asset(
            model.graph_ref(),
            model.parts(),
            GameAssetOpts {
                alloc: heap(),
                scratch: heap(),
                preset: AssetPreset::GameProp,
                total_budget: Some(TriangleBudget(4_500)),
                materials: &MATS,
                material_regions: &mregs,
                decals: &decals,
                finishes: &finishes,
                bake: Some(AssetBakeOpts { size: 128, gutter_px: 2, bake_cad_normals: true, normal_strength: 0.5 }),
                fidelity: None,
                ..
            },
            None,
        ));

        // Verify textured GLB contains embedded PNG textures and UVs/tangents via actual read_glb!
        let loaded = ok("read_glb", read_glb(&asset.get().glb, GlbReadOpts { up: Up::Z, limits: blaze_cad_out::Limits::SHIPPED, alloc: heap(), scratch: heap() }));
        let loaded = LinearGuard::new(loaded, |value| value.drop_with(heap()));
        assert_eq!(loaded.parts.len(), 2);
        assert!(loaded.images.len() >= 6, "both baked parts should embed 3 PNG maps each, got {}", loaded.images.len());
        let h_mesh = some("housing mesh", loaded.parts[0].mesh.as_ref());
        assert!(h_mesh.view().uvs().is_some(), "housing GLB must carry TEXCOORD_0");
        assert!(h_mesh.view().tangents().is_some(), "housing GLB must carry TANGENT");
        let h_baked = some("housing baked", asset.get().parts[0].baked.as_ref());
        let role = some("housing baked role", asset.get().parts[0].baked_role);
        // The original material and its neutral-factor atlas both require blending.
        assert_eq!(glb_json_chunk(&asset.get().glb).matches("\"alphaMode\":\"BLEND\"").count(), 2);
        let textures = loaded.materials[ok("material index", usize::try_from(role.0))].textures;
        assert_eq!(textures.normal_scale, 1.0, "XY strength is already in the PNG");
        let image = &loaded.images[ok("image index", usize::try_from(some("normal map", textures.normal)))];
        assert_eq!(image.rgba.as_slice(), h_baked.normal.get().rgba.as_slice());
        let prefab = ok("prefab", asset.export_flecs_prefab(&MATS, &[], blaze_cad_out::FlecsOpts {
            prefab_name: "Device", asset_uri: "device.glb", alloc: heap(), scratch: heap(), ..
        }));
        assert!(ok("UTF-8", core::str::from_utf8(prefab.get().as_slice())).contains("(cad.UsesMaterial, materials_Device.housing)"));
        assert!(h_baked.decal_texels > 0, "07 decal must bake onto curved housing shoulder");
        assert!(h_baked.covered_texels > 0);

        (asset, outer_frame, shoulder_frame, shell_tape.aabb())
    };

    let (rev1, outer1, sh1, b1) = build_rev(3.0);
    let (rev2, outer2, sh2, b2) = build_rev(10.0);

    // Changing the shell curvature moves the live surface frames outward cleanly!
    assert!(
        (sh2.origin.y - sh1.origin.y).abs() > 0.002,
        "shoulder frame must move with shell curvature: y1={} y2={}",
        sh1.origin.y,
        sh2.origin.y
    );
    assert!(
        (outer2.origin - outer1.origin).length() > 0.001,
        "outer_face frame must follow updated shell curvature"
    );

    // Render BOTH actual exported GLBs side-by-side from saved game cameras (Inspect + Zebra)!
    let rig = ok("rig", GameCameraRig::standard_views(&b1.union(&b2), 96, 96, heap()));
    let rig = rig.get().as_slice();
    let views = [(Some(rig[2].0), rig[2].1), (Some(rig[5].0), rig[5].1)];
    let cmp = ok("compare glb revisions", compare_glb_revisions(
        &rev1.get().glb,
        &rev2.get().glb,
        &views,
        GlbPreviewOpts {
            supersample: 1,
            strip_lights: [Some(StripLight::OVERHEAD_HORIZONTAL), None, None, None],
            alloc: heap(),
            scratch: heap(),
            ..
        },
    ));
    let views = cmp.views.get().as_slice();
    assert_eq!(views.len(), 2);
    assert!(views[0].rms_error > 0.0, "Inspect view must detect curvature change between Rev 1 and Rev 2");
    assert!(views[1].rms_error > 0.0, "Zebra view must detect curvature change between Rev 1 and Rev 2");
    assert!(!cmp.sheet_png.get().is_empty());

    // Also test selective variable-radius rounding (`round_selected_edges`) on a sharp block.
    let mut m3 = Model::new(ModelOpts { alloc: heap(), .. });
    let blk = ok("blk", m3.graph().cuboid(BoxOpts { size: mm3(40.0, 40.0, 40.0), .. }));
    let sel_rounded = ok("round_selected_edges", round_selected_edges(
        m3.graph(),
        blk,
        SelectedRoundOpts {
            profile: RadiusProfile::Constant(Length::mm(5.0)),
            select: EdgeSelect::Box { lo: mm3(10.0, 10.0, -25.0), hi: mm3(25.0, 25.0, 25.0), fade: Length::mm(3.0) },
            step: Length::mm(2.0),
            scratch: heap(),
            ..
        },
    ));
    let t_sel = ok("t_sel", compile(m3.graph_ref(), sel_rounded.id(), blaze_cad_field::CompileOpts { alloc: heap(), .. }));
    let mut sc = Scratch::new(heap());
    // Selected corner (+20, +20, 0) is rounded inward (outside solid, f > 0).
    assert!(ok("field sample", eval_point(&t_sel, Vec3::new(0.020, 0.020, 0.0), &mut sc)) > 0.0005);
    // Unselected opposite corner (-20, -20, 0) stays sharp (f ≈ 0)!
    assert!(ok("field sample", eval_point(&t_sel, Vec3::new(-0.020, -0.020, 0.0), &mut sc)).abs() < 1e-4);
}

#[test]
fn game_asset_pbr_cc0_sdf_bake_flecs_v42_and_pbr_preview_end_to_end() {
    use blaze_cad_out::{
        Anisotropy, FlecsOpts, ImageData, ImageId, Material, NormalTexture, OcclusionTexture, PbrTextures, TextureImage,
        TextureRef, Transmission, Up,
    };
    use blaze_cad_picture::{MaterialLook, PbrOpts, Projection, View};
    use blaze_pbr::{ProceduralKind, SmartMaterial, synthesize_cc0_pack};

    let alloc = heap();
    let mut model = Model::new(ModelOpts { alloc, .. });
    let (hull, canopy) = {
        let g = model.graph();
        let body = ok("body", g.cuboid(BoxOpts { size: mm3(320.0, 180.0, 110.0), round: Length::mm(14.0), .. }));
        let groove = ok("groove", g.cuboid(BoxOpts { size: mm3(160.0, 90.0, 60.0), round: Length::mm(8.0), .. }));
        let groove = ok("place groove", g.place(groove, Placement::shift(Length::mm(30.0), Length::ZERO, Length::mm(55.0))));
        let hull = ok("carve", g.difference(body, groove));
        let glass = ok("glass", g.cuboid(BoxOpts { size: mm3(130.0, 76.0, 48.0), round: Length::mm(10.0), .. }));
        let glass = ok("place glass", g.place(glass, Placement::shift(Length::mm(30.0), Length::ZERO, Length::mm(60.0))));
        (hull, glass)
    };
    let (hull_id, _) = ok("add hull", model.add(PartOpts { solid: hull, name: "hull" }));
    ok("mat hull", model.set_material(hull_id, MaterialRole(0)));
    let (canopy_id, _) = ok("add canopy", model.add(PartOpts { solid: canopy, name: "canopy" }));
    ok("mat canopy", model.set_material(canopy_id, MaterialRole(1)));
    ok("parent", model.set_parent(canopy_id, Some(hull_id)));

    let asm_tape = ok("assembly tape", model.assembly_tape(alloc));
    let pack = ok("synth cc0", synthesize_cc0_pack(
        ProceduralKind::HullPlating { base_rgb: [0.32, 0.40, 0.48], metallic: 0.72, roughness: 0.34, panels: 2 },
        64,
        alloc,
        alloc,
    ));

    let images = [
        TextureImage { name: "hull_albedo", data: ImageData::Rgba8 { width: 64, height: 64, pixels: pack.textures().albedo.pixels.as_slice() } },
        TextureImage { name: "hull_normal", data: ImageData::Rgba8 { width: 64, height: 64, pixels: pack.textures().normal.pixels.as_slice() } },
        TextureImage { name: "hull_orm", data: ImageData::Rgba8 { width: 64, height: 64, pixels: pack.textures().orm.pixels.as_slice() } },
    ];
    let materials = [
        Material {
            name: "hull.titanium",
            base_colour: [1.0, 1.0, 1.0, 1.0],
            metallic: 1.0,
            roughness: 1.0,
            anisotropy: Some(Anisotropy { strength: 0.55, rotation: 0.0 }),
            pbr_textures: PbrTextures {
                base_colour: Some(TextureRef { image: ImageId(0), .. }),
                normal: Some(NormalTexture { image: ImageId(1), scale: 1.0, .. }),
                metallic_roughness: Some(TextureRef { image: ImageId(2), .. }),
                occlusion: Some(OcclusionTexture { image: ImageId(2), strength: 0.9, .. }),
                ..PbrTextures::NONE
            },
            cc0_pack: Some("cc0://blaze/TestHull_64"),
            ..
        },
        Material {
            name: "canopy.glass",
            base_colour: [0.35, 0.65, 0.80, 1.0],
            metallic: 0.0,
            roughness: 0.06,
            transmission: Some(Transmission { factor: 0.80, ior: 1.52, thickness: 0.015, .. }),
            ..
        },
    ];
    let sockets = [
        PartSocket::new("hull", "thruster.main", Placement::shift(Length::mm(-160.0), Length::ZERO, Length::ZERO)),
    ];

    let asset = ok("build pbr game asset", build_game_asset(
        model.graph_ref(),
        model.parts(),
        GameAssetOpts {
            alloc,
            scratch: alloc,
            preset: AssetPreset::GameProp,
            total_budget: Some(TriangleBudget(4_000)),
            materials: &materials,
            images: &images,
            sockets: &sockets,
            pbr_mesh: Some(PbrMeshOpts::DEFAULT),
            assembly_tape: Some(&asm_tape),
            fidelity: None,
            ..
        },
        None,
    ));

    for part in asset.get().parts.iter() {
        let v = part.mesh.view();
        assert!(v.uvs().is_some(), "part {} must have TEXCOORD_0", part.name.as_str());
        assert!(v.tangents().is_some(), "part {} must have TANGENT", part.name.as_str());
        assert!(v.colours().is_some(), "part {} must have baked SDF COLOR_0", part.name.as_str());
    }

    let gltf_json = glb_json_chunk(asset.get().glb.as_slice());
    for needle in [
        "\"TEXCOORD_0\"",
        "\"TANGENT\"",
        "\"COLOR_0\"",
        "\"images\"",
        "\"KHR_materials_anisotropy\"",
        "\"KHR_materials_transmission\"",
        "\"cc0://blaze/TestHull_64\"",
        "\"thruster.main\"",
    ] {
        assert!(gltf_json.contains(needle), "GLB JSON missing {needle}");
    }

    let flecs = ok("export flecs", asset
        .export_flecs_prefab(
            &materials,
            &sockets,
            FlecsOpts {
                module: Some("ships"),
                prefab_name: "MiniScout",
                asset_uri: "assets/mini_scout.glb",
                up: Up::Y,
                include_schema: true,
                alloc,
                scratch: alloc,
            },
        ));
    let flecs_txt = ok("valid utf8 flecs", core::str::from_utf8(flecs.get().as_slice()));
    for needle in [
        "module ships",
        "@tree ChildOf",
        "(OnInstantiate, Copy)",
        "(OnInstantiate, Inherit)",
        "prefab MiniScout",
        "cc0://blaze/TestHull_64",
        "thruster.main",
    ] {
        assert!(flecs_txt.contains(needle), "Flecs v4.2 prefab missing {needle}:\n{flecs_txt}");
    }

    let looks = [
        MaterialLook { textures: pack.view(1.0, false), smart: SmartMaterial::PAINTED_METAL },
        MaterialLook::NONE,
    ];
    let view = View {
        eye: mm3(480.0, -420.0, 260.0),
        target: mm3(0.0, 0.0, 20.0),
        projection: Projection::Perspective { fov: Angle::degrees(38.0) },
        width: 96,
        height: 72,
        ..
    };
    let pbr = PbrOpts { ao_steps: 4, shadow_samples: 2, ..PbrOpts::STUDIO };
    let pic_a = ok("pbr preview a", asset.preview_pbr(&materials, &looks, view, pbr, 1, alloc, alloc));
    let pic_b = ok("pbr preview b", asset.preview_pbr(&materials, &looks, view, pbr, 1, alloc, alloc));
    assert_eq!(pic_a.pixels(), pic_b.pixels(), "PBR+GI preview must be bit-for-bit deterministic");
    assert!(pic_a.stats.hits > 100, "preview must hit the asset: {}", pic_a.stats.hits);

    let prepared = ok("prepare_pbr_scene", asset.prepare_pbr_scene(&materials, alloc, alloc));
    let scene_ref = prepared.as_ref();
    let params = blaze_cad_picture::PbrRenderParams { material_looks: &looks, supersample: 1, .. };
    let n = ok("pixel count", usize::try_from(u64::from(view.width) * u64::from(view.height)));
    let mut hdr = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
    let mut gbuf = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
    let mut depth = LinearGuard::new(Vec::new(), |v| v.drop_with(alloc));
    with alloc = alloc {
        ok("HDR buffer", hdr.try_resize(n, [0.0f64; 3]));
        ok("G-buffer", gbuf.try_resize(n, blaze_cad_picture::GBufferPixel::SKY));
        ok("depth buffer", depth.try_resize(n, f64::INFINITY));
    }
    let st = ok("render_pbr_rows", scene_ref
        .render_pbr_rows(
            view, &params, &pbr, 0, view.height,
            hdr.as_mut_slice(), gbuf.as_mut_slice(), depth.as_mut_slice(),
        ));
    assert_eq!(st.hits, pic_a.stats.hits, "PreparedMeshScene ray hits must match preview_pbr");
}

#[test]
fn place_on_and_align_part_exact_contact() {
    let alloc = heap();
    let mut g = Graph::new(GraphOpts { alloc, .. });

    let s_base = ok("cuboid", g
        .cuboid(BoxOpts { size: mm3(40.0, 40.0, 10.0), round: Length::mm(1.0), .. }));
    let s_top = ok("cuboid", g
        .cuboid(BoxOpts { size: mm3(20.0, 20.0, 14.0), round: Length::mm(1.0), .. }));

    let base = ok("create part", Part::new(&mut g, PartOpts { solid: s_base, name: "base" }));
    let top_raw = ok("create part", Part::new(&mut g, PartOpts { solid: s_top, name: "top" }));
    let orig_digest = g.digest(top_raw.solid.id());

    // Place flush on top of base (`gap = 0`) and align X min to base X min.
    let top_flush = ok("place_on", place_on(&mut g, top_raw, &base, Length::ZERO, alloc));
    let top_aligned = ok("align_part", align_part(&mut g, top_flush, AlignAxis::X, AlignAnchor::Min, Length::mm(-20.0), alloc));
    // Placement stays separate from geometry!
    assert_eq!(g.digest(top_aligned.solid.id()), orig_digest);

    let parts = [base.weaken(), top_aligned.weaken()];
    let cg = ok("contact_graph", contact_graph(&mut g, &parts, ContactOpts { .. }, alloc, alloc));
    let cg = LinearGuard::new(cg, |value| value.drop_with(alloc));
    assert_eq!(cg.len(), 1);
    assert!(cg[0].kind == ContactKind::Contact, "expected Contact after place_on(..., 0)");
    assert_eq!(cg[0].distance, Length::ZERO, "flush place_on must have exact contact distance == 0");

    // Verify exact X-min alignment to -20 mm.
    let t_top = ok("placed_tape", placed_tape(&mut g, &top_aligned, Detail::Shape, alloc));
    let mut sc = Scratch::new(alloc);
    let b_top = ok("exact_bounds", exact_bounds(&t_top, Length::nm(100), 1 << 14, &mut sc));
    assert!((b_top.lo.x - (-0.020)).abs() < 1e-5, "min X was {}", b_top.lo.x);
    assert!((b_top.lo.z - 0.005).abs() < 1e-5, "min Z was {}", b_top.lo.z);

    // Place with explicit 1.2 mm gap -> NearGap with exact distance.
    let top_gap = ok("place_on", place_on(&mut g, top_raw, &base, Length::mm(1.2), alloc));
    let cg_gap = ok("contact_graph", contact_graph(&mut g, &[base.weaken(), top_gap.weaken()], ContactOpts { .. }, alloc, alloc));
    let cg_gap = LinearGuard::new(cg_gap, |value| value.drop_with(alloc));
    assert!(cg_gap[0].kind == ContactKind::NearGap);
    assert!((cg_gap[0].distance.as_mm() - 1.2).abs() < 0.02, "gap was {} mm", cg_gap[0].distance.as_mm());
}

#[test]
fn contact_graph_covers_all_four_states() {
    let alloc = heap();
    let mut g = Graph::new(GraphOpts { alloc, .. });

    let cube = ok("cuboid", g
        .cuboid(BoxOpts { size: mm3(10.0, 10.0, 10.0), round: Length::mm(1.0), .. }));
    let p_base = ok("create part", Part::new(&mut g, PartOpts { solid: cube, name: "base" }));
    let s_overlap = ok("place", g.place(cube, Placement::shift(Length::mm(5.0), Length::ZERO, Length::ZERO)));
    let p_overlap = ok("create part", Part::new(&mut g, PartOpts { solid: s_overlap, name: "overlap" }));
    let p_touch_raw = ok("create part", Part::new(&mut g, PartOpts { solid: cube, name: "touch" }));
    let p_touch = ok("place_on", place_on(&mut g, p_touch_raw, &p_base, Length::ZERO, alloc));
    let p_near_raw = ok("create part", Part::new(&mut g, PartOpts { solid: cube, name: "near" }));
    let p_near = ok("place_on", place_on(&mut g, p_near_raw, &p_base, Length::mm(0.8), alloc));
    let s_far = ok("place", g.place(cube, Placement::shift(Length::ZERO, Length::ZERO, Length::mm(40.0))));
    let p_far = ok("create part", Part::new(&mut g, PartOpts { solid: s_far, name: "far" }));

    // Test each pair against `p_base`.
    let c_inter = ok("contact_graph", contact_graph(&mut g, &[p_base.weaken(), p_overlap.weaken()], ContactOpts { .. }, alloc, alloc));
    let c_inter = LinearGuard::new(c_inter, |value| value.drop_with(alloc));
    assert!(c_inter[0].kind == ContactKind::Intersecting);
    assert_eq!(c_inter[0].distance, Length::ZERO);

    let c_touch = ok("contact_graph", contact_graph(&mut g, &[p_base.weaken(), p_touch.weaken()], ContactOpts { .. }, alloc, alloc));
    let c_touch = LinearGuard::new(c_touch, |value| value.drop_with(alloc));
    assert!(c_touch[0].kind == ContactKind::Contact);
    assert_eq!(c_touch[0].distance, Length::ZERO);

    let c_near = ok("contact_graph", contact_graph(&mut g, &[p_base.weaken(), p_near.weaken()], ContactOpts { .. }, alloc, alloc));
    let c_near = LinearGuard::new(c_near, |value| value.drop_with(alloc));
    assert!(c_near[0].kind == ContactKind::NearGap);
    assert!((c_near[0].distance.as_mm() - 0.8).abs() < 0.02);

    let c_far = ok("contact_graph", contact_graph(&mut g, &[p_base.weaken(), p_far.weaken()], ContactOpts { .. }, alloc, alloc));
    let c_far = LinearGuard::new(c_far, |value| value.drop_with(alloc));
    assert!(c_far[0].kind == ContactKind::Disjoint);
    assert!((c_far[0].distance.as_mm() - 30.0).abs() < 0.05);
}

#[test]
fn section_metrics_solid_and_multi_loop_holes() {
    let alloc = heap();
    let mut g = Graph::new(GraphOpts { alloc, .. });

    // Solid cylinder r = 10 mm -> 1 loop, area ~ 314.16 mm^2, perimeter ~ 62.83 mm.
    let cyl = ok("cylinder", g.cylinder(CylinderOpts { radius: Length::mm(10.0), height: Length::mm(20.0), .. }));
    let rep = ok("section_metrics", section_metrics(&g, cyl, Length::ZERO, SectionMetricsOpts { step: Length::mm(0.5), .. }, alloc));
    assert_eq!(rep.loop_count, 1);
    let want_area = PI * 100.0;
    let want_perim = 2.0 * PI * 10.0;
    assert!((rep.area_mm2 - want_area).abs() / want_area < 0.02, "area={}", rep.area_mm2);
    assert!((rep.perimeter_mm - want_perim).abs() / want_perim < 0.02, "perim={}", rep.perimeter_mm);
    assert!((rep.bounds_xy[0].as_mm() + 10.0).abs() < 0.5);
    assert!((rep.bounds_xy[2].as_mm() - 10.0).abs() < 0.5);

    // Plate 40x30 mm with 2 circular holes r = 4 mm -> 3 closed loops (1 outer + 2 holes).
    let h1 = [
        [Length::mm(-12.0), Length::mm(-4.0)],
        [Length::mm(-4.0), Length::mm(-4.0)],
        [Length::mm(-4.0), Length::mm(4.0)],
        [Length::mm(-12.0), Length::mm(4.0)],
    ];
    let h2 = [
        [Length::mm(4.0), Length::mm(-4.0)],
        [Length::mm(12.0), Length::mm(-4.0)],
        [Length::mm(12.0), Length::mm(4.0)],
        [Length::mm(4.0), Length::mm(4.0)],
    ];
    let plate = ok("extrude_profile_with_holes", g
        .extrude_profile_with_holes(
            blaze_cad_field::ProfileWithHoles {
                outer: blaze_cad_field::Profile::Rect { width: Length::mm(40.0), height: Length::mm(30.0) },
                holes: &[
                    blaze_cad_field::Profile::Polygon { points: &h1 },
                    blaze_cad_field::Profile::Polygon { points: &h2 },
                ],
            },
            blaze_cad_field::ExtrudeOpts { height: Length::mm(10.0), .. },
        ));
    let rep_h = ok("section_metrics", section_metrics(&g, plate, Length::ZERO, SectionMetricsOpts { step: Length::mm(0.5), .. }, alloc));
    assert_eq!(rep_h.loop_count, 3, "outer + 2 holes = 3 loops");
    let want_plate_area = 40.0 * 30.0 - 2.0 * (8.0 * 8.0);
    assert!((rep_h.area_mm2 - want_plate_area).abs() / want_plate_area < 0.02, "plate area={}", rep_h.area_mm2);

    // Slice outside solid height -> 0 loops, 0 area.
    let rep_empty = ok("section_metrics", section_metrics(&g, cyl, Length::mm(50.0), SectionMetricsOpts { step: Length::mm(1.0), .. }, alloc));
    assert_eq!(rep_empty.loop_count, 0);
    assert_eq!(rep_empty.area_mm2, 0.0);
}

#[test]
fn lint_model_clean_and_all_five_planted_controls() {
    let alloc = heap();
    let mut g = Graph::new(GraphOpts { alloc, .. });

    // Clean assembly: two rounded boxes resting flush via `place_on`.
    let b1 = ok("cuboid", g.cuboid(BoxOpts { size: mm3(40.0, 30.0, 20.0), round: Length::mm(2.0), .. }));
    let b2 = ok("cuboid", g.cuboid(BoxOpts { size: mm3(20.0, 20.0, 14.0), round: Length::mm(2.0), .. }));
    let p1 = ok("create part", Part::new(&mut g, PartOpts { solid: b1, name: "base" }));
    let p2_raw = ok("create part", Part::new(&mut g, PartOpts { solid: b2, name: "cap" }));
    let p2 = ok("place_on", place_on(&mut g, p2_raw, &p1, Length::ZERO, alloc));
    let clean = ok("lint_model", lint_model(&mut g, &[p1.weaken(), p2.weaken()], LintOpts { .. }, alloc));
    assert!(clean.is_clean(), "clean assembly must produce 0 warnings, got {}", Shown(&clean));

    let check_lint = |g: &mut Graph<'_>, parts: &[Part], kind: LintKind, plant: LintPlant, opts: LintOpts| {
        let actual = ok("lint_model", lint_model(g, parts, opts, alloc));
        assert_eq!(actual.count(kind), 1, "{}", kind.word());
        let planted = ok("lint_model_planted", lint_model_planted(g, parts, opts, alloc, plant));
        assert_eq!(planted.count(kind), 0, "{}", kind.word());
    };

    // 1. RawUnbeveledBox + planted control
    let raw_s = ok("cuboid", g.cuboid(BoxOpts { size: mm3(20.0, 20.0, 20.0), round: Length::ZERO, .. }));
    let raw_p = ok("create part", Part::new(&mut g, PartOpts { solid: raw_s, name: "raw" }));
    check_lint(
        &mut g, &[raw_p.weaken()], LintKind::RawUnbeveledBox, LintPlant::SkipRawUnbeveledBox, LintOpts { .. },
    );

    // 2. ExtremeAspect + planted control
    let needle_s = ok("cuboid", g.cuboid(BoxOpts { size: mm3(100.0, 2.0, 2.0), round: Length::mm(0.2), .. }));
    let needle_p = ok("create part", Part::new(&mut g, PartOpts { solid: needle_s, name: "needle" }));
    check_lint(
        &mut g, &[needle_p.weaken()], LintKind::ExtremeAspect, LintPlant::SkipExtremeAspect, LintOpts { .. },
    );

    // 3. ThinWall + planted control
    let thin_s = ok("cuboid", g.cuboid(BoxOpts { size: mm3(20.0, 20.0, 0.4), round: Length::mm(0.1), .. }));
    let thin_p = ok("create part", Part::new(&mut g, PartOpts { solid: thin_s, name: "wafer" }));
    check_lint(
        &mut g, &[thin_p.weaken()], LintKind::ThinWall, LintPlant::SkipThinWall,
        LintOpts { min_wall: Length::mm(1.0), max_aspect_ratio: 100.0, .. },
    );

    // 4. SelfOverlap + planted control
    let s_ov = ok("place", g.place(b2, Placement::shift(Length::mm(5.0), Length::ZERO, Length::ZERO)));
    let ov_p = ok("create part", Part::new(&mut g, PartOpts { solid: s_ov, name: "overlap" }));
    check_lint(
        &mut g, &[p1.weaken(), ov_p.weaken()], LintKind::SelfOverlap, LintPlant::SkipSelfOverlap, LintOpts { .. },
    );

    // 5. FloatingShell + planted control
    let s_fl = ok("place", g.place(b2, Placement::shift(Length::ZERO, Length::ZERO, Length::mm(40.0))));
    let fl_p = ok("create part", Part::new(&mut g, PartOpts { solid: s_fl, name: "floater" }));
    check_lint(
        &mut g, &[p1.weaken(), fl_p.weaken()], LintKind::FloatingShell, LintPlant::SkipFloatingShell, LintOpts { .. },
    );
}

#[test]
fn model_tx_checkpoint_rollback_and_undo() {
    let alloc = heap();
    with alloc = alloc {
        let mut model = Model::new(ModelOpts { alloc, .. });
        let mut tx = LinearGuard::new(ModelTx::new(16), |tx| tx.drop_with(alloc));

        let s1 = ok("cuboid", model.graph().cuboid(BoxOpts { size: mm3(20.0, 20.0, 10.0), round: Length::mm(1.0), .. }));
        let (id1, _) = ok("add", model.add(PartOpts { solid: s1, name: "a" }));
        let cp0 = ok("checkpoint", tx.checkpoint(&model));
        assert_eq!(tx.depth(), 1);
        assert_eq!(some("snapshot_parts", tx.snapshot_parts(cp0)).len(), 1);

        let s2 = ok("sphere", model.graph().sphere(SphereOpts { radius: Length::mm(6.0), .. }));
        ok("add", model.add(PartOpts { solid: s2, name: "b" }));
        ok("move_part", model.move_part(id1, Placement::shift(Length::mm(15.0), Length::ZERO, Length::ZERO)));
        let cp1 = ok("checkpoint", tx.checkpoint(&model));
        assert_eq!(tx.depth(), 2);

        let s3 = ok("cylinder", model.graph().cylinder(CylinderOpts { radius: Length::mm(4.0), height: Length::mm(8.0), .. }));
        ok("add", model.add(PartOpts { solid: s3, name: "c" }));
        assert_eq!(model.parts().len(), 3);

        // Undo pops `cp1` and restores the 2-part moved state.
        assert!(ok("undo", tx.undo(&mut model)));
        assert_eq!(model.parts().len(), 2);
        assert_eq!(ok("part", model.part(id1)).placement, Placement::shift(Length::mm(15.0), Length::ZERO, Length::ZERO));
        assert_eq!(tx.depth(), 1);

        // Mutate again, then rollback directly to `cp0` -> restores original 1-part state.
        ok("add", model.add(PartOpts { solid: s3, name: "c2" }));
        assert_eq!(model.parts().len(), 3);
        ok("rollback", tx.rollback(&mut model, cp0));
        assert_eq!(model.parts().len(), 1);
        assert_eq!(ok("part", model.part(id1)).placement, Placement::IDENTITY);
        assert_eq!(tx.depth(), 1);
        assert!(tx.snapshot_parts(cp1).is_none());

        // Hash-consed append-only graph keeps every solid compilable after rollback.
        let _asm = ok("assembly", model.assembly());
        let png = ok("quad_preview_png", quad_preview_png(
            model.graph_ref(),
            s1,
            QuadOpts { panel_width: 32, panel_height: 32, .. },
            alloc,
            alloc,
        ));

        png.drop_with(alloc);

        // Undo pops `cp0`; subsequent undo returns `false`.
        assert!(ok("undo", tx.undo(&mut model)));
        assert!(!ok("undo", tx.undo(&mut model)));
    }
}
