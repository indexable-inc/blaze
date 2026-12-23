//! BLAZE-CAD (D183): the CAD library a program imports to build ships, one `use` away from every
//! piece: solids from blaze-cad-field, meshes from blaze-cad-mesh, pictures from
//! blaze-cad-picture, files from blaze-cad-out, all in blaze-units' quantities.
//!
//! # A model, in the shape an author (or a language model) writes it
//!
//! ```ignore
//! use blaze_cad::prelude::{BoxOpts, Length, MinWallOpts, Model, ModelOpts, PartOpts, Shown, min_wall};
//!
//! let mut model = Model::new(ModelOpts { alloc, .. });
//! let g = model.graph();
//! let plate = g.cuboid(BoxOpts { size: [Length::mm(600.0), Length::mm(400.0), Length::mm(12.0)], name: Some("deck"), .. })?;
//! let hole = g.cuboid(BoxOpts { size: [Length::mm(300.0), Length::mm(200.0), Length::mm(60.0)], round: Length::mm(25.0), .. })?;
//! let deck = g.difference(plate, hole)?;
//! let (_, deck) = model.add(PartOpts { solid: deck, name: "deck" })?;
//! let wall = min_wall(model.graph_ref(), &deck, MinWallOpts { wall: Length::mm(6.0), scratch, .. })?;
//! println!("deck, 6 mm: {}", Shown(&wall.verdict)); // "pass", or "thin wall of about 4.2 mm at (...) mm"
//! assert!(wall.verdict.passed());
//! ```
//!
//! Every argument is named (`T::new(TOpts { .. })`, rule 83), every length is a [`Length`]
//! (never a bare number of unknown unit), every choice is a field with no default and every
//! tunable has one, and every error names the function and the argument it refuses
//! ([`ModelError::Argument`]) or carries the kernel's own, which names the node.
//!
//! # The pieces
//!
//! | piece | what | where |
//! |---|---|---|
//! | [`Part`] | a named solid, its placement, material role and parent, kept apart from geometry | `part` |
//! | [`assemble`] | the union of placed parts, a balanced tree | `part` |
//! | [`gyroid`] [`union_all`] [`intersect_all`] | TPMS gyroid lattice and balanced N-way booleans | `part` |
//! | [`round_edges`] | erode, solved redistance, grow: rounded edges that compile at once | `part` |
//! | [`mesh_part`] | a part's mesh in its own frame, pieces from a [`PieceCache`] | `part` |
//! | [`mass_properties`] | volume, mass, centre and inertia of a verified mesh at a density | `part` |
//! | [`min_wall`] [`no_interference`] [`no_interference_assembly`] [`fits_within`] | geometric & assembly checks, three-way verdicts with keys | `check` |
//! | [`overhang_check`] [`draft_angle_check`] | additive (3D printing) & molding/casting DFM checks | `check` |
//! | [`export_glb`] [`export_stl`] [`export_section_svg`] [`picture`] [`picture_studio`] | GPU-ready glTF, binary STL, 2D SVG engineering sections, and studio pictures | `export` |
//! | [`Model`] | the graph and its named parts together | here |
//!
//! # Records and checkpoints
//!
//! What is kept is said where it is made: mesh pieces under blaze-cad-mesh's `RegionKey` (in a
//! session's [`PieceCache`], written out at a checkpoint: a check, an export, a commit), check
//! verdicts under [`CheckKey`]. A cheap operation (adding a part, moving one, compiling a tape)
//! writes nothing: tapes and graphs are recomputed from the text in microseconds.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes, default_field_values)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

mod asset;
mod camera_fidelity;
mod check;
mod export;
mod fidelity;
mod lint;
mod part;
mod place;
mod region;
mod surface;
mod tx;

#[cfg(test)]
mod math_tests;
#[cfg(test)]
mod tests;

pub use asset::{
    AssetBakeOpts, AssetFidelityPolicy, AssetPreset, AssetReport, BudgetInput, BudgetStatus, ExportedPart, GameAsset, GameAssetData,
    GameAssetOpts, PartDecal, PartFeature, PartFeatureReport, PartMaterialRegion, PartReport, PartSocket, PbrMeshOpts,
    PublishCheckOpts, PublishFailure, PublishPlant, PublishProof, allocate_budgets, build_game_asset,
    build_game_asset_planted, publish_game_asset,
};
pub use blaze_cad_mesh::{
    BakeError, BakeMaskMapOpts, BakeNormalOpts, BakeSurfaceOpts, BakedImage, CreaseProfile, CreaseProfileOpts, DecimateStats,
    Decimated, FeatureProtect, FeatureRegion, FeatureZone, FieldTransform, GridSizing, MaterialRole, MeshLimits, PieceCache,
    PieceCacheOpts, ProjectUvError, ProjectUvOpts, Stop, SurfaceAlphaMode, TangentOpts, Target, Topology, UvAxis, UvError,
    UvGrainAxis, UvMapped, UvMode, UvOpts, UvPlant, attach_tangents, auto_grid, bake_sdf_mask_map, bake_sdf_normal_map,
    bake_sdf_surface, compute_tangents, crease_profile, project_uvs, topology, unwrap_uvs,
};
pub use blaze_cad_out::{
    Anisotropy, Clearcoat, Encoding, FlecsError, FlecsOpts, GlbReadError, GlbReadOpts, ImageData, ImageId, LoadedGlb,
    Material, MaterialTextures, NormalTexture, OcclusionTexture, PbrTextures, Sheen, Socket, StlUnit, TextureImage,
    TexturePack, TextureRef, Transmission, Up, decode_png, flecs_prefab, glb_textured, read_glb,
};
pub use blaze_cad_picture::{
    Cc0PackView, DenoiseOpts, EnvironmentPreset, GBufferPixel, HighlightStyle, MaterialLook, MaterialMaps, MeshHighlight,
    MeshNormalSource, MeshPictureOpts, MeshScenePart, PbrOpts, PbrRenderParams, PictureDiff, PreparedMeshScene,
    PreparedMeshSceneRef, QuadOpts, QuadView, RenderMode, Shading, SmartMaterial, StripLight, StudioOpts, SurfaceMasks,
    TextureMap, TextureView, ToneMap, Wireframe, ZebraOpts, compose_grid, compose_side_by_side, diff_pictures,
    finish_pbr_frame, quad_preview, quad_view,
};
pub use blaze_pbr::{OwnedTexture, ProceduralKind, SurfacePbr, SynthesizedPack, synthesize_cc0_pack};
pub use camera_fidelity::{
    CameraFidelityOpts, CameraFidelityPlant, CameraFidelityReport, CameraFidelityRows, CameraLodReport, DecalLegibility, DecalSpec,
    GameCameraPreset, GameCameraRig, GlbPreviewOpts, GlbRenderSet, GlbRevisionComparison, GlbRevisionView, GlbViewRender,
    NamedCamera, SeamSpec, SeamVisibility, SilhouetteShift, check_camera_fidelity, check_camera_fidelity_planted,
    compare_glb_revisions, render_glb_views,
};
pub use check::{
    AssemblyInterference, CHECK_SCHEMA, CheckKey, CheckKind, Checked, DraftFace, DraftOpts, FitOpts, Interference, InterferenceOpts,
    MinWallOpts, Overhang, OverhangFace, OverhangOpts, ThinWall, Unsettled, Verdict, draft_angle_check, draft_angle_check_planted,
    fits_within, fits_within_planted, min_wall, min_wall_planted, no_interference, no_interference_assembly,
    no_interference_planted, overhang_check, overhang_check_planted,
};
/// A finding, a verdict or any other [`blaze_text::Show`] as a `Display`:
/// `println!("{}", Shown(&checked.verdict))` prints "thin wall of about 4.2 mm at (295.898,
/// 290.039, -0.586) mm".
pub use blaze_text::Shown;
pub use export::{
    ColliderMode, ExportLodOpts, ExportOpts, ExportStlOpts, Exported, ExportedData, ExportedStl, LodProjection, PartCount, STEEL, STEEL_ONLY,
    SectionSvgOpts, export_glb, export_section_svg, export_stl, picture, picture_exported_scene, picture_mesh, picture_studio,
    quad_preview_png, quad_preview_solid, transform_of,
};
pub use lint::{LintFinding, LintKind, LintOpts, LintPlant, LintReport, MAX_LINT_FINDINGS, lint_model, lint_model_planted};
pub use place::{
    AlignAnchor, AlignAxis, ContactKind, ContactOpts, ContactPair, SectionMetricsOpts, SectionReport, align_part, align_to_part,
    contact_graph, exact_bounds, place_on, section_metrics,
};
pub use tx::{CheckpointId, ModelTx};
pub use fidelity::{
    FeatureKind, FeatureReport, FeatureSpec, FeatureTarget, FeatureTargetOpts, FidelityChecked, FidelityFinding, FidelityMetrics,
    FidelityOpts, FidelityPlant, FidelityReport, check_mesh_fidelity, check_mesh_fidelity_planted, check_mesh_fidelity_report,
    check_mesh_fidelity_report_planted,
};
pub use part::{
    DecimatePartOpts, MassProperties, MeshPartOpts, Part, PartBudget, PartOpts, RoundEdgesOpts, TriangleBudget, assemble,
    checked_mass_properties, decimate_mesh, gyroid, intersect_all, mass_properties, mass_properties_planted, mesh_part, part_tape, placed, placed_tape,
    round_edges, round_edges_planted, union_all,
};
pub use region::{
    AttachmentFrame, Curve2dPoint, DerivedPanel, FilletKind, PanelOpts, PatternOpts, PatternResult, ProjectCurveOpts,
    RegionSelector, SelectedRoundOpts, SurfaceCurve, SurfaceCurveData, SurfaceCurvePoint, SurfacePattern, SurfaceRegion, SurfaceRegionOpts,
    SurfaceSweepOpts, SweptSurfaceFeature, TrimMode, derive_panel, fill_region_pattern, project_curve_to_surface, resolve_region,
    round_selected_edges, snap_to_surface, sweep_on_surface,
};
pub use surface::{
    BakeOpts, BakedMaps, BakedTexture, BakedTextureData, Decal, DecalMaterial, DecalOpts, DecalProjection, DecalSample, DecalShape, EdgeWearMask,
    FinishAssignment, FinishSample, MAX_SVG_SEGMENTS, MaterialRegion, MaterialRule, SeamClip, SurfaceFinish, SvgPath2D,
    SvgSegment, assign_material_regions, bake_surface_maps, baked_material, decal_feature_target, decal_stroke_width,
    evaluate_decal, evaluate_decal_with_footprint, evaluate_finish, parse_svg_path, svg_path_sd,
};

use blaze_cad_field::{Bound, CadError, CompileError, EvalError, Ex, Graph, InspectError, Name, Placement, Solid, Weakens};
use blaze_cad_mesh::{CacheError, DecimateError, DecomposeError, HullError, LodError, MeshError, ShapeError};
use blaze_cad_out::{GlbError, PngError, StlError, SvgError};
use blaze_cad_picture::PictureError;
use blaze_own::planted::{NoPlant, Plants};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::{BTreeSet, Vec}, replace_linear};
use blaze_units::Length;

use scratch::VecGuard;

/// Read-only owner for results whose callers need automatic cleanup. One grant
/// releases the entire result. Shared access keeps its buffers on that grant.
pub struct Owned<'a, T> {
    storage: LinearGuard<(T, Alloc<'a>), fn((T, Alloc<'a>))>,
}

impl<'a, T: DropWith<Alloc<'a>>> Owned<'a, T> {
    pub(crate) fn new(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> Self {
        let release: fn((T, Alloc<'a>)) = |(value, grant)| value.drop_with(grant);
        Self { storage: LinearGuard::new((value, alloc), release) }
    }
}

impl<T> Owned<'_, T> {
    /// Borrow the result without letting its storage escape the release grant.
    pub fn get(&self) -> &T {
        &self.storage.0
    }
}

impl<T: core::fmt::Debug> core::fmt::Debug for Owned<'_, T> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Debug::fmt(self.get(), f)
    }
}

mod scratch {
    use blaze_own::{Alloc, AllocFailure, DropWith, Refused, cap::Vec, replace_linear};

    /// Keep the growth and release grant paired across early returns. Only
    /// expose slices so callers cannot swap buffers between different grants.
    pub(super) struct VecGuard<'a, T> {
        values: Vec<T>,
        alloc: Alloc<'a>,
    }

    impl<'a, T> VecGuard<'a, T> {
        pub(super) fn new(alloc: Alloc<'a>) -> Self {
            Self { values: Vec::new(), alloc }
        }

        pub(super) fn try_with_capacity(capacity: usize, alloc: Alloc<'a>) -> Result<Self, AllocFailure> {
            let values = with alloc = alloc { Vec::try_with_capacity(capacity) }?;
            Ok(Self { values, alloc })
        }

        pub(super) fn try_from_elem(value: T, n: usize, alloc: Alloc<'a>) -> Result<Self, AllocFailure>
        where
            T: Clone,
        {
            let values = with alloc = alloc { Vec::try_from_elem(value, n) }?;
            Ok(Self { values, alloc })
        }

        pub(super) fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> {
            with alloc = self.alloc { self.values.try_reserve(additional) }
        }

        pub(super) fn try_push(&mut self, #[blaze::consumes] value: T) -> Result<(), Refused<T>> {
            with alloc = self.alloc { self.values.try_push(value) }
        }

        pub(super) fn try_extend_from_slice(&mut self, other: &[T]) -> Result<(), AllocFailure>
        where
            T: Clone,
        {
            with alloc = self.alloc { self.values.try_extend_from_slice(other) }
        }

        pub(super) fn clear(&mut self) {
            self.values.clear();
        }

        pub(super) fn pop(&mut self) -> Option<T> {
            self.values.pop()
        }

        pub(super) fn into_vec(mut self) -> Vec<T> {
            replace_linear(&mut self.values, Vec::new())
        }

        pub(super) fn as_slice(&self) -> &[T] {
            self.values.as_slice()
        }

        pub(super) fn as_mut_slice(&mut self) -> &mut [T] {
            self.values.as_mut_slice()
        }
    }

    impl<T> Drop for VecGuard<'_, T> {
        fn drop(&mut self) {
            replace_linear(&mut self.values, Vec::new()).drop_with(self.alloc);
        }
    }
}

// Truncate a binary64 significand toward zero. Negative values and NaNs map to
// zero, and a magnitude above the unsigned range saturates at the upper bound.
fn trunc_u64(value: f64) -> u64 {
    if value.is_nan() || value < 1.0 {
        return 0;
    }
    let bits = value.to_bits();
    let exponent = (bits >> 52) - 1023;
    if exponent >= 64 {
        return u64::MAX;
    }
    let significand = (1_u64 << 52) | (bits & ((1_u64 << 52) - 1));
    if exponent >= 52 { significand << (exponent - 52) } else { significand >> (52 - exponent) }
}

fn trunc_i64(value: f64) -> i64 {
    let magnitude = trunc_u64(value.abs());
    if value.is_sign_negative() {
        i64::try_from(magnitude).map_or(i64::MIN, |n| -n)
    } else {
        i64::try_from(magnitude).unwrap_or(i64::MAX)
    }
}

/// Convert a 64-bit count for reporting. Both halves and the power-of-two
/// scaling are exact. Only the addition rounds.
pub fn u64_f64(value: u64) -> f64 {
    let [a, b, c, d, e, f, g, h] = value.to_le_bytes();
    let hi = u32::from_le_bytes([e, f, g, h]);
    let lo = u32::from_le_bytes([a, b, c, d]);
    f64::from(hi) * 4_294_967_296.0 + f64::from(lo)
}

fn i64_f64(value: i64) -> f64 {
    let magnitude = u64_f64(value.unsigned_abs());
    if value < 0 { -magnitude } else { magnitude }
}

/// What the library refuses, each naming the thing.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum ModelError {
    /// An argument outside what `function` accepts.
    Argument { function: &'static str, arg: &'static str, accepted: &'static str },
    /// A solid with no points where one is needed.
    EmptySolid { function: &'static str, arg: &'static str },
    /// A part's name already taken in the model.
    DuplicateName { name: Name },
    /// A [`PartFeature`] targets a part name that does not exist in the model/export.
    UnknownFeaturePart { part: Name, feature: Name },
    /// Two [`PartFeature`] targets on the same part share the same feature name.
    DuplicateFeatureName { part: Name, feature: Name },
    /// A [`FeatureTarget`] has an invalid region or tolerance.
    InvalidFeatureTarget { part: Name, feature: Name, reason: &'static str },
    /// The asset failed [`PublishCheckOpts`] (budget, part fidelity, or requested feature targets).
    PublishRejected(PublishFailure),
    /// A part id the model never gave.
    NoPart { id: u32 },
    /// More parts than the model's cap.
    TooManyParts { most: u32 },
    /// The requested storage size cannot be represented.
    Alloc { what: &'static str },
    /// An allocator or collection rejected a request for `what`.
    Allocation { what: &'static str, cause: blaze_own::AllocFailure },
    /// The kernel refused a node (it names the node and the argument).
    Cad(CadError),
    Compile(CompileError),
    Eval(EvalError),
    Inspect(InspectError),
    Mesh(MeshError),
    Decimate(DecimateError),
    Cache(CacheError),
    Lod(LodError),
    Hull(HullError),
    Decompose(DecomposeError),
    Shape(ShapeError),
    Uv(UvError),
    ProjectUv(ProjectUvError),
    Bake(BakeError),
    Picture(PictureError),
    Glb(GlbError),
    GlbRead { function: &'static str, cause: GlbReadError },
    Flecs(FlecsError),
    Stl(StlError),
    Svg(SvgError),
    Png(PngError),
}

impl From<blaze_own::AllocFailure> for ModelError {
    fn from(cause: blaze_own::AllocFailure) -> Self {
        Self::Allocation { what: "field evaluation scratch", cause }
    }
}

fn allocation(what: &'static str) -> impl FnOnce(blaze_own::AllocFailure) -> ModelError {
    move |cause| ModelError::Allocation { what, cause }
}

fn push_failure<T>(what: &'static str) -> impl FnOnce(blaze_own::Refused<T>) -> ModelError {
    move |blaze_own::Refused { why, .. }| ModelError::Allocation { what, cause: why }
}

// TryFromIntError carries no payload. Name the domain bound at the conversion site.
fn out_of_range(error: ModelError) -> impl FnOnce(core::num::TryFromIntError) -> ModelError {
    move |_range| error
}

fn part_number(index: usize) -> Result<u32, ModelError> {
    u32::try_from(index).map_err(out_of_range(ModelError::TooManyParts { most: u32::MAX }))
}

// `?` on a layer's error gives the model's: one error type for an author to match.
impl From<CadError> for ModelError {
    #[inline]
    fn from(cause: CadError) -> Self {
        Self::Cad(cause)
    }
}

impl From<CompileError> for ModelError {
    #[inline]
    fn from(cause: CompileError) -> Self {
        Self::Compile(cause)
    }
}

impl From<EvalError> for ModelError {
    #[inline]
    fn from(cause: EvalError) -> Self {
        Self::Eval(cause)
    }
}

impl From<InspectError> for ModelError {
    #[inline]
    fn from(cause: InspectError) -> Self {
        Self::Inspect(cause)
    }
}

impl From<MeshError> for ModelError {
    #[inline]
    fn from(cause: MeshError) -> Self {
        Self::Mesh(cause)
    }
}

impl From<PictureError> for ModelError {
    #[inline]
    fn from(cause: PictureError) -> Self {
        Self::Picture(cause)
    }
}

impl From<DecimateError> for ModelError {
    #[inline]
    fn from(cause: DecimateError) -> Self {
        Self::Decimate(cause)
    }
}

impl From<CacheError> for ModelError {
    #[inline]
    fn from(cause: CacheError) -> Self {
        Self::Cache(cause)
    }
}

impl From<LodError> for ModelError {
    #[inline]
    fn from(cause: LodError) -> Self {
        Self::Lod(cause)
    }
}

impl From<HullError> for ModelError {
    #[inline]
    fn from(cause: HullError) -> Self {
        Self::Hull(cause)
    }
}

impl From<DecomposeError> for ModelError {
    #[inline]
    fn from(cause: DecomposeError) -> Self {
        Self::Decompose(cause)
    }
}

impl From<ShapeError> for ModelError {
    #[inline]
    fn from(cause: ShapeError) -> Self {
        Self::Shape(cause)
    }
}

impl From<UvError> for ModelError {
    #[inline]
    fn from(cause: UvError) -> Self {
        Self::Uv(cause)
    }
}

impl From<ProjectUvError> for ModelError {
    #[inline]
    fn from(cause: ProjectUvError) -> Self {
        Self::ProjectUv(cause)
    }
}

impl From<BakeError> for ModelError {
    #[inline]
    fn from(cause: BakeError) -> Self {
        Self::Bake(cause)
    }
}

impl From<FlecsError> for ModelError {
    #[inline]
    fn from(cause: FlecsError) -> Self {
        Self::Flecs(cause)
    }
}

impl From<GlbError> for ModelError {
    #[inline]
    fn from(cause: GlbError) -> Self {
        Self::Glb(cause)
    }
}

impl From<StlError> for ModelError {
    #[inline]
    fn from(cause: StlError) -> Self {
        Self::Stl(cause)
    }
}

impl From<SvgError> for ModelError {
    #[inline]
    fn from(cause: SvgError) -> Self {
        Self::Svg(cause)
    }
}

impl From<PngError> for ModelError {
    #[inline]
    fn from(cause: PngError) -> Self {
        Self::Png(cause)
    }
}

impl From<PublishFailure> for ModelError {
    #[inline]
    fn from(cause: PublishFailure) -> Self {
        Self::PublishRejected(cause)
    }
}

/// [`Part::new`]'s planted bug.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PartPlant {
    None,
    /// The placement left in the solid: a moved part gets a new tape digest, and every piece
    /// and check record of it is recomputed.
    PlacementKept,
}

impl Plants for PartPlant {}

/// [`round_edges`]'s planted bug.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RoundPlant {
    None,
    /// Grown back by half the radius: every face moves in.
    GrowShort,
}

impl Plants for RoundPlant {}

/// [`mass_properties`]'s planted bug.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MassPlant {
    None,
    /// The inertia left per unit density.
    InertiaUnscaled,
}

impl Plants for MassPlant {}

/// [`min_wall`]'s planted bug.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WallPlant {
    None,
    /// Thin read as "a ball of diameter `wall` tangent at the point does not fit": every sharp
    /// convex edge of a thick part is reported (the false finding the inward chord removes).
    TangentBall,
    /// The bracketing removed: a sample is found by Newton's steps alone until its budget is
    /// spent, with no sign bracket and no split. On a field that is only a bound outside the
    /// solid the steps can go back and forth for ever (a ring cut by a taller cylinder, in the
    /// hole between the two caps' planes), and the place is left unsettled.
    NoBracket,
}

impl Plants for WallPlant {}

/// [`no_interference`]'s planted bug.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InterferencePlant {
    None,
    /// An unsettled gap (the budget spent, the clearance inside the interval) reported as a pass.
    UnknownPasses,
}

impl Plants for InterferencePlant {}

/// [`fits_within`]'s planted bug.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FitPlant {
    None,
    /// The envelope without the part searched, in place of the part without the envelope.
    Reversed,
}

impl Plants for FitPlant {}

/// [`overhang_check`]'s planted bug.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OverhangPlant {
    None,
    /// `build_dir` inverted when evaluating overhang normals: upward-facing roofs are flagged
    /// as overhangs while downward-facing overhangs are missed.
    FlippedBuildDir,
}

impl Plants for OverhangPlant {}

/// [`draft_angle_check`]'s planted bug.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DraftPlant {
    None,
    /// Uses `|n · pull_dir|` instead of signed `n · pull_dir`: undercuts (negative draft) are
    /// misclassified as positive draft and falsely pass.
    IgnoreUndercutSign,
}

impl Plants for DraftPlant {}

/// A part's index in its [`Model`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct PartId(pub u32);

/// What [`Model::new`] takes.
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct ModelOpts<'a> {
    /// Where the graph and the part list live.
    pub alloc: Alloc<'a>,
    /// The graph's bounds.
    pub limits: blaze_cad_field::Limits = blaze_cad_field::Limits::SHIPPED,
    /// The most parts (rule 18).
    pub most_parts: u32 = 1 << 16,
}

/// Order the stored, possibly truncated names by their exact text, including embedded NULs.
#[derive(Clone, Copy, PartialEq, Eq)]
struct NameKey(Name);

impl Ord for NameKey {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.0.as_str().cmp(other.0.as_str())
    }
}

impl PartialOrd for NameKey {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// The graph and its named parts. Building solids is the graph's ([`Model::graph`]); the model
/// keeps which of them are parts, under unique names, and where each sits.
pub struct Model<'a> {
    graph: Graph<'a, NoPlant>,
    alloc: Alloc<'a>,
    parts: Vec<Part>,
    features: Vec<PartFeature>,
    names: BTreeSet<NameKey>,
    feature_names: BTreeSet<(NameKey, NameKey)>,
    most_parts: u32,
}

impl Drop for Model<'_> {
    fn drop(&mut self) {
        // Snapshot restoration rebuilds the name sets with this same grant.
        let alloc = self.alloc;
        replace_linear(&mut self.names, BTreeSet::new()).drop_with(alloc);
        replace_linear(&mut self.feature_names, BTreeSet::new()).drop_with(alloc);
        replace_linear(&mut self.parts, Vec::new()).drop_with(alloc);
        replace_linear(&mut self.features, Vec::new()).drop_with(alloc);
    }
}

impl<'a> Model<'a> {
    /// An empty model.
    pub fn new(o: ModelOpts<'a>) -> Model<'a> {
        Model {
            graph: Graph::new(blaze_cad_field::GraphOpts { alloc: o.alloc, limits: o.limits }),
            alloc: o.alloc,
            parts: Vec::new(),
            features: Vec::new(),
            names: BTreeSet::new(),
            feature_names: BTreeSet::new(),
            most_parts: o.most_parts,
        }
    }

    /// The graph, to build solids in.
    pub fn graph(&mut self) -> &mut Graph<'a, NoPlant> {
        &mut self.graph
    }

    /// The graph, to compile from.
    pub fn graph_ref(&self) -> &Graph<'a, NoPlant> {
        &self.graph
    }

    /// The placed solid as a named part: its id in the model and the part at its own level (for
    /// the checks that need it, such as [`min_wall`]).
    pub fn add<K: Ex + Weakens<Bound>>(&mut self, o: PartOpts<'_, K>) -> Result<(PartId, Part<K>), ModelError> {
        let name = Name::new(o.name);
        if self.names.contains(&NameKey(name)) {
            return Err(ModelError::DuplicateName { name });
        }
        let id = u32::try_from(self.parts.len()).map_err(out_of_range(ModelError::TooManyParts { most: self.most_parts }))?;
        if id >= self.most_parts {
            return Err(ModelError::TooManyParts { most: self.most_parts });
        }
        let part = Part::new(&mut self.graph, o)?;
        with alloc = self.alloc {
            self.parts.try_reserve(1).map_err(allocation("the model's parts"))?;
            self.names.try_insert(NameKey(name)).map_err(push_failure("the model's part names"))?;
            self.parts.try_push(part.weaken::<Bound>()).map_err(push_failure("the model's parts"))?;
        }
        Ok((PartId(id), part))
    }

    /// Every part, in the order added.
    pub fn parts(&self) -> &[Part] {
        &self.parts
    }

    /// One part.
    pub fn part(&self, id: PartId) -> Result<&Part, ModelError> {
        let at = usize::try_from(id.0).map_err(out_of_range(ModelError::NoPart { id: id.0 }))?;
        self.parts.get(at).ok_or(ModelError::NoPart { id: id.0 })
    }

    fn part_mut(&mut self, id: PartId) -> Result<&mut Part, ModelError> {
        let at = usize::try_from(id.0).map_err(out_of_range(ModelError::NoPart { id: id.0 }))?;
        self.parts.get_mut(at).ok_or(ModelError::NoPart { id: id.0 })
    }

    fn update_part(&mut self, id: PartId, apply: impl FnOnce(Part) -> Part) -> Result<(), ModelError> {
        let part = self.part_mut(id)?;
        *part = apply(*part);
        Ok(())
    }

    /// Move one part: only its placement changes.
    pub fn move_part(&mut self, id: PartId, placement: Placement) -> Result<(), ModelError> {
        self.update_part(id, |p| p.moved_to(placement))
    }

    /// Assign a material role (`ExportOpts::materials[role.0]`) to one part.
    pub fn set_material(&mut self, id: PartId, material: MaterialRole) -> Result<(), ModelError> {
        self.update_part(id, |p| p.with_material(material))
    }

    /// Assign a per-part triangle budget or tessellation override to one part.
    pub fn set_budget(&mut self, id: PartId, budget: PartBudget) -> Result<(), ModelError> {
        budget.validate()?;
        self.update_part(id, |p| p.with_budget(budget))
    }

    /// Assign a per-part semantic UV projection mode (e.g. vertical wood grain on vertical posts
    /// or cylindrical brushed metal on turned barrels/nozzles).
    pub fn set_uv_mode(&mut self, id: PartId, uv_mode: blaze_cad_mesh::UvMode) -> Result<(), ModelError> {
        self.update_part(id, |p| p.with_uv_mode(uv_mode))
    }

    /// Mark a critical feature (keyhole, bevel, mating surface, or detail region) on `id` in
    /// that part's local coordinate frame. Marked features are preserved with extra geometry
    /// during meshing & simplification, checked per feature, and highlighted in the export preview
    /// if they miss tolerance.
    pub fn mark_feature(&mut self, id: PartId, target: FeatureTarget) -> Result<(), ModelError> {
        let part_name = self.part(id)?.name;
        asset::validate_feature_target(part_name, &target)?;
        with alloc = self.alloc {
            self.features.try_reserve(1).map_err(allocation("the model's critical features"))?;
            if !self.feature_names.try_insert((NameKey(part_name), NameKey(target.name)))
                .map_err(push_failure("the model's feature names"))?
            {
                return Err(ModelError::DuplicateFeatureName { part: part_name, feature: target.name });
            }
            self.features.try_push(PartFeature { part: part_name, target })
                .map_err(push_failure("the model's critical features"))?;
        }
        Ok(())
    }

    /// All marked per-feature fidelity targets across the model (pass straight to
    /// `GameAssetOpts { features: model.features(), .. }`).
    pub fn features(&self) -> &[PartFeature] {
        &self.features
    }

    /// Set one part's parent in the exported scene hierarchy (`parent` must have been added before
    /// `id` so the hierarchy is a forest by construction).
    pub fn set_parent(&mut self, id: PartId, parent: Option<PartId>) -> Result<(), ModelError> {
        let part = self.part_mut(id)?;
        if let Some(par) = parent {
            if par.0 >= id.0 {
                return Err(ModelError::Argument {
                    function: "Model::set_parent",
                    arg: "parent",
                    accepted: "a part added earlier than this part",
                });
            }
        }
        *part = part.with_parent(parent);
        Ok(())
    }

    /// Every part where it sits, as one solid.
    pub fn assembly(&mut self) -> Result<Solid<Bound>, ModelError> {
        assemble(&mut self.graph, &self.parts)
    }

    /// Compile the entire assembled model into one [`blaze_cad_field::Tape`] (used for
    /// cross-part assembly-wide SDF contact AO and crevice baking in [`GameAssetOpts::assembly_tape`]).
    pub fn assembly_tape<'t>(&mut self, alloc: Alloc<'t>) -> Result<blaze_cad_field::Tape<'t>, ModelError> {
        let asm = self.assembly()?;
        blaze_cad_field::compile(
            &self.graph,
            asm.id(),
            blaze_cad_field::CompileOpts { detail: blaze_cad_field::Detail::Full, alloc, .. },
        )
        .map_err(ModelError::Compile)
    }

    /// All-pairs interference check across every part in the model, with AABB broad-phase pruning.
    pub fn no_interference(&mut self, o: InterferenceOpts<'_>) -> Result<Checked<AssemblyInterference>, ModelError> {
        no_interference_assembly(&mut self.graph, &self.parts, o)
    }

    /// Restores the model's part list and critical features from immutable snapshot slices
    /// (used by [`ModelTx::rollback`] and [`ModelTx::undo`]; the hash-consed [`Graph`] is
    /// append-only so every existing [`Solid`] id remains valid).
    pub fn restore_snapshot(&mut self, parts: &[Part], features: &[PartFeature]) -> Result<(), ModelError> {
        if parts.len() > usize::try_from(self.most_parts).unwrap_or(usize::MAX) {
            return Err(ModelError::TooManyParts { most: self.most_parts });
        }
        let alloc = self.alloc;
        let mut names = LinearGuard::new(BTreeSet::new(), |set| set.drop_with(alloc));
        let mut feature_names = LinearGuard::new(BTreeSet::new(), |set| set.drop_with(alloc));
        for (i, part) in parts.iter().enumerate() {
            if usize::try_from(part.solid.id().index()).map_or(true, |idx| idx >= self.graph.len())
                || part.parent.is_some_and(|p| usize::try_from(p.0).map_or(true, |idx| idx >= i))
            {
                return Err(ModelError::Argument {
                    function: "Model::restore_snapshot",
                    arg: "parts",
                    accepted: "solid ids in this graph and parents preceding their children",
                });
            }
            part.budget.validate()?;
            if !(with alloc = alloc { names.try_insert(NameKey(part.name)) }).map_err(push_failure("the model's part names"))? {
                return Err(ModelError::DuplicateName { name: part.name });
            }
        }
        for pf in features {
            if !names.contains(&NameKey(pf.part)) {
                return Err(ModelError::UnknownFeaturePart { part: pf.part, feature: pf.target.name });
            }
            asset::validate_feature_target(pf.part, &pf.target)?;
            if !(with alloc = alloc { feature_names.try_insert((NameKey(pf.part), NameKey(pf.target.name))) })
                .map_err(push_failure("the model's feature names"))?
            {
                return Err(ModelError::DuplicateFeatureName { part: pf.part, feature: pf.target.name });
            }
        }
        // Reserve both lists before changing either one. A refused rollback leaves the model intact.
        with alloc = alloc {
            self.parts
                .try_reserve(parts.len().saturating_sub(self.parts.len()))
                .map_err(allocation("the model's parts"))?;
            self.features
                .try_reserve(features.len().saturating_sub(self.features.len()))
                .map_err(allocation("the model's critical features"))?;
            self.parts.clear();
            self.parts.try_extend_from_slice(parts).map_err(allocation("the model's parts"))?;
            self.features.clear();
            self.features.try_extend_from_slice(features).map_err(allocation("the model's critical features"))?;
        }
        replace_linear(&mut self.names, LinearGuard::dismiss(names)).drop_with(alloc);
        replace_linear(&mut self.feature_names, LinearGuard::dismiss(feature_names)).drop_with(alloc);
        Ok(())
    }
}

/// Everything a model is written with, in one `use`.
pub mod prelude {
    pub use blaze_cad_field::{
        AffineOpts, Axis, BendOpts, BezierCurve3, BlendOpts, Bound, BoxOpts, CadError, CapsuleOpts, CircularOpts, CompileOpts,
        ConeOpts, CylinderOpts, Detail, EdgeSelect, EllipsoidOpts, Exact, ExtrudeOpts, GearOpts, Graph, GraphOpts, GuideRail,
        GuidedLoftOpts, GuidedStation, GyroidOpts, HalfSpaceOpts, Inside, Join, LoftContinuity, LoftOpts, MAX_NURBS_DEGREE,
        MirrorOpts, NurbsCurve3, OffsetOpts, Outside, Placement, Profile, ProfileOpts, ProfileWithHoles, RadiusProfile,
        RadiusStop, RailPoint, RepeatOpts, RevolveOpts, RoundOpts, ScaleOpts, ShellOpts, Solid, SphereOpts, Station,
        SuperellipsoidOpts, SweepCrossSection, SweepFrame, SweepFramesOpts, TaperOpts, Text3dOpts, ThreadOpts, ThreadProfile,
        TorusOpts, TwistOpts, VariableBlendOpts, VariableOffsetOpts, clamped_uniform_knots, gear_outer_radius,
        gear_pitch_radius, gear_root_radius,
    };
    pub use blaze_cad_picture::{
        Cc0PackView, DenoiseOpts, EnvironmentPreset, GBufferPixel, HighlightStyle, MaterialLook, MaterialMaps, MeshHighlight,
        MeshNormalSource, MeshPictureOpts, MeshScenePart, PbrOpts, PbrRenderParams, PictureDiff, PictureOpts, PreparedMeshScene,
        PreparedMeshSceneRef, Projection, QuadOpts, QuadView, RenderMode, Shading, SmartMaterial, StripLight, StudioOpts,
        SurfaceMasks, TextureMap, TextureView, ToneMap, View, Wireframe, ZebraOpts, compose_grid, compose_side_by_side,
        diff_pictures, finish_pbr_frame, quad_preview, quad_view,
    };
    pub use blaze_pbr::{OwnedTexture, ProceduralKind, SurfacePbr, SynthesizedPack, synthesize_cc0_pack};
    pub use blaze_units::{Angle, Area, Density, Length, Mass, Volume};

    pub use crate::Shown;
    pub use crate::{
        AlignAnchor, AlignAxis, Anisotropy, AssemblyInterference, AssetBakeOpts, AssetFidelityPolicy, AssetPreset, AssetReport,
        AttachmentFrame, BakeError, BakeMaskMapOpts, BakeNormalOpts, BakeOpts, BakeSurfaceOpts, BakedImage, BakedMaps,
        BakedTexture, BudgetInput, BudgetStatus, CameraFidelityOpts, CameraFidelityPlant, CameraFidelityReport, CameraLodReport,
        CheckpointId, Clearcoat, ColliderMode, ContactKind, ContactOpts, ContactPair, CreaseProfile, CreaseProfileOpts,
        Curve2dPoint, Decal, DecalLegibility, DecalMaterial, DecalOpts, DecalProjection, DecalSample, DecalShape, DecalSpec,
        DecimatePartOpts, DecimateStats, Decimated, DerivedPanel, DraftFace, DraftOpts, EdgeWearMask, Encoding, ExportLodOpts,
        ExportOpts, ExportStlOpts, Exported, ExportedPart, ExportedStl, FeatureKind, FeatureProtect, FeatureRegion,
        FeatureReport, FeatureSpec, FeatureTarget, FeatureTargetOpts, FeatureZone, FidelityChecked, FidelityFinding,
        FidelityMetrics, FidelityOpts, FidelityReport, FieldTransform, FilletKind, FinishAssignment, FinishSample, FitOpts,
        FlecsError, FlecsOpts, GameAsset, GameAssetOpts, GameCameraPreset, GameCameraRig, GlbPreviewOpts, GlbRenderSet,
        GlbRevisionComparison, GlbRevisionView, GlbViewRender, GridSizing, ImageData, ImageId, InterferenceOpts, LintFinding,
        LintKind, LintOpts, LintPlant, LintReport, LodProjection, MAX_LINT_FINDINGS, MassProperties, Material, MaterialRegion, MaterialRole,
        MaterialRule, MaterialTextures, MeshLimits, MeshPartOpts, MinWallOpts, Model, ModelError, ModelOpts, ModelTx,
        NamedCamera, NormalTexture, OcclusionTexture, OverhangFace, OverhangOpts, PanelOpts, Part, PartBudget, PartDecal,
        PartFeature, PartFeatureReport, PartId, PartMaterialRegion, PartOpts, PartReport, PartSocket, PatternOpts,
        PatternResult, PbrMeshOpts, PbrTextures, PieceCache, PieceCacheOpts, ProjectCurveOpts, ProjectUvError, ProjectUvOpts,
        PublishCheckOpts, PublishFailure, PublishProof, RegionSelector, RoundEdgesOpts, STEEL, STEEL_ONLY, SeamClip, SeamSpec, SeamVisibility,
        SectionMetricsOpts, SectionReport, SectionSvgOpts, SelectedRoundOpts, Sheen, SilhouetteShift, Socket, StlUnit, Stop,
        SurfaceAlphaMode, SurfaceCurve, SurfaceCurvePoint, SurfaceFinish, SurfacePattern, SurfaceRegion, SurfaceRegionOpts,
        SurfaceSweepOpts, SweptSurfaceFeature, TangentOpts, Target, TextureImage, TexturePack, TextureRef, Topology,
        Transmission, TriangleBudget, TrimMode, Up, UvAxis, UvError, UvGrainAxis, UvMapped, UvMode, UvOpts, Verdict, align_part,
        align_to_part, allocate_budgets, assemble, assign_material_regions, attach_tangents, auto_grid, bake_sdf_mask_map,
        bake_sdf_normal_map, bake_sdf_surface, bake_surface_maps, baked_material, build_game_asset, check_camera_fidelity,
        checked_mass_properties, check_mesh_fidelity, check_mesh_fidelity_report, compare_glb_revisions, compute_tangents, contact_graph, crease_profile,
        decal_feature_target, decal_stroke_width, decimate_mesh, derive_panel, draft_angle_check, evaluate_decal,
        evaluate_finish, exact_bounds, export_glb, export_section_svg, export_stl, fill_region_pattern, fits_within,
        flecs_prefab, glb_textured, gyroid, intersect_all, lint_model, lint_model_planted, mass_properties, mesh_part, min_wall,
        mm3, no_interference, no_interference_assembly, overhang_check, parse_svg_path, part_tape, picture,
        picture_exported_scene, picture_mesh, picture_studio, place_on, placed_tape, project_curve_to_surface, project_uvs,
        publish_game_asset, quad_preview_png, quad_preview_solid, read_glb, render_glb_views, resolve_region, round_edges,
        round_selected_edges, section_metrics, snap_to_surface, sweep_on_surface, topology, union_all, unwrap_uvs,
    };
}

/// Lengths in millimetres from three numbers: the commonest spelling of a size.
///
/// Components outside the nanometre grid saturate at the nearest endpoint. NaN maps to zero.
pub fn mm3(x: f64, y: f64, z: f64) -> [Length; 3] {
    [x, y, z].map(|mm| {
        // Largest binary64 millimetre magnitude below 2^63 nanometres.
        if mm.abs() <= 9_223_372_036_854.775 {
            Length::mm(mm)
        } else {
            Length::nm(trunc_i64(mm * 1_000_000.0))
        }
    })
}
