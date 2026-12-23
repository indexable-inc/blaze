//! End-to-end game-asset workflow: scale-aware tessellation defaults ([`AssetPreset`]), per-part
//! and bundle-wide triangle budgets ([`allocate_budgets`], [`PartBudget`], [`TriangleBudget`]),
//! sharper fidelity checks for lost holes and bevels ([`check_mesh_fidelity`]), a structured and
//! human/agent-readable per-part report ([`AssetReport`], [`PartReport`]), GPU-optimized GLB
//! export, and direct preview rendering using the **actual exported meshes** ([`GameAsset::preview`]).

#![blaze::sans_io]

use blaze_cad_field::{CadPlant, Detail, Graph, Name, Placement, Tape};
use blaze_cad_mesh::{
    BakeSurfaceOpts, COS_32_DEGREES, DecimateOpts, Decimated, FeatureProtect, FeatureRegion, FeatureZone,
    FieldTransform, GridSizing, MaterialRole, Mesh, MeshError, MeshLimits, MeshOpts, Meshed, PieceCache,
    ProjectUvOpts, Source, Stop, SurfaceAlphaMode, TangentOpts, Target, UvGrainAxis, UvMode, UvOpts, attach_tangents,
    bake_sdf_surface, decimate, mesh, mesh_cached, project_uvs, topology,
    unwrap_uvs,
};
use blaze_cad_out::{
    Collider, Encoding, FlecsOpts, GlbOpts, Limits, MassFacts, Material, MaterialTextures, Socket, TextureImage,
    TexturePack, Up, glb,
};
use blaze_cad_picture::{
    HighlightStyle, MaterialLook, MaterialMaps, MeshHighlight, MeshPictureOpts, MeshScenePart, PbrOpts, Picture,
    PreparedMeshScene, Shading, View, Wireframe, render_mesh_scene,
};
use blaze_math::Aabb3;
use blaze_own::planted::{NoPlant, Planted, Plants};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::{BTreeSet, Vec}};
use blaze_text::{Put, Show, Writes};
use blaze_units::{Angle, Density, Length};

use crate::check::{put_deg, put_mm};
use crate::export::{ReadyLod, append_colliders, append_lods, export_views, node_transform, prepare_gpu_mesh};
use crate::surface::{
    BakeOpts, BakedMaps, Decal, FinishAssignment, MaterialRegion, assign_material_regions, bake_surface_maps, baked_material,
};
use crate::{
    ColliderMode, ExportLodOpts, FeatureKind, FeatureReport, FeatureTarget, FidelityChecked, FidelityFinding, FidelityOpts,
    ModelError, Part, PartBudget, PartId, STEEL_ONLY, TriangleBudget, Unsettled, Verdict, check_mesh_fidelity_report,
    NameKey, Owned, VecGuard, part_tape, transform_of,
};

fn mesh_range(_: core::num::TryFromIntError) -> MeshError {
    MeshError::OutOfRange
}

/// Scale-aware tessellation and fidelity preset for [`build_game_asset`].
///
/// Instead of hardcoding a fixed millimeter grid (which explodes meter-scale flat walls into
/// hundreds of thousands of triangles), each preset picks a scale-proportional tolerance and
/// dyadic octree grid from each part's own bounding box.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum AssetPreset {
    /// Close-up hero prop or weapon/character piece: tight silhouette (`extent / 600`, clamped to
    /// `0.25..=2.0 mm`), crisp bevel preservation (`max_normal_error = 14°`).
    HeroAsset,
    /// General real-time game prop: balanced silhouette (`extent / 300`, clamped to
    /// `0.5..=4.0 mm`), solid bevel preservation (`max_normal_error = 18°`).
    GameProp,
    /// Large architectural or environment asset (e.g. a cabin, hull, or structure):
    /// (`extent / 200`, clamped to `1.0..=8.0 mm`), clean walls without over-tessellating flat
    /// spans (`max_normal_error = 20°`).
    Environment,
    /// Explicit caller-chosen tolerance and optional smallest feature width.
    Custom {
        tolerance: Length,
        min_feature: Option<Length>,
    },
}

impl AssetPreset {
    /// Resolve the default geometric tolerance for a part with bounding box `bounds`.
    pub fn tolerance_for(self, bounds: &Aabb3) -> Length {
        let extent_mm = if bounds.is_empty() {
            100.0
        } else {
            let d = bounds.hi - bounds.lo;
            let m = d.x.max(d.y).max(d.z);
            if m.is_finite() && m > 0.0 { m * 1000.0 } else { 100.0 }
        };
        match self {
            AssetPreset::HeroAsset => Length::mm((extent_mm / 1200.0).clamp(0.20, 1.0)),
            AssetPreset::GameProp => Length::mm((extent_mm / 800.0).clamp(0.40, 2.0)),
            AssetPreset::Environment => Length::mm((extent_mm / 1000.0).clamp(0.75, 2.5)),
            AssetPreset::Custom { tolerance, .. } => tolerance,
        }
    }

    /// Default crease angle cosine for shading & bevel splits.
    pub const fn default_cos_crease(self) -> f32 {
        match self {
            AssetPreset::HeroAsset => 0.906_307_8,    // cos(25°)
            AssetPreset::GameProp => 0.866_025_4,     // cos(30°)
            AssetPreset::Environment => COS_32_DEGREES, // cos(32°)
            AssetPreset::Custom { .. } => COS_32_DEGREES,
        }
    }

    /// Default normal-error limit for lost-bevel checking.
    pub fn default_max_normal_error(self) -> Angle {
        match self {
            AssetPreset::HeroAsset => Angle::degrees(18.0),
            AssetPreset::GameProp => Angle::degrees(22.0),
            AssetPreset::Environment => Angle::degrees(25.0),
            AssetPreset::Custom { .. } => Angle::degrees(20.0),
        }
    }

    /// Optional explicit minimum feature size carried by [`AssetPreset::Custom`].
    pub const fn min_feature(self) -> Option<Length> {
        match self {
            AssetPreset::Custom { min_feature, .. } => min_feature,
            AssetPreset::HeroAsset | AssetPreset::GameProp | AssetPreset::Environment => None,
        }
    }
}

/// Configuration for automatic per-part hole & bevel fidelity checks during [`build_game_asset`].
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct AssetFidelityPolicy {
    /// Override for bridged-hole tolerance (`None` uses `max(2 × part_tolerance, 2.0 mm)`).
    pub hole_tolerance: Option<Length> = None,
    /// Override for shaved-surface tolerance (`None` uses `max(2 × part_tolerance, 2.0 mm)`).
    pub surface_tolerance: Option<Length> = None,
    /// Override for normal deviation limit (`None` uses the preset's limit).
    pub max_normal_error: Option<Angle> = None,
    /// Override for minimum resolved hole feature (`None` uses `max(4 × part_tolerance, 4.0 mm)`).
    pub min_hole_feature: Option<Length> = None,
    /// Maximum fraction of reference bevel edge length allowed to disappear during decimation.
    pub max_bevel_loss: f64 = 0.45,
    /// Bounded subdivision cap per part (rule 18).
    pub most_subdivisions: u64 = 1 << 18,
}

impl AssetFidelityPolicy {
    pub const DEFAULT: AssetFidelityPolicy = AssetFidelityPolicy {
        hole_tolerance: None,
        surface_tolerance: None,
        max_normal_error: None,
        min_hole_feature: None,
        max_bevel_loss: 0.45,
        most_subdivisions: 1 << 18,
    };
}

/// A [`FeatureTarget`] attached to a named part in a [`build_game_asset`] call or [`crate::Model`].
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct PartFeature {
    pub part: Name,
    pub target: FeatureTarget,
}

impl PartFeature {
    /// Attach `target` to the part named `part`.
    #[inline]
    pub fn new(part: &str, target: FeatureTarget) -> PartFeature {
        PartFeature { part: Name::new(part), target }
    }
}

/// One per-feature fidelity report entry bound to its owning part name.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct PartFeatureReport {
    pub part: Name,
    pub report: FeatureReport,
}

/// A [`MaterialRegion`] attached to a named part in a [`build_game_asset`] call (Priority 7:
/// multi-material continuous shells that survive booleans and simplification).
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct PartMaterialRegion {
    pub part: Name,
    pub region: MaterialRegion,
}

impl PartMaterialRegion {
    /// Attach `region` to the part named `part`.
    #[inline]
    pub fn new(part: &str, region: MaterialRegion) -> PartMaterialRegion {
        PartMaterialRegion { part: Name::new(part), region }
    }
}

/// A surface-conforming [`Decal`] attached to a named part in a [`build_game_asset`] call
/// (Priority 3: vector lettering, stripes, and SVG marks baked directly onto curved shells).
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct PartDecal<'d> {
    pub part: Name,
    pub decal: Decal<'d>,
}

impl<'d> PartDecal<'d> {
    /// Attach `decal` to the part named `part`.
    #[inline]
    pub fn new(part: &str, decal: Decal<'d>) -> PartDecal<'d> {
        PartDecal { part: Name::new(part), decal }
    }
}

/// UV unwrapping and PBR texture baking settings for [`GameAssetOpts::bake`] (Priority 9).
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct AssetBakeOpts {
    /// Square texture atlas resolution in pixels per baked part (e.g. `512` or `1024`).
    pub size: u32 = 512,
    /// Conservative gutter dilation radius in texels to prevent mipmap/bilinear seam bleeding.
    pub gutter_px: u32 = 4,
    /// Bake high-resolution CAD field gradients into the tangent-space normal map.
    pub bake_cad_normals: bool = true,
    /// Tangent-space XY scale baked into the normal map shared by glTF and preview renders.
    pub normal_strength: f64 = 1.0,
}

impl AssetBakeOpts {
    pub const DEFAULT: AssetBakeOpts = AssetBakeOpts {
        size: 512,
        gutter_px: 4,
        bake_cad_normals: true,
        normal_strength: 1.0,
    };
}

/// A named attachment socket / datum attached to a part by name (e.g. `"door.hinge"`,
/// `"light.port"`). Exported to glTF `extras.sockets` and Flecs v4.2 `socket_*` child entities.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct PartSocket<'n> {
    pub part: Name,
    pub name: &'n str,
    pub placement: Placement,
}

impl<'n> PartSocket<'n> {
    #[inline]
    pub fn new(part: &str, name: &'n str, placement: Placement) -> PartSocket<'n> {
        PartSocket { part: Name::new(part), name, placement }
    }
}

/// Opt-in PBR mesh preparation stage for [`build_game_asset`]: semantic metric UV projection,
/// MikkTSpace-compatible orthonormal tangents, and analytic SDF `[AO, Curvature, Cavity, Height]`
/// vertex intelligence baked into `COLOR_0`.
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct PbrMeshOpts {
    /// How local positions map to `TEXCOORD_0` (defaults to 1 m grain-aligned metric box UVs).
    pub uv_mode: UvMode = UvMode::BoxMetric { tile_size: Length::nm(1_000_000_000), grain: UvGrainAxis::Longest },
    /// Compute glTF 2.0 `[tx, ty, tz, w]` `TANGENT` attributes from the projected UVs.
    pub compute_tangents: bool = true,
    /// Bake analytic SDF `[AO, Curvature, Cavity, Height]` into `COLOR_0` (`[u8; 4]`).
    pub bake_sdf_surface: bool = true,
    /// Ambient occlusion probe radius (`None` auto-scales to 6% of part extent, clamped `25..=250 mm`).
    pub ao_radius: Option<Length> = None,
    /// Mean curvature probe radius (`None` auto-scales to `2 × part_tolerance`, clamped `3..=18 mm`).
    pub curvature_radius: Option<Length> = None,
    /// Curvature contrast gain (`1.6` default).
    pub curvature_gain: f64 = 1.6,
    /// Short-range cavity probe radius (`None` auto-scales to `3.5 × part_tolerance`, clamped `5..=32 mm`).
    pub cavity_radius: Option<Length> = None,
    /// What to pack into `COLOR_0.a` (defaults to normalized local height).
    pub alpha_mode: SurfaceAlphaMode = SurfaceAlphaMode::LocalHeight,
}

impl PbrMeshOpts {
    pub const DEFAULT: PbrMeshOpts = PbrMeshOpts {
        uv_mode: UvMode::BoxMetric { tile_size: Length::nm(1_000_000_000), grain: UvGrainAxis::Longest },
        compute_tangents: true,
        bake_sdf_surface: true,
        ao_radius: None,
        curvature_radius: None,
        curvature_gain: 1.6,
        cavity_radius: None,
        alpha_mode: SurfaceAlphaMode::LocalHeight,
    };
}

/// Options for [`build_game_asset`].
#[blaze::args]
#[derive(Clone, Copy)]
pub struct GameAssetOpts<'a, 's, 'm, 'f> {
    /// Allocator for the returned GLB bytes, report, and retained preview meshes.
    pub alloc: Alloc<'a>,
    /// Scratch allocator for tapes, intermediate meshes, simplification maps, and fidelity checks.
    pub scratch: Alloc<'s>,
    /// Scale-aware tessellation & fidelity preset (defaults to [`AssetPreset::GameProp`]).
    pub preset: AssetPreset = AssetPreset::GameProp,
    /// Optional total triangle budget across all parts. Parts with explicit
    /// [`PartBudget::MaxTriangles`] keep their own cap; remaining triangles are allocated across
    /// `Auto`/weighted parts proportionally to geometric complexity (`weight × natural^0.75`).
    pub total_budget: Option<TriangleBudget> = None,
    /// Minimum triangles reserved for any non-trivial part during automatic budget allocation
    /// (unless the part naturally simplifies below this count).
    pub min_part_triangles: u32 = 24,
    /// Material table indexed by each part's [`MaterialRole`].
    pub materials: &'m [Material<'m>] = STEEL_ONLY,
    /// Embedded texture images referenced by [`Material::pbr_textures`] (`ImageId`).
    pub images: &'m [TextureImage<'m>] = &[],
    /// Optional per-feature critical targets (keyholes, bevels, mating surfaces) bound by part
    /// name: preserved with extra geometry during meshing & decimation, checked per feature, and
    /// highlighted in the export preview when any misses tolerance.
    pub features: &'f [PartFeature] = &[],
    /// Optional named attachment sockets attached to parts by name.
    pub sockets: &'f [PartSocket<'f>] = &[],
    /// Optional PBR mesh preparation: metric UVs, tangents, and analytic SDF wear/AO/cavity baking.
    pub pbr_mesh: Option<PbrMeshOpts> = None,
    /// Optional whole-assembly SDF tape (`Model::assembly_tape`): when set alongside `pbr_mesh`,
    /// `bake_sdf_surface` evaluates AO/curvature/cavity against the full assembled model so
    /// neighboring parts cast real contact occlusion and seam crevices onto each other.
    pub assembly_tape: Option<&'f Tape<'f>> = None,
    /// Optional per-part multi-material regions applied before decimation so material boundaries
    /// survive simplification on one continuous shell.
    pub material_regions: &'f [PartMaterialRegion] = &[],
    /// Optional surface-conforming vector decals attached by part name (automatically triggers UV
    /// unwrapping and PBR texture baking on those parts).
    pub decals: &'f [PartDecal<'f>] = &[],
    /// Optional physically-scaled directional finishes and edge wear masks by [`MaterialRole`].
    pub finishes: &'f [FinishAssignment] = &[],
    /// Optional explicit UV + PBR detail baking configuration (`None` bakes only parts that carry
    /// decals or matching finishes; `Some(opts)` bakes every part at `opts.size`).
    pub bake: Option<AssetBakeOpts> = None,
    /// Optional uniform density for mass facts in the GLB.
    pub density: Option<Density> = None,
    /// Coordinate convention of the model (`Up::Z` turned to glTF's Y-up).
    pub up: Up = Up::Z,
    /// Vertex encoding (`Encoding::Float` or `Encoding::Quantized`).
    pub encoding: Encoding = Encoding::Float,
    /// Crease cosine override (`None` uses the preset's default).
    pub cos_crease: Option<f32> = None,
    /// Run Tipsify vertex-cache and vertex-fetch optimization on exported meshes and LODs.
    pub optimize_gpu: bool = true,
    /// Post-transform FIFO vertex cache size for Tipsify.
    pub vertex_cache_size: u32 = 32,
    /// Optional per-part LOD chain settings.
    pub lods: Option<ExportLodOpts> = None,
    /// Optional per-part physics collider mode.
    pub colliders: Option<ColliderMode> = None,
    /// Automatic hole & bevel fidelity check policy (`Some(AssetFidelityPolicy::DEFAULT)` by default).
    pub fidelity: Option<AssetFidelityPolicy> = Some(AssetFidelityPolicy::DEFAULT),
    pub limits: Limits = Limits::SHIPPED,
}

/// How a part's final triangle count compares to its budget.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BudgetStatus {
    /// No triangle budget was set on this part or the asset.
    Unbounded,
    /// Written triangles are within budget with geometric error inside target tolerance.
    WithinBudget,
    /// Decimated down to meet the budget cleanly (`Stop::Reached`).
    AtBudget,
    /// Exceeded budget because further collapses would breach `max_error` (`Stop::ErrorCeiling`).
    OverErrorCeiling,
    /// Exceeded budget because no valid manifold collapse remained (`Stop::NoValidCollapse`).
    OverNoValidCollapse,
}

impl BudgetStatus {
    /// True unless the part exceeded its triangle budget.
    #[inline]
    pub const fn ok(self) -> bool {
        matches!(self, BudgetStatus::Unbounded | BudgetStatus::WithinBudget | BudgetStatus::AtBudget)
    }

    const fn tag(self) -> &'static str {
        match self {
            BudgetStatus::Unbounded => "auto",
            BudgetStatus::WithinBudget => "ok",
            BudgetStatus::AtBudget => "fit",
            BudgetStatus::OverErrorCeiling => "over(err)",
            BudgetStatus::OverNoValidCollapse => "over(topo)",
        }
    }
}

/// Per-part telemetry, budget outcome, topology, and fidelity metrics.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct PartReport {
    pub name: Name,
    pub material: MaterialRole,
    pub meshed_triangles: u32,
    pub written_triangles: u32,
    pub written_vertices: u32,
    pub budget: Option<u32>,
    pub budget_status: BudgetStatus,
    pub tolerance_used: Length,
    pub feature_grid: Length,
    pub simplified_within: Length,
    pub vertex_bound: Length,
    pub lod_count: u32,
    pub collider_hulls: u32,
    /// Exact topological genus (through-holes) of the exported part mesh.
    pub holes: Option<u32>,
    pub fidelity: Option<FidelityChecked>,
}

/// Planted bugs for strict export validation and publish gating, caught by test controls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PublishPlant {
    None,
    /// Silently ignores a [`PartFeature`] whose `part` name does not match any part in the export.
    IgnoreUnknownFeaturePart,
    /// Allows [`AssetReport::check_publish`] to succeed even when fewer feature targets were
    /// checked/passed than requested.
    AllowPartialFeatures,
    /// Allows [`AssetReport::check_publish`] to succeed even when a requested feature target
    /// missed tolerance.
    AllowFailedFeature,
    /// Allows [`AssetReport::check_publish`] to succeed even when a part or bundle exceeded its
    /// triangle budget.
    AllowOverBudget,
}

impl Plants for PublishPlant {}

/// Policy for [`AssetReport::check_publish`], [`GameAsset::check_publish`], and
/// [`publish_game_asset`].
#[blaze::args]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PublishCheckOpts {
    /// Require every part and the bundle total to stay within triangle budgets.
    pub require_budget: bool = true,
    /// Require every part to have been fidelity-checked and return `Verdict::Pass`.
    pub require_fidelity: bool = true,
    /// Require every requested [`PartFeature`] target to have been evaluated and return
    /// `Verdict::Pass` (`checked_features == requested_features && passed_features == requested_features`).
    pub require_all_features: bool = true,
    /// Optional CI guard: refuse publishing if zero critical feature targets were declared.
    pub require_non_empty_features: bool = false,
}

/// Typed refusal returned by [`AssetReport::check_publish`] / [`GameAsset::check_publish`] naming
/// the exact part, feature, budget, or fidelity rule that blocked publishing.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum PublishFailure {
    /// A part (`Some(name)`) or the bundle total (`None`) exceeded its triangle budget.
    BudgetExceeded {
        part: Option<Name>,
        written: u64,
        budget: u32,
        status: BudgetStatus,
    },
    /// Fidelity checking was disabled (`GameAssetOpts::fidelity = None`) while `require_fidelity`
    /// was enabled.
    PartFidelityNotChecked { part: Name },
    /// A part failed its geometric or topological fidelity check.
    PartFidelityFailed { part: Name, finding: FidelityFinding },
    /// A part's fidelity check did not settle (`Verdict::Unknown`).
    PartFidelityUnsettled { part: Name, reason: Unsettled },
    /// Fewer feature targets were checked or passed than were requested.
    FeatureTargetMismatch { requested: u32, checked: u32, passed: u32 },
    /// A requested critical feature target missed its tolerance.
    FeatureFailed { part: Name, feature: Name, kind: FeatureKind, finding: FidelityFinding },
    /// A requested critical feature target did not settle (`Verdict::Unknown`).
    FeatureUnsettled { part: Name, feature: Name, reason: Unsettled },
    /// `PublishCheckOpts::require_non_empty_features` was set, but no feature targets were declared.
    NoFeaturesDeclared,
}

impl Show for PublishFailure {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        match *self {
            PublishFailure::BudgetExceeded { part, written, budget, status } => {
                out.put_str("publish blocked: ");
                match part {
                    Some(name) => {
                        out.put_str("part ");
                        out.put_str(name.as_str());
                    }
                    None => out.put_str("bundle total"),
                }
                out.put_str(" wrote ");
                out.int(written);
                out.put_str(" tris over budget ");
                out.int(budget);
                out.put_str(" (");
                out.put_str(status.tag());
                out.put_byte(b')');
            }
            PublishFailure::PartFidelityNotChecked { part } => {
                out.put_str("publish blocked: fidelity check was not run on part ");
                out.put_str(part.as_str());
            }
            PublishFailure::PartFidelityFailed { part, finding } => {
                out.put_str("publish blocked: part ");
                out.put_str(part.as_str());
                out.put_str(" failed fidelity: ");
                finding.show(out);
            }
            PublishFailure::PartFidelityUnsettled { part, reason } => {
                out.put_str("publish blocked: part ");
                out.put_str(part.as_str());
                out.put_str(" fidelity unsettled: ");
                reason.show(out);
            }
            PublishFailure::FeatureTargetMismatch { requested, checked, passed } => {
                out.put_str("publish blocked: requested ");
                out.int(requested);
                out.put_str(" feature targets, checked ");
                out.int(checked);
                out.put_str(", passed ");
                out.int(passed);
            }
            PublishFailure::FeatureFailed { part, feature, kind, finding } => {
                out.put_str("publish blocked: ");
                out.put_str(part.as_str());
                out.put_byte(b'.');
                out.put_str(feature.as_str());
                out.put_str(" [");
                out.put_str(kind.tag());
                out.put_str("] failed: ");
                finding.show(out);
            }
            PublishFailure::FeatureUnsettled { part, feature, reason } => {
                out.put_str("publish blocked: ");
                out.put_str(part.as_str());
                out.put_byte(b'.');
                out.put_str(feature.as_str());
                out.put_str(" unsettled: ");
                reason.show(out);
            }
            PublishFailure::NoFeaturesDeclared => {
                out.put_str("publish blocked: no critical feature targets were declared");
            }
        }
    }
}

/// Sealed proof minted only by [`AssetReport::check_publish`] / [`GameAsset::check_publish`]
/// certifying that budgets, part fidelity, and every requested feature target passed (rule 74).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PublishProof {
    parts: u32,
    requested_features: u32,
    passed_features: u32,
    written_triangles: u64,
    glb_bytes: u64,
    _sealed: (),
}

impl PublishProof {
    #[inline]
    pub const fn parts(&self) -> u32 {
        self.parts
    }

    #[inline]
    pub const fn requested_features(&self) -> u32 {
        self.requested_features
    }

    #[inline]
    pub const fn passed_features(&self) -> u32 {
        self.passed_features
    }

    #[inline]
    pub const fn written_triangles(&self) -> u64 {
        self.written_triangles
    }

    #[inline]
    pub const fn glb_bytes(&self) -> u64 {
        self.glb_bytes
    }
}

/// Validate a single [`FeatureTarget`]'s spatial region and tolerances upfront so malformed
/// feature specs fail immediately by name instead of silently skipping or exploding meshing.
pub(crate) fn validate_feature_target(part: Name, target: &FeatureTarget) -> Result<(), ModelError> {
    if target.name.as_str().is_empty() {
        return Err(ModelError::InvalidFeatureTarget { part, feature: target.name, reason: "feature name must not be empty" });
    }
    match target.region {
        FeatureRegion::Box(b) => {
            let coords = [b.lo.x, b.lo.y, b.lo.z, b.hi.x, b.hi.y, b.hi.z];
            if !coords.iter().all(|v| v.is_finite()) || b.is_empty() {
                return Err(ModelError::InvalidFeatureTarget {
                    part,
                    feature: target.name,
                    reason: "box region must be finite and non-empty (lo <= hi)",
                });
            }
        }
        FeatureRegion::Ball { center, radius } => {
            if !(center.x.is_finite() && center.y.is_finite() && center.z.is_finite() && radius > Length::ZERO) {
                return Err(ModelError::InvalidFeatureTarget {
                    part,
                    feature: target.name,
                    reason: "ball region must have finite center and radius > 0",
                });
            }
        }
        FeatureRegion::Capsule { a, b, radius } => {
            let coords = [a.x, a.y, a.z, b.x, b.y, b.z];
            if !(coords.iter().all(|v| v.is_finite()) && radius > Length::ZERO) {
                return Err(ModelError::InvalidFeatureTarget {
                    part,
                    feature: target.name,
                    reason: "capsule region must have finite endpoints and radius > 0",
                });
            }
        }
    }
    if matches!(target.max_error, Some(me) if me <= Length::ZERO) {
        return Err(ModelError::InvalidFeatureTarget {
            part,
            feature: target.name,
            reason: "max_error must be greater than zero",
        });
    }
    if matches!(target.min_feature, Some(mf) if mf <= Length::ZERO) {
        return Err(ModelError::InvalidFeatureTarget {
            part,
            feature: target.name,
            reason: "min_feature must be greater than zero",
        });
    }
    if let Some(ang) = target.max_normal_error {
        let rad = ang.as_radians();
        if !(rad > 0.0 && rad < core::f64::consts::PI) {
            return Err(ModelError::InvalidFeatureTarget {
                part,
                feature: target.name,
                reason: "max_normal_error must be strictly between 0 and 180 degrees",
            });
        }
    }
    Ok(())
}

/// Bundle-level report across every part in a [`GameAsset`]. Implements [`Show`] to render a
/// concise, deterministic per-part table + per-feature critical-target table + summary footer.
#[derive(Debug)]
#[blaze::linear]
pub struct AssetReport {
    pub parts: Vec<PartReport>,
    pub features: Vec<PartFeatureReport>,
    /// Number of [`PartFeature`] targets requested on the build call.
    pub requested_features: u32,
    /// Number of requested [`PartFeature`] targets actually evaluated.
    pub checked_features: u32,
    /// Number of evaluated [`PartFeature`] targets that returned `Verdict::Pass`.
    pub passed_features: u32,
    pub total_meshed: u64,
    pub total_written: u64,
    pub total_vertices: u64,
    pub total_budget: Option<u32>,
    pub glb_bytes: u64,
    pub budget_passed: bool,
    pub fidelity_passed: bool,
}

impl<'a> DropWith<Alloc<'a>> for AssetReport {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { parts, features, .. } = self;
        parts.drop_with(alloc);
        features.drop_with(alloc);
    }
}

impl AssetReport {
    /// Strict publish gate: verifies budgets, per-part fidelity, and that EVERY requested feature
    /// target was evaluated and passed (`checked == requested && passed == requested`), minting a
    /// [`PublishProof`] on success or returning the exact typed [`PublishFailure`].
    pub fn check_publish(&self, opts: PublishCheckOpts) -> Result<PublishProof, PublishFailure> {
        self.check_publish_planted(opts, NoPlant)
    }

    /// [`AssetReport::check_publish`] with a planted bug, for the test controls.
    pub fn check_publish_planted(
        &self,
        opts: PublishCheckOpts,
        plant: impl Planted<PublishPlant>,
    ) -> Result<PublishProof, PublishFailure> {
        if opts.require_non_empty_features && self.requested_features == 0 {
            return Err(PublishFailure::NoFeaturesDeclared);
        }
        if opts.require_budget && !plant.has(PublishPlant::AllowOverBudget) {
            for p in self.parts.iter() {
                if !p.budget_status.ok() {
                    return Err(PublishFailure::BudgetExceeded {
                        part: Some(p.name),
                        written: u64::from(p.written_triangles),
                        budget: p.budget.unwrap_or(0),
                        status: p.budget_status,
                    });
                }
            }
            if let Some(tb) = self.total_budget {
                if self.total_written > u64::from(tb) {
                    return Err(PublishFailure::BudgetExceeded {
                        part: None,
                        written: self.total_written,
                        budget: tb,
                        status: BudgetStatus::OverNoValidCollapse,
                    });
                }
            }
        }
        if opts.require_all_features {
            if !plant.has(PublishPlant::AllowFailedFeature) {
                for pf in self.features.iter() {
                    match pf.report.verdict {
                        Verdict::Pass => {}
                        Verdict::Found(finding) => {
                            return Err(PublishFailure::FeatureFailed {
                                part: pf.part,
                                feature: pf.report.name,
                                kind: pf.report.kind,
                                finding,
                            });
                        }
                        Verdict::Unknown(reason) => {
                            return Err(PublishFailure::FeatureUnsettled {
                                part: pf.part,
                                feature: pf.report.name,
                                reason,
                            });
                        }
                    }
                }
            }
            if !plant.has(PublishPlant::AllowPartialFeatures)
                && (self.checked_features != self.requested_features
                    || u32::try_from(self.features.len()) != Ok(self.requested_features)
                    || (!plant.has(PublishPlant::AllowFailedFeature) && self.passed_features != self.requested_features))
            {
                return Err(PublishFailure::FeatureTargetMismatch {
                    requested: self.requested_features,
                    checked: self.checked_features,
                    passed: self.passed_features,
                });
            }
        }
        if opts.require_fidelity {
            for p in self.parts.iter() {
                let Some(fc) = p.fidelity else {
                    return Err(PublishFailure::PartFidelityNotChecked { part: p.name });
                };
                match fc.verdict {
                    Verdict::Pass => {}
                    Verdict::Found(finding) => {
                        if plant.has(PublishPlant::AllowFailedFeature)
                            && matches!(finding, FidelityFinding::FeatureMissed { .. })
                        {
                            continue;
                        }
                        return Err(PublishFailure::PartFidelityFailed { part: p.name, finding });
                    }
                    Verdict::Unknown(reason) => {
                        return Err(PublishFailure::PartFidelityUnsettled { part: p.name, reason });
                    }
                }
            }
        }
        Ok(PublishProof {
            parts: u32::try_from(self.parts.len()).unwrap_or(u32::MAX),
            requested_features: self.requested_features,
            passed_features: self.passed_features,
            written_triangles: self.total_written,
            glb_bytes: self.glb_bytes,
            _sealed: (),
        })
    }
}

impl Show for AssetReport {
    fn show<P: Put + ?Sized>(&self, out: &mut P) {
        out.put_str("part\trole\tmeshed\twritten\tbudget\tstatus\terr_mm\tnorm_deg\tholes\tbevel%\tlods\tfidelity\n");
        for p in self.parts.iter() {
            out.put_str(p.name.as_str());
            out.put_str("\t#");
            out.int(p.material.0);
            out.put_byte(b'\t');
            out.int(p.meshed_triangles);
            out.put_byte(b'\t');
            out.int(p.written_triangles);
            out.put_byte(b'\t');
            match p.budget {
                Some(b) => {
                    out.int(b);
                }
                None => out.put_byte(b'-'),
            }
            out.put_byte(b'\t');
            out.put_str(p.budget_status.tag());
            out.put_byte(b'\t');
            put_mm(out, p.simplified_within.as_nm(), 2);
            out.put_byte(b'\t');
            match p.fidelity {
                Some(fc) => put_deg(out, fc.metrics.max_normal_error.as_microarcsec(), 1),
                None => out.put_byte(b'-'),
            }
            out.put_byte(b'\t');
            match p.holes {
                Some(h) => {
                    out.int(h);
                }
                None => out.put_byte(b'?'),
            }
            out.put_byte(b'\t');
            match p.fidelity.and_then(|fc| fc.metrics.bevel_retention) {
                Some(r) if r.is_finite() => {
                    let pct = crate::trunc_u64(r.clamp(0.0, 2.0) * 100.0 + 0.5);
                    out.int(pct);
                    out.put_byte(b'%');
                }
                Some(_) | None => out.put_byte(b'-'),
            }
            out.put_byte(b'\t');
            out.int(p.lod_count);
            out.put_byte(b'\t');
            match p.fidelity {
                Some(fc) => fc.verdict.show(out),
                None => out.put_str("-"),
            }
            out.put_byte(b'\n');
        }
        out.put_str("TOTAL (");
        out.int(self.parts.len());
        out.put_str(" parts)\tmeshed=");
        out.int(self.total_meshed);
        out.put_str("\twritten=");
        out.int(self.total_written);
        out.put_str("\tvertices=");
        out.int(self.total_vertices);
        out.put_str("\tbudget=");
        match self.total_budget {
            Some(b) => {
                out.int(b);
            }
            None => out.put_byte(b'-'),
        }
        out.put_str("\tglb_bytes=");
        out.int(self.glb_bytes);
        out.put_str("\tbudget_ok=");
        out.put_str(if self.budget_passed { "PASS" } else { "FAIL" });
        out.put_str("\tfidelity=");
        out.put_str(if self.fidelity_passed { "PASS" } else { "FAIL" });
        if self.requested_features > 0 {
            out.put_str("\tfeatures=");
            out.int(self.passed_features);
            out.put_byte(b'/');
            out.int(self.requested_features);
        }
        out.put_byte(b'\n');
        if !self.features.is_empty() {
            out.put_str("FEATURES\tpart\tfeature\tkind\tprotect\ttris\terr_mm\tnorm_deg\tstatus\n");
            for pf in self.features.iter() {
                let r = &pf.report;
                out.put_str("feature\t");
                out.put_str(pf.part.as_str());
                out.put_byte(b'\t');
                out.put_str(r.name.as_str());
                out.put_byte(b'\t');
                out.put_str(r.kind.tag());
                out.put_byte(b'\t');
                out.put_str(match r.protect {
                    FeatureProtect::Critical => "critical",
                    FeatureProtect::Pinned => "pinned",
                });
                out.put_byte(b'\t');
                out.int(r.triangles);
                out.put_byte(b'\t');
                put_mm(out, r.measured_error().as_nm(), 2);
                out.put_byte(b'/');
                put_mm(out, r.max_error.as_nm(), 2);
                out.put_byte(b'\t');
                put_deg(out, r.measured_normal_error.as_microarcsec(), 1);
                out.put_byte(b'/');
                put_deg(out, r.max_normal_error.as_microarcsec(), 1);
                out.put_byte(b'\t');
                r.verdict.show(out);
                out.put_byte(b'\n');
            }
        }
    }
}

/// One exported, GPU-optimized part retained inside [`GameAsset`] for direct mesh previewing.
#[derive(Debug)]
pub struct ExportedPart<'a> {
    pub name: Name,
    pub parent: Option<PartId>,
    pub placement: Placement,
    pub material: MaterialRole,
    pub mesh: Mesh<'a>,
    /// Optional baked PBR texture atlas (`base_colour`, `metallic_roughness`, `normal`) when UV
    /// unwrapping + detail baking ran for this part.
    pub baked: Option<BakedMaps<'a>>,
    /// Dedicated baked material role slot in the exported GLB (when `baked.is_some()`).
    pub baked_role: Option<MaterialRole>,
    /// UV atlas physical density (`texels / metre`) when UVs were unwrapped for this part.
    pub texels_per_metre: Option<f64>,
}

/// Vivid crimson highlight colour for features that missed their fidelity target.
const MISSED_HIGHLIGHT_RGB: [u8; 3] = [245, 42, 68];

/// Cool cyan contour colour for passing critical features in [`GameAsset::preview_fidelity`].
const PASS_OUTLINE_RGB: [u8; 3] = [46, 196, 214];

/// Complete game-asset build output: GLB bytes, structured per-part & per-feature report,
/// retained exported meshes for WYSIWYG preview rendering, and automatic highlight overlays for
/// any marked features that missed tolerance.
pub type GameAsset<'a> = Owned<'a, GameAssetData<'a>>;

/// All six output buffers share the asset's grant. The owner exposes only shared references
/// so callers cannot swap individual buffers between assets backed by different allocators.
#[derive(Debug)]
#[blaze::linear]
pub struct GameAssetData<'a> {
    pub glb: Vec<u8>,
    pub report: AssetReport,
    pub parts: Vec<ExportedPart<'a>>,
    /// Spatial highlight regions for marked features that missed tolerance (drawn automatically by
    /// [`GameAsset::preview`] when `opts.highlights` is empty).
    pub missed_highlights: Vec<MeshHighlight>,
    /// [`GameAsset::preview_fidelity`] draws missed features in crimson, passing features
    /// in cyan and unsettled features in amber.
    pub all_highlights: Vec<MeshHighlight>,
}

impl<'a> DropWith<Alloc<'a>> for GameAssetData<'a> {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        let Self { glb, report, parts, missed_highlights, all_highlights } = self;
        glb.drop_with(alloc);
        report.drop_with(alloc);
        parts.drop_with(alloc);
        missed_highlights.drop_with(alloc);
        all_highlights.drop_with(alloc);
    }
}

/// Distinct, colorblind-friendly deterministic palette for [`GameAsset::preview_part_colors`].
const PART_PALETTE: [[u8; 3]; 10] = [
    [198, 128, 78],  // warm cedar
    [94, 134, 174],  // slate blue
    [122, 168, 108], // pine green
    [196, 166, 86],  // ochre trim
    [156, 118, 168], // muted plum
    [176, 112, 112], // terracotta
    [104, 168, 164], // sea teal
    [164, 156, 146], // warm stone
    [214, 148, 114], // peach timber
    [126, 138, 184], // steel indigo
];

impl GameAsset<'_> {
    /// Total triangles written across every part.
    pub fn triangles(&self) -> u64 {
        self.get().report.total_written
    }

    /// Strict publish gate: requires budgets, per-part fidelity, and every requested feature
    /// target to pass according to `opts`, minting a [`PublishProof`] on success or returning the
    /// exact typed [`PublishFailure`].
    pub fn check_publish(&self, opts: PublishCheckOpts) -> Result<PublishProof, PublishFailure> {
        self.get().report.check_publish(opts)
    }

    /// Return the publishable GLB bytes once [`Self::check_publish`] has minted a [`PublishProof`]
    /// (rule 74: verify once and pass the proof forward).
    #[inline]
    pub fn publish_glb(&self, _proof: PublishProof) -> &[u8] {
        &self.get().glb
    }

    fn scene_parts<'s>(
        &self,
        scratch: Alloc<'s>,
        colors: bool,
        what: &'static str,
    ) -> Result<VecGuard<'s, MeshScenePart<'_>>, ModelError> {
        let mut scene_parts: VecGuard<'_, MeshScenePart<'_>> = VecGuard::new(scratch);
        scene_parts.try_reserve(self.get().parts.len()).map_err(crate::allocation(what))?;
        for (i, p) in self.get().parts.iter().enumerate() {
            scene_parts
                .try_push(MeshScenePart {
                    mesh: p.mesh.view(),
                    parent: p.parent.map(|id| id.0),
                    transform: node_transform(
                        p.placement, p.parent, self.get().parts.get(..i).ok_or(MeshError::OutOfRange)?, |part| part.placement,
                    )?,
                    tint_override: if colors { PART_PALETTE.get(i % PART_PALETTE.len()).copied() } else { None },
                })
                .map_err(crate::push_failure(what))?;
        }
        Ok(scene_parts)
    }

    /// Reconstruct the neutral factors appended by the GLB writer at the retained mesh roles.
    fn baked_palette<'m, 's>(
        &'m self,
        materials: &[Material<'m>],
        scratch: Alloc<'s>,
    ) -> Result<Option<VecGuard<'s, Material<'m>>>, ModelError> {
        if !self.get().parts.iter().any(|p| p.baked.is_some() || p.baked_role.is_some()) {
            return Ok(None);
        }
        let mut palette = VecGuard::new(scratch);
        palette.try_extend_from_slice(materials).map_err(crate::allocation("asset materials"))?;
        let mut next = None;
        for p in self.get().parts.iter() {
            if p.baked.is_some() != p.baked_role.is_some() {
                return Err(ModelError::Argument {
                    function: "baked_palette", arg: "baked_role", accepted: "one role per baked atlas",
                });
            }
            if let (Some(_), Some(role)) = (&p.baked, p.baked_role) {
                let idx = usize::try_from(role.0).map_err(mesh_range)?;
                // Each indexed material occupies at least one byte of the GLB JSON.
                if idx >= self.get().glb.len() || next.is_some_and(|expected| idx != expected) {
                    return Err(ModelError::Argument {
                        function: "baked_palette", arg: "baked_role", accepted: "consecutive atlas roles in GLB order",
                    });
                }
                next = Some(idx + 1);
                while palette.as_slice().len() <= idx {
                    palette.try_push(baked_material(p.name.as_str()))
                        .map_err(crate::push_failure("asset baked materials"))?;
                }
                *palette.as_mut_slice().get_mut(idx).ok_or(MeshError::OutOfRange)? = baked_material(p.name.as_str());
            }
        }
        Ok(Some(palette))
    }

    fn preview_maps<'m, 's>(
        &'m self,
        palette_len: Option<usize>,
        overrides: &[MaterialMaps<'m>],
        scratch: Alloc<'s>,
    ) -> Result<VecGuard<'s, MaterialMaps<'m>>, ModelError> {
        let mut maps = VecGuard::new(scratch);
        if let Some(len) = palette_len {
            maps.try_extend_from_slice(overrides).map_err(crate::allocation("preview maps"))?;
            while maps.as_slice().len() < len {
                maps.try_push(MaterialMaps::NONE).map_err(crate::push_failure("preview maps"))?;
            }
            for p in self.get().parts.iter() {
                if let (Some(baked), Some(role)) = (&p.baked, p.baked_role) {
                    let idx = usize::try_from(role.0).map_err(mesh_range)?;
                    if idx >= overrides.len() {
                        *maps.as_mut_slice().get_mut(idx).ok_or(MeshError::OutOfRange)? = baked.as_material_maps(1.0);
                    }
                }
            }
        }
        Ok(maps)
    }

    /// Render a preview using the **actual exported, decimated, GPU-optimized meshes** at their
    /// real placements and parent hierarchy, shaded with `materials`.
    ///
    /// When `opts.highlights` is empty, any marked critical feature that missed tolerance is
    /// highlighted directly on the exported mesh automatically.
    pub fn preview<'p>(
        &self,
        materials: &[Material<'_>],
        view: View,
        opts: MeshPictureOpts<'p, '_, '_>,
    ) -> Result<Picture<'p>, ModelError> {
        let scene_parts = self.scene_parts(opts.scratch, false, "asset preview parts")?;
        let palette = self.baked_palette(materials, opts.scratch)?;
        let maps = self.preview_maps(palette.as_ref().map(|p| p.as_slice().len()), opts.material_maps, opts.scratch)?;
        let eff_opts = MeshPictureOpts {
            highlights: if opts.highlights.is_empty() { &self.get().missed_highlights } else { opts.highlights },
            material_maps: if palette.is_some() { maps.as_slice() } else { opts.material_maps },
            ..opts
        };
        render_mesh_scene(scene_parts.as_slice(), palette.as_ref().map(VecGuard::as_slice).unwrap_or(materials), view, eff_opts).map_err(ModelError::Picture)
    }

    /// Render a fidelity inspection preview of the **actual exported meshes**. Missed features
    /// have a crimson hatch, passing features a cyan outline and unsettled features an amber
    /// outline. The preview adds a subtle wireframe when `opts.wireframe` is
    /// [`Wireframe::Off`].
    pub fn preview_fidelity<'p>(
        &self,
        materials: &[Material<'_>],
        view: View,
        opts: MeshPictureOpts<'p, '_, '_>,
    ) -> Result<Picture<'p>, ModelError> {
        let wf = match opts.wireframe {
            Wireframe::Off => Wireframe::Overlay { width_px: 0.75, colour: [36, 40, 48] },
            Wireframe::Overlay { .. } | Wireframe::Only { .. } => opts.wireframe,
        };
        let eff_opts = MeshPictureOpts {
            wireframe: wf,
            highlights: if opts.highlights.is_empty() { &self.get().all_highlights } else { opts.highlights },
            ..opts
        };
        self.preview(materials, view, eff_opts)
    }

    /// Build an immutable [`PreparedMeshScene`] (SAH BVH + emissive NEE light table) once from
    /// this asset's exported meshes so multi-view or multi-threaded parallel hosts can call
    /// `PreparedMeshScene::render_pbr_rows` across disjoint image bands without rebuilding the BVH.
    pub fn prepare_pbr_scene<'p>(
        &self,
        materials: &[Material<'_>],
        alloc: Alloc<'p>,
        scratch: Alloc<'_>,
    ) -> Result<PreparedMeshScene<'p>, ModelError> {
        let scene_parts = self.scene_parts(scratch, false, "asset prepared scene parts")?;
        let palette = self.baked_palette(materials, scratch)?;
        let maps = self.preview_maps(palette.as_ref().map(|p| p.as_slice().len()), &[], scratch)?;
        PreparedMeshScene::new(scene_parts.as_slice(), palette.as_ref().map(VecGuard::as_slice).unwrap_or(materials), [168, 178, 192], alloc)
            .and_then(|scene| scene.with_baked_maps(maps.as_slice()))
            .map_err(ModelError::Picture)
    }

    /// Render a photoreal PBR preview using `blaze-pbr` (Cook-Torrance GGX, procedural HDRI IBL,
    /// CC0 PBR texture packs, SDF smart-material wear/grime/dust, soft area shadows, bounce
    /// reflections/refraction, and AgX/ACES tone mapping).
    pub fn preview_pbr<'p>(
        &self,
        materials: &[Material<'_>],
        looks: &[MaterialLook<'_>],
        view: View,
        pbr: PbrOpts,
        supersample: u8,
        alloc: Alloc<'p>,
        scratch: Alloc<'_>,
    ) -> Result<Picture<'p>, ModelError> {
        self.preview(
            materials,
            view,
            MeshPictureOpts {
                alloc,
                scratch,
                shading: Shading::Pbr(pbr),
                material_looks: looks,
                supersample,
                ..
            },
        )
    }

    /// Emit a standalone Flecs v4.2 `.flecs` prefab mirroring this asset's exact part hierarchy,
    /// transforms, mesh indices, material roles (`cc0_pack`), and optional named sockets.
    pub fn export_flecs_prefab<'p>(
        &self,
        materials: &[Material<'_>],
        sockets: &[PartSocket<'_>],
        opts: FlecsOpts<'p, '_, '_>,
    ) -> Result<Owned<'p, Vec<u8>>, ModelError> {
        let alloc = opts.alloc;
        let s = opts.scratch;
        let names = unique_part_index(&self.get().parts, |p| p.name, s)?;
        if sockets.iter().any(|ps| for_part(names.as_slice(), ps.part).is_empty()) {
            return Err(ModelError::Argument { function: "export_flecs_prefab", arg: "sockets", accepted: "an existing part name" });
        }
        let mut all_sockets: VecGuard<'_, Socket<'_>> = VecGuard::new(s);
        let mut sock_ranges: VecGuard<'_, (usize, usize)> = VecGuard::new(s);
        sock_ranges.try_reserve(self.get().parts.len()).map_err(crate::allocation("flecs socket ranges"))?;
        let by_part = part_index(sockets, |ps| ps.part, s)?;
        for ep in self.get().parts.iter() {
            let start = all_sockets.as_slice().len();
            for &(_, j) in for_part(by_part.as_slice(), ep.name) {
                let ps = sockets.get(j).ok_or(MeshError::OutOfRange)?;
                all_sockets
                    .try_push(Socket { name: ps.name, transform: transform_of(&ps.placement) })
                    .map_err(crate::push_failure("flecs sockets"))?;
            }
            sock_ranges.try_push((start, all_sockets.as_slice().len())).map_err(crate::push_failure("flecs socket ranges"))?;
        }

        let mut nodes: VecGuard<'_, blaze_cad_out::Part<'_>> = VecGuard::new(s);
        nodes.try_reserve(self.get().parts.len()).map_err(crate::allocation("flecs nodes"))?;
        for (i, ep) in self.get().parts.iter().enumerate() {
            let (ss, se) = *sock_ranges.as_slice().get(i).ok_or(MeshError::OutOfRange)?;
            nodes
                .try_push(blaze_cad_out::Part {
                    name: ep.name.as_str(),
                    parent: ep.parent.map(|p| p.0),
                    transform: node_transform(
                        ep.placement, ep.parent, self.get().parts.get(..i).ok_or(MeshError::OutOfRange)?, |part| part.placement,
                    )?,
                    mesh: Some(ep.mesh.view()),
                    lods: &[],
                    mass: None,
                    joint: None,
                    collider: None,
                    sockets: all_sockets.as_slice().get(ss..se).ok_or(MeshError::OutOfRange)?,
                })
                .map_err(crate::push_failure("flecs nodes"))?;
        }
        if self.get().report.parts.len() != self.get().parts.len()
            || self.get().report.parts.iter().zip(self.get().parts.iter()).any(|(report, part)| report.name != part.name)
        {
            return Err(ModelError::Argument {
                function: "export_flecs_prefab", arg: "report.parts", accepted: "one report per part in GLB order",
            });
        }
        // Preview can shade absent roles with fallback colours. A prefab has to bind
        // actual named slots, so never emit synthetic copies of the first atlas.
        if self.get().parts.iter().find_map(|p| p.baked_role)
            .is_some_and(|role| usize::try_from(role.0).map_or(true, |idx| idx > materials.len()))
        {
            return Err(ModelError::Argument {
                function: "export_flecs_prefab", arg: "materials", accepted: "the original palette preceding the baked roles",
            });
        }
        let palette = self.baked_palette(materials, s)?;
        let scene = blaze_cad_out::Scene { parts: nodes.as_slice(), materials: palette.as_ref().map(VecGuard::as_slice).unwrap_or(materials), .. };
        let bytes = blaze_cad_out::flecs::flecs_prefab_with_aux_meshes(&scene, opts, |i| {
            // The paired lengths were checked above. Any invalid callback index must
            // overflow the writer's checked mesh count, never emit a partial prefab.
            self.get().report.parts.get(i).map_or((u32::MAX, 1), |report| (report.lod_count, report.collider_hulls))
        }).map_err(ModelError::Flecs)?;
        Ok(Owned::new(bytes, alloc))
    }

    /// Render a preview using the **actual exported meshes** tinted with one distinct colour per
    /// named part (ideal for verifying part boundaries, wireframe density, and budget allocation).
    pub fn preview_part_colors<'p>(&self, view: View, opts: MeshPictureOpts<'p, '_, '_>) -> Result<Picture<'p>, ModelError> {
        let scene_parts = self.scene_parts(opts.scratch, true, "asset preview parts")?;
        let eff_opts = if opts.highlights.is_empty() && !self.get().missed_highlights.is_empty() {
            MeshPictureOpts { highlights: &self.get().missed_highlights, ..opts }
        } else {
            opts
        };
        render_mesh_scene(scene_parts.as_slice(), &[], view, eff_opts).map_err(ModelError::Picture)
    }
}

/// Deterministic budget-allocation input for one part.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct BudgetInput {
    /// Natural triangle count after Phase-1 error-bounded simplification.
    pub natural_triangles: u32,
    /// Optional explicit per-part cap (`PartBudget::MaxTriangles` / `Detailed::max_triangles`).
    pub explicit_cap: Option<u32>,
    /// Relative importance weight (`> 0.0`, default `1.0`).
    pub weight: f32,
}

/// Deterministically allocate a bundle-level `total_budget` across `inputs`.
///
/// - Parts with `explicit_cap` receive `min(natural_triangles, cap)`.
/// - If the resulting total is already `<= total_budget`, every `Auto` part keeps its natural
///   triangle count (zero unnecessary quality loss).
/// - Otherwise, the remaining budget after fixed-cap parts is distributed across `Auto` parts
///   proportionally to `weight × natural^0.75` (sublinear weighting so detailed curved hero parts
///   keep crisp silhouettes while oversized parts compress smoothly), reserving at least
///   `min(natural, min_part_triangles)` per part whenever the remaining budget permits, and never
///   allocating more triangles to a part than its `natural_triangles`.
pub fn allocate_budgets<'a>(
    inputs: &[BudgetInput],
    total_budget: u32,
    min_part_triangles: u32,
    alloc: Alloc<'a>,
) -> Result<Vec<u32>, ModelError> {
    let n = inputs.len();
    if u32::try_from(n).is_err() {
        return Err(ModelError::TooManyParts { most: u32::MAX });
    }
    if inputs.iter().any(|inp| !inp.weight.is_finite() || inp.weight <= 0.0) {
        return Err(ModelError::Argument { function: "allocate_budgets", arg: "weight", accepted: "finite and positive" });
    }
    let mut out = with alloc = alloc { Vec::try_from_elem(0u32, n) }
        .map_err(crate::allocation("budget allocation"))?;
    if let Err(err) = distribute_budgets(inputs, total_budget, min_part_triangles, out.as_mut_slice()) {
        out.drop_with(alloc);
        return Err(err);
    }
    Ok(out)
}

fn distribute_budgets(
    inputs: &[BudgetInput],
    total_budget: u32,
    min_part_triangles: u32,
    out: &mut [u32],
) -> Result<(), ModelError> {
    let mut fixed_sum = 0u64;
    let mut auto_natural_sum = 0u64;
    for (inp, count) in inputs.iter().zip(out.iter_mut()) {
        if let Some(cap) = inp.explicit_cap {
            let take = inp.natural_triangles.min(cap);
            *count = take;
            fixed_sum += u64::from(take);
        } else {
            *count = inp.natural_triangles;
            auto_natural_sum += u64::from(inp.natural_triangles);
        }
    }

    if fixed_sum + auto_natural_sum <= u64::from(total_budget) {
        return Ok(());
    }

    let remaining = total_budget.saturating_sub(u32::try_from(fixed_sum).unwrap_or(u32::MAX));
    // Reserve floors for Auto parts (scaled down proportionally if even the floors exceed remaining).
    let mut floor_sum = 0u64;
    for inp in inputs {
        if inp.explicit_cap.is_none() {
            floor_sum += u64::from(inp.natural_triangles.min(min_part_triangles));
        }
    }
    // The sum of the individually rounded-down floors cannot exceed remaining.
    let mut assigned = 0u32;
    for (inp, count) in inputs.iter().zip(out.iter_mut()) {
        if inp.explicit_cap.is_none() {
            let floor = inp.natural_triangles.min(min_part_triangles);
            // Both factors fit in u32, and scaling down cannot exceed the floor.
            let f = if floor_sum > u64::from(remaining) {
                u32::try_from(u64::from(floor) * u64::from(remaining) / floor_sum).map_err(mesh_range)?
            } else {
                floor
            };
            *count = f;
            assigned += f;
        }
    }

    // Iteratively distribute surplus `remaining - assigned` proportionally to `weight * natural^0.75`,
    // capping each part at `natural_triangles` so leftover slack redistributes cleanly.
    // Each non-final pass assigns at least one triangle. A chain of weighted
    // parts hitting their caps can require more than eight passes.
    while assigned < remaining {
        let mut surplus = remaining - assigned;
        let mut weight_sum = 0.0f64;
        for (inp, count) in inputs.iter().zip(out.iter()) {
            if inp.explicit_cap.is_none() && *count < inp.natural_triangles {
                let w = f64::from(inp.weight);
                let score = w * blaze_math::pow(f64::from(inp.natural_triangles.max(1)), 0.75);
                weight_sum += score;
            }
        }
        if !weight_sum.is_finite() {
            return Err(ModelError::Argument { function: "allocate_budgets", arg: "weight", accepted: "finite weighted sum" });
        }
        if weight_sum <= 0.0 {
            break;
        }
        let mut added_any = false;
        let pool = f64::from(surplus);
        for (inp, count) in inputs.iter().zip(out.iter_mut()) {
            if inp.explicit_cap.is_none() && *count < inp.natural_triangles {
                let w = f64::from(inp.weight);
                let score = w * blaze_math::pow(f64::from(inp.natural_triangles.max(1)), 0.75);
                let share = pool * (score / weight_sum);
                if !share.is_finite() {
                    return Err(ModelError::Argument { function: "allocate_budgets", arg: "weight", accepted: "finite triangle share" });
                }
                let share = u32::try_from(crate::trunc_u64(share.clamp(0.0, f64::from(surplus))))
                    .map_err(mesh_range)?;
                let room = inp.natural_triangles - *count;
                let give = share.min(room);
                if give > 0 {
                    *count += give;
                    assigned += give;
                    surplus -= give;
                    added_any = true;
                }
            }
        }
        if !added_any {
            // Distribute remaining fractional triangles deterministically (+1 each in part order).
            for (inp, count) in inputs.iter().zip(out.iter_mut()) {
                if surplus == 0 {
                    break;
                }
                if inp.explicit_cap.is_none() && *count < inp.natural_triangles {
                    *count += 1;
                    surplus -= 1;
                }
            }
            break;
        }
    }
    Ok(())
}

// Keep source order within each part, including overlapping decals and region rules.
fn part_index<'a, T>(
    items: &[T],
    name: impl Fn(&T) -> Name,
    alloc: Alloc<'a>,
) -> Result<VecGuard<'a, (NameKey, usize)>, ModelError> {
    let mut index = VecGuard::new(alloc);
    index.try_reserve(items.len()).map_err(crate::allocation("asset part index"))?;
    for (i, item) in items.iter().enumerate() {
        index.try_push((NameKey(name(item)), i)).map_err(crate::push_failure("asset part index"))?;
    }
    index.as_mut_slice().sort_unstable_by_key(|&entry| entry);
    Ok(index)
}

fn unique_part_index<'a, T>(
    parts: &[T],
    name: impl Fn(&T) -> Name,
    alloc: Alloc<'a>,
) -> Result<VecGuard<'a, (NameKey, usize)>, ModelError> {
    let names = part_index(parts, name, alloc)?;
    for pair in names.as_slice().windows(2) {
        if let [(key, _), (next, _)] = pair {
            if key == next {
                return Err(ModelError::DuplicateName { name: key.0 });
            }
        }
    }
    Ok(names)
}

fn for_part(index: &[(NameKey, usize)], name: Name) -> &[(NameKey, usize)] {
    let start = index.partition_point(|entry| entry.0 < NameKey(name));
    let end = index.partition_point(|entry| entry.0 <= NameKey(name));
    index.get(start..end).unwrap_or_default()
}

/// Build an entire game asset end to end:
///
/// 0. Strict upfront validation: rejects empty part lists, duplicate part names, unknown/misspelled
///    part names on [`PartFeature`] targets ([`ModelError::UnknownFeaturePart`]), duplicate
///    `(part, feature)` names ([`ModelError::DuplicateFeatureName`]), and invalid feature regions
///    or tolerances ([`ModelError::InvalidFeatureTarget`]).
/// 1. Scale-aware tessellation (`auto_grid`) with per-cell local refinement around marked features.
/// 2. Phase-1 error-bounded QEM decimation, followed by deterministic [`allocate_budgets`] and
///    incremental Phase-2 budget-constrained decimation.
/// 3. GPU Tipsify vertex-cache and vertex-fetch optimization, optional LOD chains, and optional
///    physics collider hulls.
/// 4. Automatic per-part and per-feature fidelity checks ([`check_mesh_fidelity_report`]) and
///    exact Euler genus calculation.
/// 5. glTF 2.0 `.glb` export, full [`AssetReport`], retained previewable meshes, and automatic
///    missed-feature preview highlights.
pub fn build_game_asset<'a, P: Planted<CadPlant>>(
    g: &Graph<'_, P>,
    parts: &[Part],
    o: GameAssetOpts<'a, '_, '_, '_>,
    cache: Option<&mut PieceCache<'_>>,
) -> Result<GameAsset<'a>, ModelError> {
    build_game_asset_planted(g, parts, o, cache, NoPlant)
}

/// Build an asset and enforce [`PublishCheckOpts`] in one call, returning the asset together with
/// its [`PublishProof`] or failing with [`ModelError::PublishRejected`] if any budget, part
/// fidelity check, or requested feature target did not pass.
pub fn publish_game_asset<'a, P: Planted<CadPlant>>(
    g: &Graph<'_, P>,
    parts: &[Part],
    o: GameAssetOpts<'a, '_, '_, '_>,
    publish: PublishCheckOpts,
    cache: Option<&mut PieceCache<'_>>,
) -> Result<(GameAsset<'a>, PublishProof), ModelError> {
    let asset = build_game_asset(g, parts, o, cache)?;
    let proof = asset.check_publish(publish)?;
    Ok((asset, proof))
}

/// [`build_game_asset`] with a planted validation bug, for the test controls.
pub fn build_game_asset_planted<'a, P: Planted<CadPlant>>(
    g: &Graph<'_, P>,
    parts: &[Part],
    o: GameAssetOpts<'a, '_, '_, '_>,
    mut cache: Option<&mut PieceCache<'_>>,
    plant: impl Planted<PublishPlant>,
) -> Result<GameAsset<'a>, ModelError> {
    // Stage 0: strict upfront validation — never silently ignore a misspelled part name, duplicate
    // target, or malformed feature region.
    if parts.is_empty() {
        return Err(ModelError::Argument {
            function: "build_game_asset",
            arg: "parts",
            accepted: "at least one part",
        });
    }
    let s = o.scratch;
    if u32::try_from(parts.len()).map_or(true, |n| n > o.limits.most_parts) {
        return Err(ModelError::Glb(blaze_cad_out::GlbError::TooManyParts { parts: parts.len(), most: o.limits.most_parts }));
    }
    let requested_features = u32::try_from(o.features.len()).map_err(crate::out_of_range(ModelError::Argument {
        function: "build_game_asset", arg: "features", accepted: "a count representable by u32",
    }))?;
    let names = unique_part_index(parts, |p| p.name, s)?;
    let mut feature_names = LinearGuard::new(BTreeSet::new(), |set| set.drop_with(s));
    for pf in o.features {
        if !plant.has(PublishPlant::IgnoreUnknownFeaturePart) && for_part(names.as_slice(), pf.part).is_empty() {
            return Err(ModelError::UnknownFeaturePart { part: pf.part, feature: pf.target.name });
        }
        validate_feature_target(pf.part, &pf.target)?;
        if !(with alloc = s { feature_names.try_insert((NameKey(pf.part), NameKey(pf.target.name))) })
            .map_err(crate::push_failure("asset feature names"))?
        {
            return Err(ModelError::DuplicateFeatureName { part: pf.part, feature: pf.target.name });
        }
    }
    drop(feature_names);
    let features = part_index(o.features, |f| f.part, s)?;
    let regions = part_index(o.material_regions, |r| r.part, s)?;
    let decals = part_index(o.decals, |d| d.part, s)?;
    let sockets = part_index(o.sockets, |p| p.part, s)?;
    for (index, arg) in [(regions.as_slice(), "material_regions"), (decals.as_slice(), "decals"), (sockets.as_slice(), "sockets")] {
        if index.iter().any(|&(key, _)| for_part(names.as_slice(), key.0).is_empty()) {
            return Err(ModelError::Argument { function: "build_game_asset", arg, accepted: "an existing part name" });
        }
    }
    let mut finishes = LinearGuard::new(BTreeSet::new(), |set| set.drop_with(s));
    for fa in o.finishes {
        (with alloc = s { finishes.try_insert(fa.role.0) }).map_err(crate::push_failure("asset finish roles"))?;
    }
    let cos_crease = o.cos_crease.unwrap_or_else(|| o.preset.default_cos_crease());
    if !(-1.0..=1.0).contains(&cos_crease) {
        return Err(ModelError::Argument { function: "build_game_asset", arg: "cos_crease", accepted: "a cosine in [-1, 1]" });
    }
    let default_norm_limit = o
        .fidelity
        .and_then(|fp| fp.max_normal_error)
        .unwrap_or_else(|| o.preset.default_max_normal_error());

    // Stage 1: resolve per-part tessellation settings, per-feature zones, and mesh each part.
    let mut part_tols: VecGuard<'_, Length> = VecGuard::new(s);
    let mut part_grids: VecGuard<'_, GridSizing> = VecGuard::new(s);
    let mut part_max_errs: VecGuard<'_, Option<Length>> = VecGuard::new(s);
    let mut meshes: VecGuard<'_, Meshed<'_>> = VecGuard::new(s);
    let mut part_feats: VecGuard<'_, FeatureTarget> = VecGuard::new(s);
    let mut part_zones: VecGuard<'_, FeatureZone> = VecGuard::new(s);
    let mut feat_ranges: VecGuard<'_, (usize, usize)> = VecGuard::new(s);
    part_tols.try_reserve(parts.len()).map_err(crate::allocation("asset part tolerances"))?;
    part_grids.try_reserve(parts.len()).map_err(crate::allocation("asset part grids"))?;
    part_max_errs.try_reserve(parts.len()).map_err(crate::allocation("asset part ceilings"))?;
    meshes.try_reserve(parts.len()).map_err(crate::allocation("asset meshes"))?;
    feat_ranges.try_reserve(parts.len()).map_err(crate::allocation("asset feature ranges"))?;

    for part in parts {
        part.budget.validate()?;
        let tape = part_tape(g, part, Detail::Full, s)?;
        let bounds = tape.aabb();
        let (tol, min_feat, max_err) = match part.budget {
            PartBudget::Detailed { tolerance, min_feature, max_error, .. } => (
                tolerance.unwrap_or_else(|| o.preset.tolerance_for(&bounds)),
                min_feature.or_else(|| o.preset.min_feature()),
                max_error,
            ),
            PartBudget::Auto | PartBudget::MaxTriangles(_) => (o.preset.tolerance_for(&bounds), o.preset.min_feature(), None),
        };
        let grid = crate::part::checked_grid(&bounds, tol, min_feat)?;
        let f_start = part_feats.as_slice().len();
        for &(_, j) in for_part(features.as_slice(), part.name) {
            let pf = o.features.get(j).ok_or(MeshError::OutOfRange)?;
            let zone = pf.target.to_zone(tol, default_norm_limit);
            part_feats.try_push(pf.target).map_err(crate::push_failure("asset part features"))?;
            part_zones.try_push(zone).map_err(crate::push_failure("asset feature zones"))?;
        }
        let f_end = part_feats.as_slice().len();
        feat_ranges.try_push((f_start, f_end)).map_err(crate::push_failure("asset feature ranges"))?;

        let mopts = MeshOpts {
            alloc: s,
            scratch: s,
            tolerance: tol,
            piece: grid.piece,
            feature: grid.feature,
            zones: part_zones.as_slice().get(f_start..f_end).ok_or(MeshError::OutOfRange)?,
            ..
        };
        let meshed = match cache.as_deref_mut() {
            Some(c) => mesh_cached(&tape, mopts, c),
            None => mesh(&tape, mopts),
        }
        .map_err(ModelError::Mesh)?;
        part_tols.try_push(tol).map_err(crate::push_failure("asset part tolerances"))?;
        part_grids.try_push(grid).map_err(crate::push_failure("asset part grids"))?;
        part_max_errs.try_push(max_err).map_err(crate::push_failure("asset part ceilings"))?;
        meshes.try_push(meshed).map_err(crate::push_failure("asset meshes"))?;
    }

    // Stage 2: Phase-1 decimation (assign per-part multi-material regions first so role borders
    // survive simplification, honor explicit per-part cap, preserve marked feature zones, and
    // eliminate flat/coplanar redundancy).
    let mut decimated: VecGuard<'_, Decimated<'_>> = VecGuard::new(s);
    let mut budget_inputs: VecGuard<'_, BudgetInput> = VecGuard::new(s);
    let mut part_has_regions: VecGuard<'_, bool> = VecGuard::new(s);
    decimated.try_reserve(parts.len()).map_err(crate::allocation("asset phase-1 decimation"))?;
    budget_inputs.try_reserve(parts.len()).map_err(crate::allocation("asset budget inputs"))?;
    part_has_regions.try_reserve(parts.len()).map_err(crate::allocation("asset region flags"))?;

    let mut reg_buf: VecGuard<'_, MaterialRegion> = VecGuard::new(s);
    for (i, (part, m)) in parts.iter().zip(meshes.as_slice().iter()).enumerate() {
        let tol = *part_tols.as_slice().get(i).ok_or(MeshError::OutOfRange)?;
        let cap = part.budget.explicit_cap();
        let (fs, fe) = *feat_ranges.as_slice().get(i).ok_or(MeshError::OutOfRange)?;
        let zones = part_zones.as_slice().get(fs..fe).ok_or(MeshError::OutOfRange)?;
        let target = match cap {
            Some(max_t) => Target::Budget {
                error: tol, max_triangles: max_t, max_error: *part_max_errs.as_slice().get(i).ok_or(MeshError::OutOfRange)?,
            },
            None => Target::Error(tol),
        };
        reg_buf.clear();
        for &(_, j) in for_part(regions.as_slice(), part.name) {
            let pm = o.material_regions.get(j).ok_or(MeshError::OutOfRange)?;
            reg_buf.try_push(pm.region).map_err(crate::push_failure("asset part material regions"))?;
        }
        let has_regs = !reg_buf.as_slice().is_empty();
        part_has_regions.try_push(has_regs).map_err(crate::push_failure("asset region flags"))?;
        let d = if has_regs {
            let tape = part_tape(g, part, Detail::Full, s)?;
            let assigned = assign_material_regions(g, &m.mesh.view(), part.material, Some(&tape), reg_buf.as_slice(), s, s)?;
            let checked_assigned = blaze_cad_mesh::check(
                assigned.view(),
                blaze_cad_mesh::CheckOpts { limits: MeshLimits::SHIPPED, scratch: s },
            ).map_err(blaze_cad_mesh::MeshError::Verify)?;
            let src = Source::Verified(checked_assigned);
            decimate(
                src,
                DecimateOpts { target, cos_crease, zones, limits: MeshLimits::SHIPPED, alloc: s, scratch: s },
            )?
        } else {
            decimate(
                Source::Verified(crate::export::verified_meshed(m)?),
                DecimateOpts { target, cos_crease, zones, limits: MeshLimits::SHIPPED, alloc: s, scratch: s },
            )?
        };
        let nat = d.mesh.view().triangle_count();
        budget_inputs
            .try_push(BudgetInput { natural_triangles: nat, explicit_cap: cap, weight: part.budget.weight() })
            .map_err(crate::push_failure("asset budget inputs"))?;
        decimated.try_push(d).map_err(crate::push_failure("asset phase-1 decimation"))?;
    }

    // Stage 3: Total-budget allocation and incremental Phase-2 decimation continuing directly from
    // the Phase-1 result (50–100× faster than restarting from raw meshed triangles while
    // keeping a sound triangle-inequality Hausdorff bound and hard-pinning `Pinned` features).
    let allocated = match o.total_budget {
        Some(TriangleBudget(total)) => Some(LinearGuard::new(
            allocate_budgets(budget_inputs.as_slice(), total, o.min_part_triangles, s)?,
            |caps| caps.drop_with(s),
        )),
        None => None,
    };
    if let Some(ref alloc_caps) = allocated {
        let mut stage3_zones: VecGuard<'_, FeatureZone> = VecGuard::new(s);
        for (i, current) in decimated.as_mut_slice().iter_mut().enumerate() {
            let cur = current.mesh.view().triangle_count();
            let target_cap = *alloc_caps.get(i).ok_or(MeshError::OutOfRange)?;
            if cur > target_cap {
                let base_err = current.error_bound;
                let rem_max_err = part_max_errs.as_slice().get(i).ok_or(MeshError::OutOfRange)?
                    .map(|ce| Length::nm(ce.as_nm().saturating_sub(base_err.as_nm()).max(0)));
                let (fs, fe) = *feat_ranges.as_slice().get(i).ok_or(MeshError::OutOfRange)?;
                stage3_zones.clear();
                for &z in part_zones.as_slice().get(fs..fe).ok_or(MeshError::OutOfRange)? {
                    let mut z3 = z;
                    if z3.protect == FeatureProtect::Pinned {
                        // Phase 1 already reached `z.max_error`; allow zero extra shape error in
                        // Phase 2 so pinned features strictly keep their original error bound.
                        z3.max_error = Some(Length::ZERO);
                    }
                    stage3_zones.try_push(z3).map_err(crate::push_failure("asset stage-3 feature zones"))?;
                }
                let src = Source::Verified(crate::export::verified_output(current)?);
                let mut d2 = decimate(
                    src,
                    DecimateOpts {
                        target: Target::Budget { error: Length::ZERO, max_triangles: target_cap, max_error: rem_max_err },
                        cos_crease,
                        zones: stage3_zones.as_slice(),
                        limits: MeshLimits::SHIPPED,
                        alloc: s,
                        scratch: s,
                    },
                )?;
                d2.error_bound = Length::nm(base_err.as_nm().checked_add(d2.error_bound.as_nm())
                    .ok_or(blaze_cad_mesh::MeshError::OutOfRange)?);
                *current = d2;
            }
        }
    }

    // Stage 4 & 5: GPU optimization, LODs, colliders, topology, per-part & per-feature fidelity
    // checks, and preview highlight collection.
    let mut exported_parts: VecGuard<'a, ExportedPart<'a>> = VecGuard::new(o.alloc);
    exported_parts.try_reserve(parts.len()).map_err(crate::allocation("asset exported parts"))?;

    let mut ready_lods: VecGuard<'_, ReadyLod<'_>> = VecGuard::new(s);
    let mut lod_ranges: VecGuard<'_, (usize, usize)> = VecGuard::new(s);
    lod_ranges.try_reserve(parts.len()).map_err(crate::allocation("asset lod ranges"))?;

    let mut ready_hulls: VecGuard<'_, Mesh<'_>> = VecGuard::new(s);
    let mut hull_ranges: VecGuard<'_, (usize, usize)> = VecGuard::new(s);
    hull_ranges.try_reserve(parts.len()).map_err(crate::allocation("asset hull ranges"))?;

    let mut part_reports: VecGuard<'a, PartReport> = VecGuard::new(o.alloc);
    part_reports.try_reserve(parts.len()).map_err(crate::allocation("asset part reports"))?;

    let mut feature_reports: VecGuard<'a, PartFeatureReport> = VecGuard::new(o.alloc);
    let mut missed_highlights: VecGuard<'a, MeshHighlight> = VecGuard::new(o.alloc);
    let mut all_highlights: VecGuard<'a, MeshHighlight> = VecGuard::new(o.alloc);

    let mut total_meshed = 0u64;
    let mut total_written = 0u64;
    let mut total_vertices = 0u64;
    let mut all_budgets_ok = true;
    let mut all_fidelity_ok = true;

    let too_many_materials = ModelError::Argument {
        function: "build_game_asset", arg: "materials", accepted: "material and texture counts representable by u32",
    };
    let input_role_count = u32::try_from(o.materials.len()).map_err(crate::out_of_range(too_many_materials))?;
    let mut next_baked_role = input_role_count;
    let mut part_decals_buf: VecGuard<'_, Decal<'_>> = VecGuard::new(s);

    for (i, (part, m)) in parts.iter().zip(meshes.as_slice().iter()).enumerate() {
        let part_index = u32::try_from(i).map_err(mesh_range)?;
        let d = decimated.as_slice().get(i).ok_or(MeshError::OutOfRange)?;
        let tol = *part_tols.as_slice().get(i).ok_or(MeshError::OutOfRange)?;
        let feature_grid = part_grids.as_slice().get(i).ok_or(MeshError::OutOfRange)?.feature;
        let has_regions = *part_has_regions.as_slice().get(i).ok_or(MeshError::OutOfRange)?;
        let base_view = d.mesh.view();
        let verified_base = crate::export::verified_output(d)?;
        let written_tris = base_view.triangle_count();

        let stamp_role = if has_regions { None } else { Some(part.material) };
        // Validate against the input palette before generated atlas roles can mask an invalid ID.
        let invalid = |role: MaterialRole| role.0 >= input_role_count;
        let bad_role = match stamp_role {
            Some(role) => Some(role).filter(|r| invalid(*r)),
            None => base_view.roles().iter().copied().find(|r| invalid(*r)),
        };
        if let Some(role) = bad_role {
            return Err(ModelError::Glb(blaze_cad_out::GlbError::UnknownRole {
                part: part_index, mesh: blaze_cad_out::MeshSlot::Main, role,
            }));
        }
        part_decals_buf.clear();
        for &(_, j) in for_part(decals.as_slice(), part.name) {
            let pd = o.decals.get(j).ok_or(MeshError::OutOfRange)?;
            part_decals_buf.try_push(pd.decal).map_err(crate::push_failure("asset part decals"))?;
        }
        let has_matching_finish = if has_regions {
            base_view.roles().iter().any(|r| finishes.contains(&r.0))
        } else {
            finishes.contains(&part.material.0)
        };
        let should_bake = o.bake.is_some() || !part_decals_buf.as_slice().is_empty() || has_matching_finish;

        let (opt_mesh, baked, baked_role, texels_per_metre) = if should_bake {
            let bake_cfg = o.bake.unwrap_or(AssetBakeOpts::DEFAULT);
            let pre = prepare_gpu_mesh(&base_view, stamp_role, false, o.vertex_cache_size, s, s)?;
            let unwrapped = unwrap_uvs(
                &pre.view(),
                UvOpts {
                    alloc: s,
                    scratch: s,
                    gutter_px: bake_cfg.gutter_px,
                    atlas_size: bake_cfg.size,
                    limits: MeshLimits::SHIPPED,
                    ..
                },
            )?;
            let hi_tape = if bake_cfg.bake_cad_normals {
                Some(part_tape(g, part, Detail::Full, s)?)
            } else {
                None
            };
            let maps = bake_surface_maps(
                &unwrapped.mesh.view(),
                o.materials,
                hi_tape.as_ref(),
                part_decals_buf.as_slice(),
                o.finishes,
                BakeOpts {
                    size: bake_cfg.size,
                    gutter_px: bake_cfg.gutter_px,
                    bake_cad_normals: bake_cfg.bake_cad_normals,
                    normal_strength: bake_cfg.normal_strength,
                    limits: o.limits,
                    alloc: o.alloc,
                    scratch: s,
                },
            )?;
            let brole = MaterialRole(next_baked_role);
            next_baked_role = next_baked_role.checked_add(1).ok_or(too_many_materials)?;
            let opt = prepare_gpu_mesh(&unwrapped.mesh.view(), Some(brole), o.optimize_gpu, o.vertex_cache_size, o.alloc, s)?;
            (opt, Some(maps), Some(brole), Some(unwrapped.texels_per_metre))
        } else {
            let pbr_prepared = if let Some(pm) = o.pbr_mesh {
                // Project after decimation and crease shading so edge collapses cannot stretch a texture across a seam.
                let uv_mode = part.uv_mode.unwrap_or(pm.uv_mode);
                let uvd = project_uvs(&base_view, ProjectUvOpts { mode: uv_mode, alloc: s, scratch: s })?;
                let tanned = if pm.compute_tangents {
                    attach_tangents(&uvd.view(), TangentOpts { alloc: s, scratch: s })?
                } else {
                    uvd
                };
                let baked_v = if pm.bake_sdf_surface {
                    let local_tape = part_tape(g, part, Detail::Full, s)?;
                    let bounds = local_tape.aabb();
                    let ext_mm = if bounds.is_empty() {
                        200.0
                    } else {
                        let dim = bounds.hi - bounds.lo;
                        (dim.x.max(dim.y).max(dim.z) * 1000.0).max(20.0)
                    };
                    let tol_mm = tol.as_mm().max(0.5);
                    let ao_radius = pm.ao_radius.unwrap_or_else(|| Length::mm((ext_mm * 0.06).clamp(25.0, 250.0)));
                    let curvature_radius = pm.curvature_radius.unwrap_or_else(|| Length::mm((tol_mm * 2.0).clamp(3.0, 18.0)));
                    let cavity_radius = pm.cavity_radius.unwrap_or_else(|| Length::mm((tol_mm * 3.5).clamp(5.0, 32.0)));
                    let (bake_tape, local_to_field) = match o.assembly_tape {
                        Some(asm_tape) => (
                            asm_tape,
                            FieldTransform {
                                linear: part.placement.linear().rows,
                                translation: part.placement.shift_m().to_array(),
                            },
                        ),
                        None => (&local_tape, FieldTransform::IDENTITY),
                    };
                    bake_sdf_surface(
                        &tanned.view(),
                        bake_tape,
                        BakeSurfaceOpts {
                            ao_radius,
                            curvature_radius,
                            curvature_gain: pm.curvature_gain,
                            cavity_radius,
                            alpha_mode: pm.alpha_mode,
                            local_to_field,
                            alloc: s,
                            scratch: s,
                            ..
                        },
                    )?
                } else {
                    tanned
                };
                Some(baked_v)
            } else {
                None
            };
            let gpu_input = pbr_prepared.as_ref().map(|m| m.view()).unwrap_or(base_view);
            let opt = prepare_gpu_mesh(&gpu_input, stamp_role, o.optimize_gpu, o.vertex_cache_size, o.alloc, s)?;
            (opt, None, None, None)
        };
        let written_verts = opt_mesh.view().vertex_count();

        let lod_start = ready_lods.as_slice().len();
        if let Some(lo) = o.lods {
            append_lods(
                &mut ready_lods, &verified_base, lo, cos_crease, stamp_role,
                o.optimize_gpu, o.vertex_cache_size, s, "asset lod meshes",
            )?;
        }
        let lod_end = ready_lods.as_slice().len();
        lod_ranges.try_push((lod_start, lod_end)).map_err(crate::push_failure("asset lod ranges"))?;

        let hull_start = ready_hulls.as_slice().len();
        if let Some(mode) = o.colliders {
            append_colliders(&mut ready_hulls, &base_view, &verified_base, mode, s, "asset collider hulls")?;
        }
        let hull_end = ready_hulls.as_slice().len();
        hull_ranges.try_push((hull_start, hull_end)).map_err(crate::push_failure("asset hull ranges"))?;

        let allocated_cap = allocated.as_ref().map(|caps| caps.get(i).copied().ok_or(MeshError::OutOfRange)).transpose()?;
        let effective_budget = part.budget.explicit_cap().or(allocated_cap);
        let budget_status = match effective_budget {
            None => BudgetStatus::Unbounded,
            Some(cap) => {
                if written_tris <= cap {
                    if d.error_bound.as_nm() <= tol.as_nm().saturating_add(1) {
                        BudgetStatus::WithinBudget
                    } else {
                        BudgetStatus::AtBudget
                    }
                } else {
                    match d.stop {
                        Stop::ErrorCeiling => BudgetStatus::OverErrorCeiling,
                        Stop::NoValidCollapse | Stop::Reached => BudgetStatus::OverNoValidCollapse,
                    }
                }
            }
        };
        if !budget_status.ok() {
            all_budgets_ok = false;
        }

        let (fs, fe) = *feat_ranges.as_slice().get(i).ok_or(MeshError::OutOfRange)?;
        let (fidelity, holes) = if let Some(fp) = o.fidelity {
            let err_budget = Length::nm(d.error_bound.as_nm().checked_add(m.vertex_bound.as_nm())
                .ok_or(blaze_cad_mesh::MeshError::OutOfRange)?);
            let padded = Length::nm(err_budget.as_nm().checked_add(Length::mm(1.0).as_nm())
                .ok_or(blaze_cad_mesh::MeshError::OutOfRange)?);
            if tol <= Length::ZERO || i128::from(tol.as_nm()) * 5 > i128::from(i64::MAX) * 2 {
                return Err(ModelError::Mesh(blaze_cad_mesh::MeshError::OutOfRange));
            }
            let default_pos_tol = (tol * 2.5).max(padded).max(Length::mm(2.0));
            let hole_tolerance = fp.hole_tolerance.unwrap_or(default_pos_tol);
            let surface_tolerance = fp.surface_tolerance.unwrap_or(default_pos_tol);
            // Sub-triangle bevel offset probe is at least the mesh's own guaranteed geometric
            // error bound so legal `tol`-bounded chords on fillets are not flagged as lost bevels.
            let bevel_probe_tolerance = Some(err_budget.max(tol));
            let max_normal_error = fp.max_normal_error.unwrap_or_else(|| o.preset.default_max_normal_error());
            // Scale minimum hole subdivision feature to the part's grid/extent so meter-scale
            // parts settle cleanly while still resolving every opening/feature.
            let min_hole_feature = match fp.min_hole_feature {
                Some(feature) => feature,
                None => {
                    let scaled = tol.as_nm().checked_mul(6).ok_or(blaze_cad_mesh::MeshError::OutOfRange)?;
                    (feature_grid * 0.5).max(Length::nm(scaled)).max(Length::mm(4.0))
                }
            };
            let tol_m = tol.as_m();
            let min_bevel_area_m2 = Some((tol_m * 4.0) * (tol_m * 4.0));
            let rep = check_mesh_fidelity_report(
                g,
                part,
                &opt_mesh.view(),
                Some(&m.mesh.view()),
                FidelityOpts {
                    hole_tolerance,
                    surface_tolerance,
                    bevel_probe_tolerance,
                    max_normal_error,
                    min_hole_feature,
                    min_bevel_area_m2,
                    max_bevel_loss: fp.max_bevel_loss,
                    features: part_feats.as_slice().get(fs..fe).ok_or(MeshError::OutOfRange)?,
                    most_subdivisions: fp.most_subdivisions,
                    scratch: s,
                    ..
                },
                s,
            )?;
            let fc = rep.checked;
            if !matches!(fc.verdict, Verdict::Pass) {
                all_fidelity_ok = false;
            }
            let collected = rep.features.iter().try_for_each(|fr| {
                feature_reports
                    .try_push(PartFeatureReport { part: part.name, report: *fr })
                    .map_err(crate::push_failure("asset feature reports"))?;
                let style = match fr.verdict {
                    Verdict::Pass => HighlightStyle::Outline { colour: PASS_OUTLINE_RGB },
                    Verdict::Unknown(_) => HighlightStyle::Outline { colour: [245, 166, 35] },
                    Verdict::Found(_) => HighlightStyle::Missed { colour: MISSED_HIGHLIGHT_RGB },
                };
                let hl = MeshHighlight { part_index, region: fr.region, style };
                if fr.missed() {
                    missed_highlights.try_push(hl).map_err(crate::push_failure("asset missed highlights"))?;
                }
                all_highlights.try_push(hl).map_err(crate::push_failure("asset all highlights"))
            });
            rep.drop_with(s);
            collected?;
            (Some(fc), fc.metrics.holes)
        } else {
            let topo = topology(&opt_mesh.view(), s).map_err(crate::allocation("asset part topology"))?;
            (None, topo.genus)
        };

        total_meshed += u64::from(m.stats.triangles);
        total_written += u64::from(written_tris);
        total_vertices += u64::from(written_verts);

        part_reports
            .try_push(PartReport {
                name: part.name,
                material: part.material,
                meshed_triangles: m.stats.triangles,
                written_triangles: written_tris,
                written_vertices: written_verts,
                budget: effective_budget,
                budget_status,
                tolerance_used: tol,
                feature_grid,
                simplified_within: d.error_bound,
                vertex_bound: m.vertex_bound,
                lod_count: u32::try_from(lod_end - lod_start).map_err(mesh_range)?,
                collider_hulls: u32::try_from(hull_end - hull_start).map_err(mesh_range)?,
                holes,
                fidelity,
            })
            .map_err(crate::push_failure("asset part reports"))?;

        exported_parts
            .try_push(ExportedPart {
                name: part.name,
                parent: part.parent,
                placement: part.placement,
                material: part.material,
                mesh: opt_mesh,
                baked,
                baked_role,
                texels_per_metre,
            })
            .map_err(crate::push_failure("asset exported parts"))?;
    }

    // Stage 6: Build GLB scene from the exact retained exported meshes (using `glb_textured` when
    // any part baked PBR maps, otherwise byte-identical `glb`).
    let (lod_views, hull_views) = export_views(
        ready_lods.as_slice(), ready_hulls.as_slice(), s, "asset lod views", "asset hull views",
    )?;

    let mut all_sockets: VecGuard<'_, Socket<'_>> = VecGuard::new(s);
    let mut sock_ranges: VecGuard<'_, (usize, usize)> = VecGuard::new(s);
    sock_ranges.try_reserve(exported_parts.as_slice().len()).map_err(crate::allocation("asset socket ranges"))?;
    for ep in exported_parts.as_slice().iter() {
        let start = all_sockets.as_slice().len();
        for &(_, j) in for_part(sockets.as_slice(), ep.name) {
            let ps = o.sockets.get(j).ok_or(MeshError::OutOfRange)?;
            all_sockets
                .try_push(Socket { name: ps.name, transform: transform_of(&ps.placement) })
                .map_err(crate::push_failure("asset sockets"))?;
        }
        sock_ranges.try_push((start, all_sockets.as_slice().len())).map_err(crate::push_failure("asset socket ranges"))?;
    }

    let mut nodes: VecGuard<'_, blaze_cad_out::Part<'_>> = VecGuard::new(s);
    nodes.try_reserve(parts.len()).map_err(crate::allocation("asset glb nodes"))?;
    for (i, (ep, m)) in exported_parts.as_slice().iter().zip(meshes.as_slice().iter()).enumerate() {
        let (ls, le) = *lod_ranges.as_slice().get(i).ok_or(MeshError::OutOfRange)?;
        let (hs, he) = *hull_ranges.as_slice().get(i).ok_or(MeshError::OutOfRange)?;
        let (ss, se) = *sock_ranges.as_slice().get(i).ok_or(MeshError::OutOfRange)?;
        let mass = if let Some(d) = o.density {
            let mp = crate::part::checked_mass_properties(&crate::export::verified_meshed(m)?, d)?;
            Some(MassFacts {
                mass: mp.mass.as_kg(),
                centre: mp.centre.map(Length::as_m),
                inertia: mp.inertia,
            })
        } else {
            None
        };
        let hulls = hull_views.as_slice().get(hs..he).ok_or(MeshError::OutOfRange)?;
        let collider = (!hulls.is_empty()).then_some(Collider::Hulls(hulls));
        nodes
            .try_push(blaze_cad_out::Part {
                name: ep.name.as_str(),
                parent: ep.parent.map(|p| p.0),
                transform: node_transform(
                    ep.placement, ep.parent, exported_parts.as_slice().get(..i).ok_or(MeshError::OutOfRange)?, |part| part.placement,
                )?,
                mesh: Some(ep.mesh.view()),
                lods: lod_views.as_slice().get(ls..le).ok_or(MeshError::OutOfRange)?,
                mass,
                joint: None,
                collider,
                sockets: all_sockets.as_slice().get(ss..se).ok_or(MeshError::OutOfRange)?,
            })
            .map_err(crate::push_failure("asset glb nodes"))?;
    }

    let checked_features = u32::try_from(feature_reports.as_slice().len()).map_err(mesh_range)?;
    let passed_features = u32::try_from(
        feature_reports.as_slice()
            .iter()
            .filter(|pf| matches!(pf.report.verdict, Verdict::Pass))
            .count(),
    )
    .map_err(mesh_range)?;
    if checked_features != requested_features || passed_features != requested_features {
        all_fidelity_ok = false;
    }

    let has_any_baked = exported_parts.as_slice().iter().any(|ep| ep.baked.is_some());
    let glb_bytes = if has_any_baked {
        let mut all_mats: VecGuard<'_, Material<'_>> = VecGuard::new(s);
        let mut mat_tex: VecGuard<'_, MaterialTextures> = VecGuard::new(s);
        let mut png_images: VecGuard<'_, &'_ [u8]> = VecGuard::new(s);
        let mut png_alpha = VecGuard::new(s);
        for &mat in o.materials {
            all_mats.try_push(mat).map_err(crate::push_failure("asset materials"))?;
            mat_tex.try_push(MaterialTextures::NONE).map_err(crate::push_failure("asset material textures"))?;
        }
        for ep in exported_parts.as_slice().iter() {
            if let Some(ref baked) = ep.baked {
                let idx_base = u32::try_from(png_images.as_slice().len()).map_err(crate::out_of_range(too_many_materials))?;
                idx_base.checked_add(3).ok_or(too_many_materials)?;
                png_images.try_push(baked.base_colour.get().png.as_slice()).map_err(crate::push_failure("asset pngs"))?;
                png_images.try_push(baked.metallic_roughness.get().png.as_slice()).map_err(crate::push_failure("asset pngs"))?;
                png_images.try_push(baked.normal.get().png.as_slice()).map_err(crate::push_failure("asset pngs"))?;
                let translucent = baked.base_colour.get().rgba.iter().skip(3).step_by(4).any(|&alpha| alpha < 255);
                png_alpha.try_extend_from_slice(&[translucent, false, false])
                    .map_err(crate::allocation("asset texture alpha"))?;
                all_mats
                    .try_push(baked_material(ep.name.as_str()))
                    .map_err(crate::push_failure("asset baked materials"))?;
                mat_tex
                    .try_push(MaterialTextures {
                        base_colour: Some(idx_base),
                        metallic_roughness: Some(idx_base + 1),
                        normal: Some(idx_base + 2),
                        // bake_surface_maps already scaled the tangent-space XY components.
                        normal_scale: 1.0,
                    })
                    .map_err(crate::push_failure("asset material textures"))?;
            }
        }
        let scene = blaze_cad_out::Scene { parts: nodes.as_slice(), materials: all_mats.as_slice(), images: o.images };
        let pack = TexturePack { png_images: png_images.as_slice(), material_textures: mat_tex.as_slice() };
        let opts = GlbOpts { encoding: o.encoding, up: o.up, limits: o.limits, alloc: o.alloc, scratch: s };
        blaze_cad_out::glb::glb_textured_with_alpha(&scene, &pack, opts, png_alpha.as_slice()).map_err(ModelError::Glb)?
    } else {
        let scene = blaze_cad_out::Scene { parts: nodes.as_slice(), materials: o.materials, images: o.images };
        glb(&scene, GlbOpts { encoding: o.encoding, up: o.up, limits: o.limits, alloc: o.alloc, scratch: s })
            .map_err(ModelError::Glb)?
    };

    drop(nodes);

    let total_budget_u32 = o.total_budget.map(|b| b.0);
    if matches!(total_budget_u32, Some(tb) if total_written > u64::from(tb)) {
        all_budgets_ok = false;
    }

    let glb_len = match u64::try_from(glb_bytes.len()) {
        Ok(len) => len,
        Err(err) => {
            glb_bytes.drop_with(o.alloc);
            return Err(mesh_range(err).into());
        }
    };
    let report = AssetReport {
        parts: part_reports.into_vec(),
        features: feature_reports.into_vec(),
        requested_features,
        checked_features,
        passed_features,
        total_meshed,
        total_written,
        total_vertices,
        total_budget: total_budget_u32,
        glb_bytes: glb_len,
        budget_passed: all_budgets_ok,
        fidelity_passed: all_fidelity_ok,
    };

    let data = GameAssetData {
        glb: glb_bytes,
        report,
        parts: exported_parts.into_vec(),
        missed_highlights: missed_highlights.into_vec(),
        all_highlights: all_highlights.into_vec(),
    };
    Ok(Owned::new(data, o.alloc))
}
