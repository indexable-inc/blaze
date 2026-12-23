//! Blaze's pure `#![no_std]` sans-IO CAD standard library facade (`bstd::cad`).
//!
//! Opt in via `blaze-std` features so programs that do not touch CAD pay zero compile cost:
//! - `cad`: core modeling, fields, verified meshes, regions, surface decals/finishes, design checks,
//!   GLB/STL/SVG/PNG export, PBR studio pictures, and game-asset packaging.
//! - `cad-print`: adds [`print`] (`blaze-cad-print`: 18 printer profiles, 9 materials, M2..M6
//!   heat-set inserts, 9-check deterministic DFM audit, multi-objective `auto_orient`, and
//!   per-face severity heatmap PNG rendering).
//! - `cad-cloth`: adds [`cloth`] (`blaze-cad-cloth`: parametric garment drafting, deterministic
//!   XPBD/isometric-bending shell physics, body + CAD solid collision, and skinned glTF export).
//!
//! # Layout
//!
//! | module | what |
//! |---|---|
//! | [`field`] | Implicit SDF/CSG kernel (`blaze-cad-field`): `Graph`, `Solid`, `Tape`, SIMD/interval/grad evaluators |
//! | [`mesh`] | Verified triangle meshes (`blaze-cad-mesh`): contouring, QEF/decimation, UV/tangents, hulls, mass integrals |
//! | [`region`] | Surface-anchored regions, derived panels, curve projection, surface sweeps & selective edge rounding |
//! | [`surface`] | Surface vector decals, multi-material regions, directional finishes, edge wear & PBR texture baking |
//! | [`check`] | Three-way verified design & DFM checks (`min_wall`, `no_interference`, `fits_within`, `overhang_check`, `draft_angle_check`) |
//! | [`out`] | Deterministic binary glTF 2.0 (`.glb`), binary STL, 2D vector SVG, Flecs prefab & PNG codecs |
//! | [`picture`] | Deterministic interval-marched SDF & PBR mesh studio renderer + image diff/grid composition |
//! | [`pbr`] | Cook-Torrance GGX microfacet BRDF, AgX/ACES tonemap, procedural HDRI IBL & smart materials |
//! | [`asset`] | Scale-aware game-asset presets, triangle budgets, fidelity gates & GLB revision checks |
//! | [`print`] | (`cad-print`) 3D-printing DFM audit, printer/material/insert catalogs, `auto_orient` & heatmaps |
//! | [`cloth`] | (`cad-cloth`) Parametric garment CAD, XPBD cloth simulation & skinned glTF 2.0 export |
//! | [`prelude`] | Curated single-`use` modeling surface |

#![blaze::sans_io]

pub use blaze_cad::{
    ColliderMode, DecimatePartOpts, ExportLodOpts, ExportOpts, ExportStlOpts, Exported, ExportedStl, LodProjection,
    MassProperties, MeshPartOpts, Model, ModelError, ModelOpts, Part, PartBudget, PartCount, PartId, PartOpts,
    RoundEdgesOpts, STEEL, STEEL_ONLY, SectionSvgOpts, Shown, TriangleBudget, assemble, decimate_mesh, export_glb,
    export_section_svg, export_stl, gyroid, intersect_all, mass_properties, mesh_part, mm3, part_tape, picture as render_part,
    picture_exported_scene, picture_mesh, picture_studio, placed, placed_tape, round_edges, transform_of, union_all,
};

/// Implicit SDF/CSG kernel (`blaze-cad-field`).
pub use blaze_cad_field as field;

/// Verified triangle meshes, contouring, decimation, UVs, hulls & mass integrals (`blaze-cad-mesh`).
pub use blaze_cad_mesh as mesh;

/// Deterministic glTF 2.0, binary STL, 2D SVG, Flecs prefab & PNG writers/readers (`blaze-cad-out`).
pub use blaze_cad_out as out;

/// Deterministic SDF & PBR mesh studio renderer and picture diff tools (`blaze-cad-picture`).
pub use blaze_cad_picture as picture;

/// Standalone `#![no_std]` GGX BRDF, AgX/ACES tonemapping, IBL & procedural PBR library (`blaze-pbr`).
pub use blaze_pbr as pbr;

/// Deterministic 9-check 3D printing DFM, printer/material/insert tables, `auto_orient` & heatmaps (`blaze-cad-print`).
#[cfg(feature = "cad-print")]
pub use blaze_cad_print as print;

/// Parametric garment CAD, XPBD continuum shell physics & skinned glTF 2.0 export (`blaze-cad-cloth`).
#[cfg(feature = "cad-cloth")]
pub use blaze_cad_cloth as cloth;

/// Surface-anchored regions, attachment frames, derived panels, sweeps & selective rounding.
pub mod region {
    pub use blaze_cad::{
        AttachmentFrame, Curve2dPoint, DerivedPanel, FilletKind, PanelOpts, PatternOpts, PatternResult, ProjectCurveOpts,
        RegionSelector, SelectedRoundOpts, SurfaceCurve, SurfaceCurvePoint, SurfacePattern, SurfaceRegion, SurfaceRegionOpts,
        SurfaceSweepOpts, SweptSurfaceFeature, TrimMode, derive_panel, fill_region_pattern, project_curve_to_surface,
        resolve_region, round_selected_edges, snap_to_surface, sweep_on_surface,
    };
}

/// Surface decals, multi-material regions, directional finishes, edge wear & deterministic PBR baking.
pub mod surface {
    pub use blaze_cad::{
        BakeOpts, BakedMaps, BakedTexture, Decal, DecalMaterial, DecalOpts, DecalProjection, DecalSample, DecalShape,
        EdgeWearMask, FinishAssignment, FinishSample, MAX_SVG_SEGMENTS, MaterialRegion, MaterialRule, SeamClip, SurfaceFinish,
        SvgPath2D, SvgSegment, assign_material_regions, bake_surface_maps, baked_material, decal_feature_target,
        decal_stroke_width, evaluate_decal, evaluate_decal_with_footprint, evaluate_finish, parse_svg_path, svg_path_sd,
    };
}

/// Three-way verified geometric, assembly, additive overhang, and molding draft-angle checks.
pub mod check {
    pub use blaze_cad::{
        AssemblyInterference, CHECK_SCHEMA, CheckKey, CheckKind, Checked, DraftFace, DraftOpts, FeatureKind, FeatureReport,
        FeatureSpec, FeatureTarget, FeatureTargetOpts, FidelityChecked, FidelityFinding, FidelityMetrics, FidelityOpts,
        FidelityReport, FitOpts, Interference, InterferenceOpts, MinWallOpts, Overhang, OverhangFace, OverhangOpts, ThinWall,
        Unsettled, Verdict, check_mesh_fidelity, check_mesh_fidelity_report, draft_angle_check, fits_within, min_wall,
        no_interference, no_interference_assembly, overhang_check,
    };
}

/// Game-asset packaging, triangle budgets, camera-fidelity gates & GLB revision comparison.
pub mod asset {
    pub use blaze_cad::{
        AssetBakeOpts, AssetFidelityPolicy, AssetPreset, AssetReport, BudgetInput, BudgetStatus, CameraFidelityOpts,
        CameraFidelityReport, CameraLodReport, DecalLegibility, DecalSpec, ExportedPart, GameAsset, GameAssetOpts,
        GameCameraPreset, GameCameraRig, GlbPreviewOpts, GlbRenderSet, GlbRevisionComparison, GlbRevisionView, GlbViewRender,
        NamedCamera, PartDecal, PartFeature, PartFeatureReport, PartMaterialRegion, PartReport, PartSocket, PbrMeshOpts,
        PublishCheckOpts, PublishFailure, PublishProof, SeamSpec, SeamVisibility, SilhouetteShift, allocate_budgets,
        build_game_asset, check_camera_fidelity, compare_glb_revisions, publish_game_asset, render_glb_views,
    };
}

/// Single-`use` CAD modeling prelude (units, fields, parts, checks, export, rendering, and opt-in
/// `cad-print` / `cad-cloth` core entry points).
pub mod prelude {
    pub use blaze_cad::prelude::{
        Angle, Area, AssemblyInterference, AssetPreset, AssetReport, Axis, BlendOpts, Bound, BoxOpts, CadError, CapsuleOpts,
        ColliderMode, CompileOpts, ConeOpts, CylinderOpts, Density, Detail, DraftOpts, EdgeSelect, EllipsoidOpts, Encoding,
        EnvironmentPreset, Exact, ExportOpts, ExportStlOpts, ExtrudeOpts, FeatureTarget, FitOpts, GameAsset, GameAssetOpts,
        Graph, GraphOpts, GyroidOpts, HalfSpaceOpts, InterferenceOpts, Length, LoftOpts, Mass, MassProperties, Material,
        MaterialRole, MeshLimits, MeshPartOpts, MinWallOpts, Model, ModelError, ModelOpts, OffsetOpts, OverhangOpts, Part,
        PartBudget, PartId, PartOpts, PieceCache, PieceCacheOpts, Placement, Profile, ProfileOpts, Projection, RenderMode,
        RevolveOpts, RoundEdgesOpts, RoundOpts, STEEL, STEEL_ONLY, ScaleOpts, SectionSvgOpts, Shading, ShellOpts, Shown, Solid,
        SphereOpts, StlUnit, StudioOpts, ToneMap, TorusOpts, TriangleBudget, TwistOpts, Up, Verdict, View, Volume, assemble,
        build_game_asset, draft_angle_check, export_glb, export_section_svg, export_stl, fits_within, gyroid, intersect_all,
        mass_properties, mesh_part, min_wall, mm3, no_interference, no_interference_assembly, overhang_check, picture,
        picture_mesh, picture_studio, round_edges, union_all,
    };

    #[cfg(feature = "cad-print")]
    pub use blaze_cad_print::{
        BedPlacement, COLOR_FAIL, COLOR_PASS, COLOR_WARN, DfmOpts, DfmReport, DfmSeverity, FaceAudit, FaceIssue,
        HEAT_SET_INSERTS, HeatSetInsertSpec, HeatmapOpts, InsertSize, MATERIALS, MaterialId, MaterialProfile, OrientOpts,
        OrientResult, OrientWeights, PRINTERS, PrintError, PrintLimits, PrintProcess, PrinterId, PrinterProfile,
        audit_assembly_dfm, audit_clearance_assembly_sdf, audit_dfm, audit_dfm_oriented, audit_dfm_verified,
        audit_min_wall_sdf, auto_orient, classify_faces, classify_faces_oriented, find_material, find_printer,
        heat_set_insert, material_profile, printer_profile, render_heatmap_png, render_heatmap_rgba,
    };

    #[cfg(feature = "cad-cloth")]
    pub use blaze_cad_cloth::{
        BodySloper, ClothMesh, Fabric, GarmentMesh, PanelKind, PanelSpec, PatternSet, SeamSpec, SimReport, SolverOpts,
        UnifiedCollider, build_cloth_mesh, export_pattern_svg, seam_ease_check, simulate_garment, write_skinned_glb,
    };
}
