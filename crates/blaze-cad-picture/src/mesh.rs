//! Deterministic BVH-accelerated preview renderer for exported triangle meshes and multi-part
//! scenes (`render_mesh`, `render_mesh_scene`).
//!
//! Renders the ACTUAL exported triangles (with their per-part transforms, parent hierarchy,
//! `MaterialRole` PBR colours/roughness/metallic, interpolated vertex normals or flat geometric
//! normals, studio 3-point lighting with BVH ray-traced shadows and Fibonacci-hemisphere AO,
//! and screen-space-consistent anti-aliased wireframe overlays).
//!
//! Nothing allocates through `Global`, BVH walks use explicit stacks, PBR recursion is bounded
//! to eight secondary bounces, and every
//! BVH split, tie-break and hemisphere AO direction is fixed and deterministic (rule 25).

#![blaze::sans_io]

use core::f64::math::{fract, rem_euclid};

use blaze_cad_mesh::{FeatureRegion, MeshView};
use blaze_cad_out::{Material, Matrix, Transform};
use blaze_math::{Aabb3, Mat3, Vec3};
use blaze_own::planted::{NoPlant, Planted, Plants};
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap};
use blaze_pbr::{
    Cc0PackView, DenoiseOpts, EnvironmentPreset, GBufferPixel, PostProcessOpts, SmartMaterial, SurfaceMasks, SurfacePbr,
    TextureView, apply_smart_material, apply_tonemap, decode_tangent_normal, denoise_atrous, dominant_light, eval_direct_brdf,
    eval_ibl_with_irradiance, fbm3, fresnel_schlick_roughness, hash2, perturb_normal, post_process_hdr, rnm_blend,
    sample_bilinear, sample_environment, sample_ggx_vndf, sample_hex_tile, sample_triplanar,
    sample_bilinear_normal, sample_bilinear_srgb, sample_hex_tile_normal, sample_hex_tile_srgb, sample_triplanar_normal,
    sample_triplanar_srgb,
};

use crate::shade::{
    RGSS_2X2, ShadeContext, StudioLight, eval_strip_lights, linear_to_srgb, resolve_samples, shade_classic, shade_matcap,
    shade_zebra, srgb_to_linear, studio_lighting,
};
use crate::{Camera, LEAST_STEP, PbrOpts, Picture, PictureBuffers, PictureError, PictureOpts, PictureStats, RenderMode, Shading, StudioOpts, View, slab};

/// Maximum triangles stored in a single BVH leaf.
const LEAF_TRIS: usize = 4;

/// Number of SAH buckets per axis during BVH construction.
const SAH_BINS: usize = 8;

/// One GiB each for expanded BVH geometry and copied texture data. Instances
/// and map slots can repeat the same borrowed input arbitrarily many times.
const MAX_EXPANDED_BYTES: usize = 1 << 30;

#[inline]
fn push<T>(v: &mut cap::Vec<T>, scratch: Alloc<'_>, x: T) -> Result<(), AllocFailure> {
    with alloc = scratch { v.try_push(x) }.map_err(|r| r.why)
}

/// Planted bugs for [`render_mesh_scene_planted`], caught by the test controls.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MeshPicturePlant {
    None,
    /// Ignores each part's transform (renders every part at the identity transform).
    IgnoreTransform,
    /// Ignores the mesh's shading normals even when [`MeshNormalSource::Shading`] is selected.
    FlatOnly,
    /// Ignores [`MeshPictureOpts::highlights`] (never draws missed-feature callouts on the preview).
    IgnoreHighlights,
    /// Ignores [`MeshPictureOpts::material_maps`] (never samples baked base-colour,
    /// metallic-roughness, or tangent-space normal maps).
    IgnoreTextures,
}

impl Plants for MeshPicturePlant {}

/// Which surface normal the mesh preview shades with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MeshNormalSource {
    /// Interpolated vertex normals from the exported mesh's `normals` column (shows exact
    /// game-engine crease splits and smooth-shading artifacts).
    Shading,
    /// Flat per-triangle geometric normal (reveals raw tessellation and bevel faceting).
    Geometric,
}

/// Optional wireframe overlay drawn on the exported triangles.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Wireframe {
    /// Solid surface only.
    Off,
    /// Anti-aliased triangle edges composited over the shaded surface.
    Overlay {
        /// Edge stroke width in screen pixels (typically `0.75..=1.5`).
        width_px: f64,
        /// Edge RGB colour.
        colour: [u8; 3],
    },
    /// Wireframe edges over a flat light/tinted surface for pure topology inspection.
    Only {
        /// Edge stroke width in screen pixels.
        width_px: f64,
        /// Edge RGB colour.
        colour: [u8; 3],
    },
}

/// One renderable part in a multi-part exported scene.
#[derive(Clone, Copy, Debug)]
pub struct MeshScenePart<'a> {
    pub mesh: MeshView<'a>,
    /// Index of the parent part (`< current index`), or `None` for a root node.
    pub parent: Option<u32>,
    /// Local-to-parent (or local-to-world if root) transform.
    pub transform: Transform,
    /// Optional RGB override (e.g. for per-part false-colour or budget heatmap previews).
    pub tint_override: Option<[u8; 3]>,
}

/// Visual highlight style for a spatial feature region on an exported mesh preview.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HighlightStyle {
    /// Failed fidelity target: vivid surface tint with screen-consistent diagonal hazard stripes
    /// and a crisp solid boundary contour so missed keyholes, bevels, or mating surfaces jump out
    /// immediately on any material colour.
    Missed { colour: [u8; 3] },
    /// Passing critical feature: subtle anti-aliased boundary contour showing the protected zone
    /// without obscuring surface shading.
    Outline { colour: [u8; 3] },
}

/// Spatial region on one part of a [`MeshScenePart`] scene to highlight in the export preview.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct MeshHighlight {
    /// Index into the `parts` slice passed to [`render_mesh_scene`].
    pub part_index: u32,
    /// Feature region in that part's local coordinate frame (exact under transforms and parent
    /// hierarchies).
    pub region: FeatureRegion,
    pub style: HighlightStyle,
}

/// Borrowed RGBA8 texture image sampled by [`render_mesh_scene`] (`width × height × 4` bytes,
/// row-major from the top).
#[derive(Clone, Copy, Debug)]
pub struct TextureMap<'a> {
    pub width: u32,
    pub height: u32,
    pub rgba: &'a [u8],
}

impl TextureMap<'_> {
    /// Deterministic clamp-to-edge bilinear sample returning normalized `[r, g, b, a]` in `0.0..=1.0`.
    pub fn sample_bilinear(&self, u: f64, v: f64) -> [f64; 4] {
        self.filter_bilinear::<false>(u, v)
    }

    /// Deterministic clamp-to-edge bilinear sample decoding sRGB RGB texels to linear light before
    /// filtering (alpha stays linear).
    pub(crate) fn sample_srgb_linear_bilinear(&self, u: f64, v: f64) -> [f64; 4] {
        self.filter_bilinear::<true>(u, v)
    }

    fn filter_bilinear<const SRGB: bool>(&self, u: f64, v: f64) -> [f64; 4] {
        let Some((x0, y0, x1, y1, tx, ty)) = self.bilinear_coords(u, v) else {
            return [1.0, 1.0, 1.0, 1.0];
        };
        let p00 = self.texel(x0, y0);
        let p10 = self.texel(x1, y0);
        let p01 = self.texel(x0, y1);
        let p11 = self.texel(x1, y1);
        let wx0 = 1.0 - tx;
        let wy0 = 1.0 - ty;
        let mut out = [0.0f64; 4];
        let corners = p00.into_iter().zip(p10).zip(p01.into_iter().zip(p11));
        for (c, (channel, ((a, b), (d, e)))) in out.iter_mut().zip(corners).enumerate() {
            let linearize = SRGB && c < 3;
            let decode = |v: u8| if linearize { srgb_to_linear(v) } else { f64::from(v) };
            let top = decode(a) * wx0 + decode(b) * tx;
            let bot = decode(d) * wx0 + decode(e) * tx;
            let value = top * wy0 + bot * ty;
            *channel = (if linearize { value } else { value / 255.0 }).clamp(0.0, 1.0);
        }
        out
    }

    #[inline]
    fn bilinear_coords(&self, u: f64, v: f64) -> Option<(u32, u32, u32, u32, f64, f64)> {
        if self.width == 0 || self.height == 0 {
            return None;
        }
        let pixels = u64::from(self.width) * u64::from(self.height);
        if pixels > u64::try_from(self.rgba.len() / 4).unwrap_or(u64::MAX) {
            return None;
        }
        let uc = if u.is_finite() { u.clamp(0.0, 1.0) } else { 0.0 };
        let vc = if v.is_finite() { v.clamp(0.0, 1.0) } else { 0.0 };
        let wf = f64::from(self.width);
        let hf = f64::from(self.height);
        let fx = (uc * wf - 0.5).clamp(0.0, (wf - 1.0).max(0.0));
        let fy = (vc * hf - 0.5).clamp(0.0, (hf - 1.0).max(0.0));
        let x0 = crate::trunc_u32(fx).min(self.width - 1);
        let y0 = crate::trunc_u32(fy).min(self.height - 1);
        let x1 = (x0 + 1).min(self.width - 1);
        let y1 = (y0 + 1).min(self.height - 1);
        let tx = (fx - f64::from(x0)).clamp(0.0, 1.0);
        let ty = (fy - f64::from(y0)).clamp(0.0, 1.0);
        Some((x0, y0, x1, y1, tx, ty))
    }

    #[inline]
    fn texel(&self, x: u32, y: u32) -> [u8; 4] {
        // bilinear_coords proved all four neighbours fit the pixel slice.
        let index = u64::from(y) * u64::from(self.width) + u64::from(x);
        match usize::try_from(index) {
            Ok(i) => match self.rgba.chunks_exact(4).nth(i) {
                Some([r, g, b, a]) => [*r, *g, *b, *a],
                Some(_) | None => [255; 4],
            },
            Err(_) => [255; 4],
        }
    }
}

/// Baked PBR texture maps for one material role, indexed in parallel with `materials: &[Material]`
/// in [`MeshPictureOpts::material_maps`].
#[derive(Clone, Copy, Debug)]
pub struct MaterialMaps<'a> {
    pub base_colour: Option<TextureMap<'a>>,
    pub metallic_roughness: Option<TextureMap<'a>>,
    pub normal: Option<TextureMap<'a>>,
    pub normal_scale: f64,
}

impl MaterialMaps<'_> {
    pub const NONE: MaterialMaps<'static> = MaterialMaps {
        base_colour: None,
        metallic_roughness: None,
        normal: None,
        normal_scale: 1.0,
    };

    fn validate_all(maps: &[MaterialMaps<'_>]) -> Result<(), PictureError> {
        for map in maps {
            if map.normal.is_some() && (!map.normal_scale.is_finite() || map.normal_scale < 0.0) {
                return Err(PictureError::Unbounded);
            }
            for tex in [map.base_colour, map.metallic_roughness, map.normal].into_iter().flatten() {
                crate::frame_pixels(tex.width, tex.height, u64::try_from(tex.rgba.len() / 4).unwrap_or(u64::MAX))?;
            }
        }
        Ok(())
    }
}

impl Default for MaterialMaps<'_> {
    fn default() -> MaterialMaps<'static> {
        MaterialMaps::NONE
    }
}

/// Optional CC0 PBR texture pack + smart-material wear profile attached to a `MaterialRole`
/// index during [`Shading::Pbr`] mesh rendering.
#[derive(Clone, Copy, Debug)]
pub struct MaterialLook<'m> {
    pub textures: Cc0PackView<'m>,
    pub smart: SmartMaterial,
}

impl MaterialLook<'static> {
    pub const NONE: MaterialLook<'static> = MaterialLook { textures: Cc0PackView::NONE, smart: SmartMaterial::NONE };
}

/// Options for [`render_mesh`] and [`render_mesh_scene`].
#[blaze::args]
#[derive(Clone, Copy, Debug)]
pub struct MeshPictureOpts<'a, 's, 'h> {
    /// Where the output picture's pixels and depths live.
    pub alloc: Alloc<'a>,
    /// Where the BVH and transformed triangle table live.
    pub scratch: Alloc<'s>,
    pub most_pixels: u64 = 1 << 26,
    /// Background RGBA for rays that hit nothing.
    pub background: [u8; 4] = [246, 246, 244, 255],
    /// Fallback RGB colour when a triangle's role has no matching [`Material`].
    pub fallback_colour: [u8; 3] = [168, 178, 192],
    /// Lighting model in [`RenderMode::Shaded`].
    pub shading: Shading = Shading::Studio(StudioOpts::DEFAULT),
    /// Visualization mode (`Shaded`, `Normals`, `Depth`, `Matcap`).
    pub mode: RenderMode = RenderMode::Shaded,
    /// Whether to shade with exported interpolated normals or flat geometric normals.
    pub normal_source: MeshNormalSource = MeshNormalSource::Shading,
    /// Optional anti-aliased triangle wireframe overlay.
    pub wireframe: Wireframe = Wireframe::Off,
    /// Optional spatial feature highlights (e.g. missed fidelity targets) rendered directly on
    /// the exported triangles in part-local coordinates.
    pub highlights: &'h [MeshHighlight] = &[],
    /// Optional baked PBR texture & tangent-space normal maps indexed in parallel with `materials`.
    pub material_maps: &'h [MaterialMaps<'h>] = &[],
    /// Optional per-`MaterialRole` CC0 texture packs and smart-material wear/grime profiles
    /// (indexed by `MaterialRole.0`, used by [`Shading::Pbr`]).
    pub material_looks: &'h [MaterialLook<'h>] = &[],
    /// Optional per-part baked tangent-space detail normal maps (indexed by part index, blended
    /// over CC0 micro-normals via RNM in [`Shading::Pbr`]).
    pub part_normal_maps: &'h [Option<TextureView<'h>>] = &[],
    /// Deterministic supersampling per axis: `1` or `2` (2×2 RGSS).
    pub supersample: u8 = 1,
}

/// Render a single exported mesh (in its own frame, identity transform) from `view`.
pub fn render_mesh<'a>(
    mesh: MeshView<'_>,
    materials: &[Material<'_>],
    view: View,
    o: MeshPictureOpts<'a, '_, '_>,
) -> Result<Picture<'a>, PictureError> {
    let part = [MeshScenePart { mesh, parent: None, transform: Transform::IDENTITY, tint_override: None }];
    render_mesh_scene(&part, materials, view, o)
}

/// Render a multi-part exported scene (with transforms, parent hierarchy, and per-role materials)
/// from `view`.
pub fn render_mesh_scene<'a>(
    parts: &[MeshScenePart<'_>],
    materials: &[Material<'_>],
    view: View,
    o: MeshPictureOpts<'a, '_, '_>,
) -> Result<Picture<'a>, PictureError> {
    render_mesh_scene_planted(parts, materials, view, o, NoPlant)
}

/// Immutable, `Copy + Send + Sync` read-only PBR rendering parameters for parallel tile rendering
/// with [`PreparedMeshSceneRef::render_pbr_rows`]. Holds no allocators so it can be shared
/// across worker threads with `#![forbid(unsafe_code)]`.
#[derive(Clone, Copy)]
pub struct PbrRenderParams<'m> {
    pub background: [u8; 4] = [245, 246, 248, 255],
    pub fallback_colour: [u8; 3] = [180, 185, 192],
    pub normal_source: MeshNormalSource = MeshNormalSource::Shading,
    pub supersample: u8 = 2,
    pub material_looks: &'m [MaterialLook<'m>] = &[],
    pub part_normal_maps: &'m [Option<TextureView<'m>>] = &[],
}

impl<'m> PbrRenderParams<'m> {
    fn validate(&self, pbr: &PbrOpts, bounds: Aabb3) -> Result<(), PictureError> {
        // Procedural noise indexes adjacent i64 lattice cells. Ground reaches
        // 14 diagonals at <33 cells/m, smart material detail <372 cells/m.
        // Reserve 4096 cells per metre of bounding-coordinate magnitude.
        if !bounds.is_empty() && (pbr.ground_plane || !self.material_looks.is_empty()) {
            let limit = 2_251_799_813_685_248.0; // 2^63 / 4096
            if bounds.lo.abs().max(bounds.hi.abs()).to_array().iter().any(|v| *v >= limit) {
                return Err(PictureError::Unbounded);
            }
        }
        // A hit can spawn both reflection and transmission children.
        if pbr.reflection_bounces > 8 {
            return Err(PictureError::BadBounces { bounces: pbr.reflection_bounces });
        }
        if ![
            pbr.exposure, pbr.direct_intensity, pbr.ibl_intensity, pbr.ao_strength, pbr.instance_wear,
            pbr.bloom_threshold, pbr.bloom_strength, pbr.vignette, pbr.aperture_radius_mm,
            pbr.focus_distance_m, pbr.atmosphere_haze,
        ].iter().chain(pbr.ground_colour.iter()).all(|v| v.is_finite()) {
            return Err(PictureError::Unbounded);
        }
        // The PBR sampler multiplies dimensions in usize. Prove the product
        // fits the backing slice once per texture, outside the ray loop.
        let check = |tex: &TextureView<'_>| {
            let pixels = u64::from(tex.width) * u64::from(tex.height);
            let most = u64::try_from(tex.pixels.len() / 4).unwrap_or(u64::MAX);
            if pixels == 0 {
                Err(PictureError::Empty { width: tex.width, height: tex.height })
            } else if pixels > most {
                Err(PictureError::TooManyPixels { pixels, most })
            } else {
                Ok(())
            }
        };
        for tex in self.part_normal_maps.iter().flatten() {
            check(tex)?;
        }
        for look in self.material_looks {
            let pack = &look.textures;
            let smart = &look.smart;
            if ![pack.normal_scale, smart.edge_wear, smart.edge_metallic, smart.edge_roughness,
                smart.grime, smart.grime_roughness, smart.dust, smart.macro_variation, smart.macro_scale_m,
                smart.ao_strength].iter().chain(pack.uv_scale.iter()).chain(smart.edge_colour.iter())
                .chain(smart.grime_colour.iter()).chain(smart.dust_colour.iter()).all(|v| v.is_finite())
            {
                return Err(PictureError::Unbounded);
            }
            for tex in [&pack.albedo, &pack.normal, &pack.orm].into_iter().flatten() {
                check(tex)?;
            }
        }
        Ok(())
    }

    /// Extract the read-only, thread-safe PBR parameters from a [`MeshPictureOpts`].
    /// Baked maps are bound by [`PreparedMeshScene::render_pbr_rows`] on the scene itself.
    #[must_use]
    pub const fn from_mesh_opts(o: &MeshPictureOpts<'_, '_, 'm>) -> PbrRenderParams<'m> {
        PbrRenderParams {
            background: o.background,
            fallback_colour: o.fallback_colour,
            normal_source: o.normal_source,
            supersample: o.supersample,
            material_looks: o.material_looks,
            part_normal_maps: o.part_normal_maps,
        }
    }
}

// Byte ranges keep the prepared scene movable and the borrowed view allocator-free.
struct StoredTexture {
    width: u32,
    height: u32,
    bytes: core::ops::Range<usize>,
}

struct StoredMaps {
    textures: [Option<StoredTexture>; 3],
    normal_scale: f64,
}

impl StoredMaps {
    fn view<'a>(&self, pixels: &'a [u8]) -> MaterialMaps<'a> {
        let [base, metallic, normal] = &self.textures;
        let texture = |slot: &Option<StoredTexture>| {
            let tex = slot.as_ref()?;
            Some(TextureMap { width: tex.width, height: tex.height, rgba: pixels.get(tex.bytes.clone())? })
        };
        MaterialMaps {
            base_colour: texture(base), metallic_roughness: texture(metallic), normal: texture(normal), normal_scale: self.normal_scale,
        }
    }
}

/// Prebuilt immutable BVH + emissive light scene for multi-view or multi-threaded tile rendering.
///
/// Built once via [`PreparedMeshScene::new`], then borrowed as a `Copy + Send + Sync`
/// [`PreparedMeshSceneRef`] via [`PreparedMeshScene::as_ref`] so any host scheduler or thread
/// pool can render horizontal bands in parallel with zero BVH rebuilds and zero `unsafe` code,
/// while keeping `blaze-cad-picture` 100% `#![no_std]` sans-IO.
pub struct PreparedMeshScene<'s> {
    bvh: MeshBvh<'s>,
}

/// Read-only, `Copy + Send + Sync` view of a [`PreparedMeshScene`] for parallel band rendering.
#[derive(Clone, Copy)]
pub struct PreparedMeshSceneRef<'a> {
    bvh: MeshBvhRef<'a>,
}

impl<'s> PreparedMeshScene<'s> {
    /// Build the SAH BVH and clustered emissive NEE light table once for `parts`.
    pub fn new(
        parts: &[MeshScenePart<'_>],
        materials: &[Material<'_>],
        fallback_colour: [u8; 3],
        scratch: Alloc<'s>,
    ) -> Result<PreparedMeshScene<'s>, PictureError> {
        let bvh = build_bvh(parts, materials, fallback_colour, scratch, NoPlant)?;
        Ok(PreparedMeshScene { bvh })
    }

    /// Copy default role maps into the scene's allocator. Explicit render-time
    /// entries override the corresponding roles, including [`MaterialMaps::NONE`].
    pub fn with_baked_maps(mut self, maps: &[MaterialMaps<'_>]) -> Result<Self, PictureError> {
        if maps.len() > MAX_EXPANDED_BYTES / core::mem::size_of::<StoredMaps>() {
            return Err(AllocFailure::CapacityOverflow { what: "baked maps", len: 0, additional: maps.len() }.into());
        }
        MaterialMaps::validate_all(maps)?;
        let scratch = self.bvh.buffers.1;
        let buffers = &mut self.bvh.buffers.0;
        buffers.maps.clear();
        buffers.pixels.clear();
        for map in maps {
            let mut textures = [None, None, None];
            for (slot, source) in textures.iter_mut().zip([map.base_colour, map.metallic_roughness, map.normal]) {
                if let Some(tex) = source {
                    let start = buffers.pixels.len();
                    let len = crate::idx(tex.width).checked_mul(crate::idx(tex.height))
                        .and_then(|n| n.checked_mul(4)).ok_or(PictureError::Unbounded)?;
                    if len > MAX_EXPANDED_BYTES.saturating_sub(start) {
                        return Err(AllocFailure::CapacityOverflow { what: "baked textures", len: start, additional: len }.into());
                    }
                    let bytes = tex.rgba.get(..len).ok_or(PictureError::Unbounded)?;
                    with alloc = scratch { buffers.pixels.try_extend_from_slice(bytes) }?;
                    *slot = Some(StoredTexture { width: tex.width, height: tex.height, bytes: start..buffers.pixels.len() });
                }
            }
            push(&mut buffers.maps, scratch, StoredMaps { textures, normal_scale: map.normal_scale })?;
        }
        Ok(self)
    }

    /// Borrow a `Copy + Send + Sync` view of the built BVH for multi-threaded band rendering.
    #[must_use]
    pub fn as_ref(&self) -> PreparedMeshSceneRef<'_> {
        PreparedMeshSceneRef { bvh: self.bvh.as_ref(&[]) }
    }

    /// Render rows `[y_start, y_end)` of a full linear HDR + G-buffer PBR frame (`Shading::Pbr`).
    pub fn render_pbr_rows(
        &self,
        view: View,
        o: &MeshPictureOpts<'_, '_, '_>,
        pbr: &PbrOpts,
        y_start: u32,
        y_end: u32,
        out_hdr: &mut [[f64; 3]],
        out_gbuf: &mut [GBufferPixel],
        out_depth: &mut [f64],
    ) -> Result<PictureStats, PictureError> {
        let params = PbrRenderParams::from_mesh_opts(o);
        let mut scene = self.as_ref();
        scene.bvh.material_maps = o.material_maps;
        scene.render_pbr_rows(view, &params, pbr, y_start, y_end, out_hdr, out_gbuf, out_depth)
    }
}

impl PreparedMeshSceneRef<'_> {
    /// Render rows `[y_start, y_end)` of a full linear HDR + G-buffer PBR frame (`Shading::Pbr`),
    /// writing `(y_end - y_start) * view.width` entries into `out_hdr`, `out_gbuf`, and `out_depth`.
    ///
    /// Supports `supersample` `1..=4` (1, 4, 9, or 16 SPP), physical thin-lens Depth of Field
    /// (`pbr.aperture_radius_mm`), VNDF rough GGX reflections, 1-bounce BVH GI, and emissive NEE.
    pub fn render_pbr_rows(
        self,
        view: View,
        params: &PbrRenderParams<'_>,
        pbr: &PbrOpts,
        y_start: u32,
        y_end: u32,
        out_hdr: &mut [[f64; 3]],
        out_gbuf: &mut [GBufferPixel],
        out_depth: &mut [f64],
    ) -> Result<PictureStats, PictureError> {
        self.render_rows(view, params, pbr, y_start, y_end, out_hdr, out_gbuf, out_depth, None)
    }

    fn render_rows(
        self,
        view: View,
        params: &PbrRenderParams<'_>,
        pbr: &PbrOpts,
        y_start: u32,
        y_end: u32,
        out_hdr: &mut [[f64; 3]],
        out_gbuf: &mut [GBufferPixel],
        out_depth: &mut [f64],
        alpha: Option<&mut [u8]>,
    ) -> Result<PictureStats, PictureError> {
        if !(1..=4).contains(&params.supersample) {
            return Err(PictureError::BadSupersample { supersample: params.supersample });
        }
        let cam = Camera::new(&view)?;
        let y0 = y_start.min(view.height);
        let y1 = y_end.min(view.height).max(y0);
        let pixels = u64::from(y1 - y0) * u64::from(view.width);
        let most = u64::try_from(out_hdr.len().min(out_gbuf.len()).min(out_depth.len())).unwrap_or(u64::MAX);
        let most = match alpha.as_ref() {
            Some(bytes) => most.min(u64::try_from(bytes.len()).unwrap_or(u64::MAX)),
            None => most,
        };
        if pixels > most {
            return Err(PictureError::TooManyPixels { pixels, most });
        }
        params.validate(pbr, self.bvh.scene_bounds)?;
        MaterialMaps::validate_all(self.bvh.material_maps)?;

        let ctx = ShadeContext::from_colors(&cam, self.bvh.scene_bounds, params.fallback_colour, params.background, true);
        let mut stats = PictureStats::default();

        let spp_side = u32::from(params.supersample);
        let spp = spp_side * spp_side;
        let inv_spp = 1.0 / f64::from(spp);

        // Thin-lens Depth of Field parameters (metres).
        let lens_r = (pbr.aperture_radius_mm * 0.001).max(0.0);
        let eye_v = Vec3::from_array(view.eye.map(|v| v.as_m()));
        let tgt_v = Vec3::from_array(view.target.map(|v| v.as_m()));
        let focus_dist = if pbr.focus_distance_m > 1e-3 {
            pbr.focus_distance_m
        } else {
            (tgt_v - eye_v).length().max(0.05)
        };
        let dof_active = lens_r > 1e-6 && spp > 1 && matches!(view.projection, crate::Projection::Perspective { .. });

        let mut outputs = out_hdr.iter_mut().zip(out_depth).zip(out_gbuf);
        let mut alpha = alpha.map(|bytes| bytes.iter_mut());
        let [_, _, _, background_alpha] = ctx.bg_linear;
        for y in y0..y1 {
            for x in 0..view.width {
                let mut sum = [0.0f64; 4];
                let mut g_alb = [0.0f64; 3];
                let mut g_nrm = [0.0f64; 3];
                let mut g_pres = 0.0f64;
                let mut hit_g_count = 0u32;
                let mut best_t = f64::INFINITY;
                let mut depth_sum = 0.0f64;

                let pix_hash = hash2(i64::from(x), i64::from(y), 0x3f2d);
                let pix_hash2 = hash2(i64::from(x), i64::from(y), 0x91a7);

                for si in 0..spp {
                    let seed = i64::from(y.wrapping_mul(1973) ^ x.wrapping_mul(9277) ^ si.wrapping_mul(26699));
                    let (ox, oy) = if spp == 1 {
                        (0.5, 0.5)
                    } else if spp == 4 {
                        *RGSS_2X2.get(crate::idx(si)).ok_or(PictureError::Unbounded)?
                    } else {
                        // Stratified jittered grid for 3×3 (9 SPP) or 4×4 (16 SPP).
                        let gx = f64::from(si % spp_side);
                        let gy = f64::from(si / spp_side);
                        let jx = fract(pix_hash + f64::from(si) * 0.7548776662);
                        let jy = fract(pix_hash2 + f64::from(si) * 0.5698402909);
                        ((gx + 0.15 + 0.70 * jx) / f64::from(spp_side), (gy + 0.15 + 0.70 * jy) / f64::from(spp_side))
                    };

                    let (mut origin, mut dir) = cam.ray_at(f64::from(x) + ox, f64::from(y) + oy);
                    if dof_active {
                        // Stratified concentric disk thin-lens bokeh sampling.
                        let u1 = fract((f64::from(si) + 0.5) / f64::from(spp) + pix_hash * 0.25);
                        let u2 = fract(pix_hash2 + f64::from(si) * 0.6180339887);
                        let r_d = blaze_math::sqrt(u1.clamp(0.0, 1.0)) * lens_r;
                        let ang_d = u2 * core::f64::consts::TAU;
                        let offset = cam.right * (r_d * blaze_math::cos(ang_d)) + cam.up * (r_d * blaze_math::sin(ang_d));
                        let denom = dir.dot(cam.forward).max(1e-4);
                        let focus_t = focus_dist / denom;
                        if !focus_t.is_finite() {
                            return Err(PictureError::Unbounded);
                        }
                        let p_focus = origin + dir * focus_t;
                        origin = origin + offset;
                        dir = (p_focus - origin).normalized().ok_or(PictureError::Unbounded)?;
                    }

                    stats.rays = stats.rays.saturating_add(1);
                    let (col, t, gp, has_surface) = if let Some(hit) = self.bvh.trace(origin, dir, f64::INFINITY, &mut stats) {
                        stats.hits += 1;
                        let tri = self.bvh.tris.get(crate::idx(hit.tri_idx)).ok_or(PictureError::Unbounded)?;
                        let frame = hit.frame(tri, origin + dir * hit.t, dir, params.normal_source);
                        let (mut col, gp) = shade_mesh_pbr_hdr(
                            self.bvh, &ctx, params, pbr, frame, pbr.reflection_bounces, seed, &mut stats,
                        );
                        // Optional outdoor aerial perspective atmospheric haze.
                        if pbr.atmosphere_haze > 1e-6 && hit.t > 2.0 {
                            let haze = 1.0 - blaze_math::exp(-(hit.t - 2.0) * pbr.atmosphere_haze);
                            let hdir = Vec3::new(dir.x, dir.y, 0.025).normalized().unwrap_or(dir);
                            let hcol = sample_environment(pbr.environment, hdir, Vec3::new(0.0, 0.0, 1.0));
                            for (channel, sky) in col.iter_mut().zip(hcol) {
                                *channel = *channel * (1.0 - haze) + sky * haze;
                            }
                        }
                        (col, hit.t, gp, true)
                    } else {
                        let (bg, t, gp) = shade_pbr_miss_hdr(self.bvh, &ctx, params, pbr, origin, dir, seed, &mut stats);
                        (bg, t, gp, t.is_finite())
                    };
                    best_t = best_t.min(t);
                    let a = if has_surface || pbr.env_background || alpha.is_none() { 1.0 } else { background_alpha };
                    let [r, g, b] = col;
                    crate::shade::accumulate(&mut sum, [r, g, b, a]);
                    if has_surface {
                        for (channel, value) in g_alb.iter_mut().zip(gp.albedo) {
                            *channel += f64::from(value);
                        }
                        for (channel, value) in g_nrm.iter_mut().zip(gp.normal) {
                            *channel += f64::from(value);
                        }
                        g_pres += f64::from(gp.preserve);
                        depth_sum += t;
                        hit_g_count += 1;
                    }
                }

                if !sum.iter().all(|v| v.is_finite()) || !depth_sum.is_finite()
                    || !g_alb.iter().chain(g_nrm.iter()).all(|v| v.is_finite()) || !g_pres.is_finite()
                {
                    return Err(PictureError::Unbounded);
                }
                let [r, g, b, coverage] = sum;
                if let Some(bytes) = &mut alpha {
                    let byte = bytes.next().ok_or(PictureError::TooManyPixels { pixels, most })?;
                    *byte = crate::shade::quantize(coverage * inv_spp);
                }
                let ((hdr, depth), gbuf) = outputs.next().ok_or(PictureError::TooManyPixels { pixels, most })?;
                let inv = if coverage > 0.0 { 1.0 / coverage } else { 0.0 };
                *hdr = [r * inv, g * inv, b * inv];
                *depth = best_t;
                *gbuf = if hit_g_count > 0 {
                    let inv_g = 1.0 / f64::from(hit_g_count);
                    let nv = Vec3::from_array(g_nrm).normalized().unwrap_or(Vec3::new(0.0, 0.0, 1.0));
                    GBufferPixel {
                        albedo: blaze_cad_mesh::geom::narrow(g_alb.map(|v| v * inv_g)),
                        normal: blaze_cad_mesh::geom::narrow(nv.to_array()),
                        depth: depth_sum * inv_g,
                        preserve: crate::narrow(g_pres * inv_g),
                    }
                } else {
                    GBufferPixel::SKY
                };
            }
        }

        Ok(stats)
    }
}

/// Finish a full linear HDR + G-buffer PBR frame (produced by one or more parallel calls to
/// [`PreparedMeshScene::render_pbr_rows`]): runs edge-preserving À-Trous denoising (when
/// `pbr.denoise` is true), dual-radius HDR optical bloom, subtle vignette, and AgX/ACES tone
/// mapping. The picture copies the frame's depth samples into its own allocation.
pub fn finish_pbr_frame<'a>(
    hdr: &mut [[f64; 3]],
    gbuf: &[GBufferPixel],
    depth: &[f64],
    width: u32,
    height: u32,
    pbr: &PbrOpts,
    stats: PictureStats,
    alloc: Alloc<'a>,
    scratch: Alloc<'_>,
) -> Result<Picture<'a>, PictureError> {
    let most = u64::try_from(hdr.len().min(gbuf.len()).min(depth.len())).unwrap_or(u64::MAX);
    let n = crate::frame_pixels(width, height, most)?;
    // The standalone band renderer can supply a depth plane from another
    // grant. Copy only the validated prefix into the frame's own grant.
    let values = depth.get(..n).ok_or(PictureError::Unbounded)?;
    let mut owned = crate::work_vec(n, alloc)?;
    with alloc = alloc { owned.try_extend_from_slice(values) }?;
    finish_frame(hdr, gbuf, owned, width, height, pbr, stats, alloc, scratch)
}

fn finish_frame<'a>(
    hdr: &mut [[f64; 3]],
    gbuf: &[GBufferPixel],
    depth: LinearGuard<cap::Vec<f64>, impl FnOnce(cap::Vec<f64>)>,
    width: u32,
    height: u32,
    pbr: &PbrOpts,
    stats: PictureStats,
    alloc: Alloc<'a>,
    scratch: Alloc<'_>,
) -> Result<Picture<'a>, PictureError> {
    let n = depth.len();
    let hdr = hdr.get_mut(..n).ok_or(PictureError::Unbounded)?;
    let gbuf = gbuf.get(..n).ok_or(PictureError::Unbounded)?;
    if ![pbr.exposure, pbr.bloom_threshold, pbr.bloom_strength, pbr.vignette].iter().all(|v| v.is_finite())
        || !hdr.iter().flatten().all(|v| v.is_finite())
        || !depth.iter().all(|d| *d >= 0.0)
        || !gbuf.iter().all(|g| g.depth >= 0.0 && g.preserve.is_finite()
            && g.normal.iter().chain(g.albedo.iter()).all(|v| v.is_finite()))
    {
        return Err(PictureError::Unbounded);
    }
    if pbr.denoise {
        denoise_atrous(hdr, gbuf, width, height, DenoiseOpts::DEFAULT, scratch)?;
    }
    let pixels = post_process_hdr(
        hdr,
        width,
        height,
        PostProcessOpts {
            tonemap: pbr.tonemap,
            exposure: pbr.exposure,
            bloom_threshold: pbr.bloom_threshold,
            bloom_strength: pbr.bloom_strength,
            vignette: pbr.vignette,
        },
        alloc,
        scratch,
    )?;
    Ok(Picture::from_planes(width, height, pixels, LinearGuard::dismiss(depth), stats, alloc))
}

/// [`render_mesh_scene`] with a planted bug, for the test controls.
pub fn render_mesh_scene_planted<'a>(
    parts: &[MeshScenePart<'_>],
    materials: &[Material<'_>],
    view: View,
    o: MeshPictureOpts<'a, '_, '_>,
    plant: impl Planted<MeshPicturePlant>,
) -> Result<Picture<'a>, PictureError> {
    let is_pbr_fast = matches!((o.mode, o.shading, o.wireframe), (RenderMode::Shaded, Shading::Pbr(_), Wireframe::Off))
        && (plant.has(MeshPicturePlant::IgnoreHighlights) || o.highlights.is_empty())
        && !plant.has(MeshPicturePlant::FlatOnly);

    if is_pbr_fast {
        if !(1..=4).contains(&o.supersample) {
            return Err(PictureError::BadSupersample { supersample: o.supersample });
        }
    } else if o.supersample != 1 && o.supersample != 2 {
        return Err(PictureError::BadSupersample { supersample: o.supersample });
    }
    let cam = Camera::new(&view)?;
    crate::validate_shading(o.mode, o.shading)?;
    let n_usize = crate::frame_pixels(view.width, view.height, o.most_pixels)?;

    let bvh = build_bvh(parts, materials, o.fallback_colour, o.scratch, plant)?;
    let active_maps: &[MaterialMaps<'_>] = if plant.has(MeshPicturePlant::IgnoreTextures) { &[] } else { o.material_maps };

    // Use the same HDR row renderer as prepared scenes.
    if let (true, Shading::Pbr(pbr)) = (is_pbr_fast, o.shading) {
        let scene = PreparedMeshSceneRef { bvh: bvh.as_ref(active_maps) };
        // RGB postprocessing has no alpha channel. Carry coverage separately
        // only when a translucent backdrop can actually be seen.
        let [_, _, _, background_alpha] = o.background;
        let mut alpha = if !pbr.env_background && background_alpha < 255 {
            Some(crate::work_vec::<u8>(n_usize, o.scratch)?)
        } else {
            None
        };
        let mut hdr_buf = crate::work_vec::<[f64; 3]>(n_usize, o.scratch)?;
        let mut gbuf = crate::work_vec::<GBufferPixel>(n_usize, o.scratch)?;
        let mut depth = crate::work_vec(n_usize, o.alloc)?;
        for _ in 0..n_usize {
            if let Some(bytes) = &mut alpha {
                push(bytes, o.scratch, 0u8)?;
            }
            push(&mut hdr_buf, o.scratch, [0.0; 3])?;
            push(&mut gbuf, o.scratch, GBufferPixel::SKY)?;
            push(&mut depth, o.alloc, f64::INFINITY)?;
        }
        let params = PbrRenderParams::from_mesh_opts(&o);
        let stats = scene.render_rows(
            view, &params, &pbr, 0, view.height, &mut hdr_buf, &mut gbuf, &mut depth,
            alpha.as_mut().map(|bytes| bytes.as_mut_slice()),
        )?;
        let mut picture = finish_frame(&mut hdr_buf, &gbuf, depth, view.width, view.height, &pbr, stats, o.alloc, o.scratch)?;
        if let Some(bytes) = alpha {
            let PictureBuffers { pixels, depth } = &mut picture.buffers.0;
            for ((pixel, depth), byte) in pixels.chunks_exact_mut(4).zip(depth.iter()).zip(bytes.iter()) {
                if depth.is_finite() {
                    *pixel.last_mut().ok_or(PictureError::Unbounded)? = *byte;
                } else {
                    pixel.copy_from_slice(&o.background);
                }
            }
        }
        return Ok(picture);
    }

    MaterialMaps::validate_all(active_maps)?;
    let mut picture = Picture::reserve(view.width, view.height, n_usize, o.alloc)?;
    let PictureBuffers { pixels, depth } = &mut picture.buffers.0;

    let dummy_pic_opts = PictureOpts {
        alloc: o.scratch,
        scratch: o.scratch,
        background: o.background,
        colour: o.fallback_colour,
        shading: o.shading,
        mode: o.mode,
        supersample: o.supersample,
        ..
    };
    let ctx = ShadeContext::new(&cam, bvh.scene_bounds, &dummy_pic_opts);
    let mut stats = PictureStats::default();
    let normal_source = match o.normal_source {
        MeshNormalSource::Shading if plant.has(MeshPicturePlant::FlatOnly) => MeshNormalSource::Geometric,
        MeshNormalSource::Shading => MeshNormalSource::Shading,
        MeshNormalSource::Geometric => MeshNormalSource::Geometric,
    };
    let active_highlights: &[MeshHighlight] = if plant.has(MeshPicturePlant::IgnoreHighlights) { &[] } else { o.highlights };

    let offsets: &[(f64, f64)] = if o.supersample == 1 { &[(0.5, 0.5)] } else { &RGSS_2X2 };
    let miss_pbr = if let (RenderMode::Shaded, Shading::Pbr(pbr)) = (o.mode, o.shading) {
        PbrRenderParams::from_mesh_opts(&o).validate(&pbr, bvh.scene_bounds)?;
        (pbr.ground_plane || pbr.env_background).then_some(pbr)
    } else {
        None
    };
    for y in 0..view.height {
        for x in 0..view.width {
            let mut sum = [0.0; 4];
            let mut best_t = f64::INFINITY;
            let mut any_hit = false;
            for (si, &(ox, oy)) in (0u32..).zip(offsets) {
                let (sx, sy) = (f64::from(x) + ox, f64::from(y) + oy);
                let (origin, dir) = cam.ray_at(sx, sy);
                stats.rays = stats.rays.saturating_add(1);
                let sample = if let Some(hit) = bvh.trace(origin, dir, f64::INFINITY, &mut stats) {
                    stats.hits += 1;
                    any_hit = true;
                    best_t = best_t.min(hit.t);
                    let tri = bvh.buffers.0.tris.get(crate::idx(hit.tri_idx)).ok_or(PictureError::Unbounded)?;
                    let frame = hit.frame(tri, origin + dir * hit.t, dir, normal_source);
                    let seed = (i64::from(y) * 1973) ^ (i64::from(x) * 9277);
                    shade_mesh_hit(&bvh, &cam, &ctx, &o, active_highlights, active_maps, sx + sy, seed, frame, hit.t, &mut stats)
                } else if let Some(pbr) = miss_pbr {
                    let seed = i64::from(y.wrapping_mul(1973) ^ x.wrapping_mul(9277) ^ si.wrapping_mul(26699));
                    let params = PbrRenderParams::from_mesh_opts(&o);
                    let (bg, miss_t) = shade_pbr_miss(bvh.as_ref(active_maps), &ctx, &params, &pbr, origin, dir, seed, &mut stats);
                    // Supersampled depth tracks mesh hits only, even over the ground plane.
                    if o.supersample == 1 {
                        best_t = miss_t;
                    }
                    bg
                } else {
                    ctx.miss_sample()
                };
                crate::shade::accumulate(&mut sum, sample);
            }
            if !sum.iter().all(|v| v.is_finite()) {
                return Err(PictureError::Unbounded);
            }
            let [_, _, _, coverage] = sum;
            let rgba = if coverage > 0.0 && (any_hit || miss_pbr.is_some()) {
                resolve_samples(sum, if o.supersample == 1 { 1.0 } else { 0.25 }, ctx.linear_blend)
            } else {
                o.background
            };
            with alloc = o.alloc { pixels.try_extend_from_slice(&rgba) }?;
            push(depth, o.alloc, best_t)?;
        }
    }

    picture.stats = stats;
    Ok(picture)
}

// ---- affine transforms -------------------------------------------------------------------

#[inline]
fn transform_point(xf: &Matrix, p: Vec3) -> Vec3 {
    Mat3::new(xf.linear).apply(p) + Vec3::from_array(xf.translation)
}

fn cofactors(m: [[f64; 3]; 3]) -> Mat3 {
    let [[a, b, c], [d, e, f], [g, h, i]] = m;
    Mat3::new([
        [e * i - f * h, f * g - d * i, d * h - e * g],
        [c * h - b * i, a * i - c * g, b * g - a * h],
        [b * f - c * e, c * d - a * f, a * e - b * d],
    ])
}

fn inverse(xf: &Matrix) -> Result<Matrix, PictureError> {
    let det = xf.det();
    if det == 0.0 || !det.is_finite() {
        return Err(PictureError::Unbounded);
    }
    let inv_det = 1.0 / det;
    let mut inv = cofactors(xf.linear).transpose();
    for row in &mut inv.rows {
        for value in row {
            *value *= inv_det;
        }
    }
    let t = inv.apply(Vec3::from_array(xf.translation));
    if !t.to_array().iter().chain(inv.rows.iter().flatten()).all(|v| v.is_finite()) {
        return Err(PictureError::Unbounded);
    }
    Ok(Matrix { linear: inv.rows, translation: [-t.x, -t.y, -t.z] })
}

#[inline]
fn mul_mat3(m: &Mat3, v: [f32; 3]) -> Vec3 {
    m.apply(Vec3::from_array(v.map(f64::from)))
}

// ---- BVH ---------------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct WorldTri {
    a: Vec3,
    e1: Vec3,
    e2: Vec3,
    n0: Vec3,
    n1: Vec3,
    n2: Vec3,
    ng: Vec3,
    uv: [[f32; 2]; 3],
    tan: [Vec3; 3],
    tan_w: f64,
    col: [[f64; 4]; 3],
    has_uv: bool,
    has_tan: bool,
    has_col: bool,
    /// `2 * area / edge_len` for each of the 3 opposite edges (used for exact screen-space
    /// pixel distance to the nearest triangle edge in wireframe mode).
    alt_scale: [f64; 3],
    /// Material colour in linear RGB `[0, 1]`.
    albedo_linear: [f64; 3],
    /// Material colour in sRGB `[0, 1]` (for classic mode).
    albedo_srgb: [f64; 3],
    metallic: f64,
    roughness: f64,
    emissive: [f64; 3],
    clearcoat: f64,
    clearcoat_roughness: f64,
    anisotropy: f64,
    sheen_colour: [f64; 3],
    sheen_roughness: f64,
    transmission: f64,
    ior: f64,
    role_idx: u32,
    part_idx: u32,
    has_tint_override: bool,
    bounds: Aabb3,
    centroid: Vec3,
}

#[derive(Clone, Copy)]
struct BvhNode {
    bounds: Aabb3,
    /// If `count > 0`, leaf spanning `tris[first .. first + count]`.
    /// Otherwise internal node with children `first` and `first + 1`.
    first: u32,
    count: u32,
}

/// Compact area-light proxy extracted deterministically from emissive mesh clusters for
/// noise-free Next-Event Estimation (NEE) direct lighting.
#[derive(Clone, Copy)]
struct EmissiveLight {
    pos: Vec3,
    /// Total radiant flux (`emissive * area`, scaled for inverse-square PBR evaluation).
    power: [f64; 3],
    /// Approximate bounding radius of the emissive cluster (prevents inverse-square singularity
    /// and skips self-shadowing against the emitter's own surface).
    radius: f64,
}

// One grant owns the geometry and any textures added after construction.
struct SceneBuffers {
    nodes: cap::Vec<BvhNode>,
    tris: cap::Vec<WorldTri>,
    inv_xforms: cap::Vec<Matrix>,
    maps: cap::Vec<StoredMaps>,
    pixels: cap::Vec<u8>,
}

impl DropWith<Alloc<'_>> for SceneBuffers {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.nodes.drop_with(alloc);
        self.tris.drop_with(alloc);
        self.inv_xforms.drop_with(alloc);
        self.maps.drop_with(alloc);
        self.pixels.drop_with(alloc);
    }
}

struct MeshBvh<'s> {
    buffers: crate::Storage<'s, SceneBuffers>,
    scene_bounds: Aabb3,
    emissive_lights: [EmissiveLight; 12],
    emissive_count: usize,
}

/// Borrowed, `Copy + Send + Sync` read-only view of [`MeshBvh`].
#[derive(Clone, Copy)]
struct MeshBvhRef<'a> {
    material_maps: &'a [MaterialMaps<'a>],
    maps: &'a [StoredMaps],
    pixels: &'a [u8],
    nodes: &'a [BvhNode],
    tris: &'a [WorldTri],
    scene_bounds: Aabb3,
    emissive_lights: [EmissiveLight; 12],
    emissive_count: usize,
}

impl MeshBvh<'_> {
    #[inline]
    fn as_ref<'a>(&'a self, material_maps: &'a [MaterialMaps<'a>]) -> MeshBvhRef<'a> {
        MeshBvhRef {
            material_maps,
            maps: &self.buffers.0.maps,
            pixels: &self.buffers.0.pixels,
            nodes: &self.buffers.0.nodes,
            tris: &self.buffers.0.tris,
            scene_bounds: self.scene_bounds,
            emissive_lights: self.emissive_lights,
            emissive_count: self.emissive_count,
        }
    }
}

struct MeshHit {
    t: f64,
    u: f64,
    v: f64,
    tri_idx: u32,
}

fn corners<T: Copy>(values: &[T], [a, b, c]: [usize; 3]) -> Result<[T; 3], PictureError> {
    let get = |i: usize| values.get(i).copied().ok_or(PictureError::Unbounded);
    Ok([get(a)?, get(b)?, get(c)?])
}

fn build_bvh<'s>(
    parts: &[MeshScenePart<'_>],
    materials: &[Material<'_>],
    fallback_colour: [u8; 3],
    scratch: Alloc<'s>,
    plant: impl Planted<MeshPicturePlant>,
) -> Result<MeshBvh<'s>, PictureError> {
    // Parts, triangles and sibling node pairs have u32 handles. A binary
    // hierarchy with N triangles needs at most 2*N - 1 nodes.
    if parts.len() > MAX_EXPANDED_BYTES / (2 * core::mem::size_of::<Matrix>()) {
        return Err(AllocFailure::CapacityOverflow { what: "BVH parts", len: 0, additional: parts.len() }.into());
    }
    let mut total_tris = 0usize;
    let mut world_xforms = crate::work_vec::<Matrix>(parts.len(), scratch)?;
    let scene = SceneBuffers {
        nodes: cap::Vec::new(),
        tris: cap::Vec::new(),
        inv_xforms: cap::Vec::new(),
        maps: cap::Vec::new(),
        pixels: cap::Vec::new(),
    };
    let mut buffers: crate::Storage<'s, SceneBuffers> = LinearGuard::new((scene, scratch), crate::release);
    let SceneBuffers { nodes, tris, inv_xforms, .. } = &mut buffers.0;
    with alloc = scratch { inv_xforms.try_reserve_exact(parts.len()) }?;
    for part in parts {
        let local = if plant.has(MeshPicturePlant::IgnoreTransform) {
            Matrix::IDENTITY
        } else {
            part.transform.to_matrix()
        };
        let world = match part.parent {
            Some(parent) => world_xforms.get(crate::idx(parent))
                .ok_or(PictureError::BadParent { part: world_xforms.len(), parent })?
                .compose(local),
            None => local,
        };
        push(&mut world_xforms, scratch, world)?;
        push(inv_xforms, scratch, inverse(&world)?)?;
        let additional = part.mesh.triangles().len();
        if additional > crate::idx(u32::MAX / 2) - total_tris {
            return Err(AllocFailure::CapacityOverflow { what: "BVH triangles", len: total_tris, additional }.into());
        }
        total_tris += additional;
    }

    let bytes_per_tri = core::mem::size_of::<WorldTri>() + 2 * core::mem::size_of::<BvhNode>();
    if total_tris > MAX_EXPANDED_BYTES / bytes_per_tri {
        return Err(AllocFailure::CapacityOverflow { what: "BVH storage", len: 0, additional: total_tris }.into());
    }
    with alloc = scratch { tris.try_reserve_exact(total_tris) }?;
    let fb_srgb = fallback_colour.map(|c| f64::from(c) / 255.0);
    let fb_linear = fallback_colour.map(srgb_to_linear);

    for (part_idx, (part, &xf)) in parts.iter().zip(world_xforms.iter()).enumerate() {
        let part_idx = u32::try_from(part_idx)?;
        let mirrored = xf.det() < 0.0;
        let mut nmat = cofactors(xf.linear);
        // Negate the cofactor matrix for mirrors so outward normals stay outward.
        if mirrored {
            for row in &mut nmat.rows {
                for value in row {
                    *value = -*value;
                }
            }
        }
        let linear = Mat3::new(xf.linear);
        let translation = Vec3::from_array(xf.translation);
        let view = &part.mesh;
        let pos = view.positions();
        let nrms = view.normals();
        let uvs_opt = view.uvs();
        let tans_opt = view.tangents();
        let cols_opt = view.colours();
        let roles = view.roles();
        let has_nrms = nrms.len() == pos.len();

        for (ti, tri) in view.triangles().iter().enumerate() {
            let [i, j, k] = tri.map(crate::idx);
            let indices = if mirrored { [i, k, j] } else { [i, j, k] };
            let [a, b, c] = corners(pos, indices)?.map(|v| mul_mat3(&linear, v) + translation);
            let e1 = b - a;
            let e2 = c - a;
            let cross = e1.cross(e2);
            let twice_area = cross.length();
            if !twice_area.is_finite() {
                return Err(PictureError::Unbounded);
            }
            if twice_area < f64::MIN_POSITIVE {
                continue;
            }
            let ng = cross * (1.0 / twice_area);

            let [n0, n1, n2] = if has_nrms {
                corners(nrms, indices)?.map(|v| mul_mat3(&nmat, v).normalized().unwrap_or(ng))
            } else {
                [ng; 3]
            };

            let (uv, has_uv) = match uvs_opt {
                Some(u) => (corners(u, indices)?, true),
                None => ([[0.0; 2]; 3], false),
            };
            let (tan, tan_w, has_tan) = match tans_opt {
                Some(ts) => {
                    let [first, second, third] = corners(ts, indices)?;
                    let [_, _, _, sign] = first;
                    let tangent = |[x, y, z, _]: [f32; 4]| mul_mat3(&linear, [x, y, z]).normalized();
                    let t0 = tangent(first).unwrap_or(Vec3::new(1.0, 0.0, 0.0));
                    let t1 = tangent(second).unwrap_or(t0);
                    let t2 = tangent(third).unwrap_or(t0);
                    let w = if (sign < 0.0) ^ mirrored { -1.0 } else { 1.0 };
                    ([t0, t1, t2], w, true)
                }
                None => ([Vec3::new(1.0, 0.0, 0.0); 3], 1.0, false),
            };
            let (col, has_col) = match cols_opt {
                Some(cs) => (corners(cs, indices)?.map(|c| c.map(|v| f64::from(v) / 255.0)), true),
                None => ([[1.0, 0.5, 1.0, 0.5]; 3], false),
            };

            let len_bc = (c - b).length().max(LEAST_STEP);
            let len_ca = e2.length().max(LEAST_STEP);
            let len_ab = e1.length().max(LEAST_STEP);
            let alt_scale = [twice_area / len_bc, twice_area / len_ca, twice_area / len_ab];

            let role_idx = roles.get(ti).ok_or(PictureError::Unbounded)?.0;
            let (
                albedo_linear,
                albedo_srgb,
                metallic,
                roughness,
                emissive,
                clearcoat,
                clearcoat_roughness,
                anisotropy,
                sheen_colour,
                sheen_roughness,
                transmission,
                ior,
            ) = if let Some(rgb) = part.tint_override {
                let srgb = rgb.map(|c| f64::from(c) / 255.0);
                let lin = rgb.map(srgb_to_linear);
                (lin, srgb, 0.15, 0.55, [0.0; 3], 0.0, 0.1, 0.0, [0.0; 3], 0.5, 0.0, 1.5)
            } else if let Some(mat) = materials.get(crate::idx(role_idx)) {
                let [r, g, b, _] = mat.base_colour;
                let lin = [r, g, b].map(|v| v.clamp(0.0, 1.0));
                let srgb = lin.map(linear_to_srgb);
                let em_scale = mat.emissive_strength.unwrap_or(1.0).max(0.0);
                let em = mat.emissive.map(|v| v * em_scale);
                let (cc, cc_r) = mat.clearcoat.map(|c| (c.factor.clamp(0.0, 1.0), c.roughness.clamp(0.04, 1.0))).unwrap_or((0.0, 0.1));
                let aniso = mat.anisotropy.map(|a| a.strength.clamp(-0.95, 0.95)).unwrap_or(0.0);
                let (sc, sr) = mat.sheen.map(|s| (s.colour, s.roughness.clamp(0.04, 1.0))).unwrap_or(([0.0; 3], 0.5));
                let (tr, ior) = mat.transmission.map(|t| (t.factor.clamp(0.0, 1.0), t.ior.max(1.0))).unwrap_or((0.0, 1.5));
                (lin, srgb, mat.metallic.clamp(0.0, 1.0), mat.roughness.clamp(0.04, 1.0), em, cc, cc_r, aniso, sc, sr, tr, ior)
            } else {
                (fb_linear, fb_srgb, 0.2, 0.5, [0.0; 3], 0.0, 0.1, 0.0, [0.0; 3], 0.5, 0.0, 1.5)
            };

            let lo = a.min(b).min(c);
            let hi = a.max(b).max(c);
            let centroid = (a + b + c) * (1.0 / 3.0);
            if !centroid.to_array().iter().chain(albedo_linear.iter()).chain(emissive.iter())
                .chain(sheen_colour.iter()).all(|v| v.is_finite())
                || ![metallic, roughness, clearcoat, clearcoat_roughness, anisotropy, sheen_roughness, transmission, ior]
                    .iter().all(|v| v.is_finite())
                || !uv.iter().flatten().all(|v| v.is_finite())
            {
                return Err(PictureError::Unbounded);
            }
            push(tris, scratch, WorldTri {
                a,
                e1,
                e2,
                n0,
                n1,
                n2,
                ng,
                uv,
                tan,
                tan_w,
                col,
                has_uv,
                has_tan,
                has_col,
                alt_scale,
                albedo_linear,
                albedo_srgb,
                metallic,
                roughness,
                emissive,
                clearcoat,
                clearcoat_roughness,
                anisotropy,
                sheen_colour,
                sheen_roughness,
                transmission,
                ior,
                role_idx,
                part_idx,
                has_tint_override: part.tint_override.is_some(),
                bounds: Aabb3::new(lo, hi),
                centroid,
            })?;
        }
    }

    if tris.is_empty() {
        let zero_light = EmissiveLight { pos: Vec3::ZERO, power: [0.0; 3], radius: 0.05 };
        return Ok(MeshBvh {
            buffers,
            scene_bounds: Aabb3::EMPTY,
            emissive_lights: [zero_light; 12],
            emissive_count: 0,
        });
    }

    let max_nodes = 2 * tris.len() - 1;
    with alloc = scratch { nodes.try_reserve_exact(max_nodes) }?;
    let root_bounds = range_bounds(tris);
    if !(root_bounds.hi - root_bounds.lo).length().is_finite() {
        return Err(PictureError::Unbounded);
    }
    push(nodes, scratch, BvhNode { bounds: root_bounds, first: 0, count: u32::try_from(tris.len())? })?;

    // At most 32 SAH levels, then at most 31 halvings for a u31 count.
    // DFS needs one deferred sibling per level plus the current node.
    let mut work = crate::work_vec::<(u32, usize, usize, u8)>(64, scratch)?;
    push(&mut work, scratch, (0, 0, tris.len(), 0))?;

    for _ in 0..max_nodes {
        let Some((node_idx, start, end, depth)) = work.pop() else { break };
        let range = tris.get_mut(start..end).ok_or(PictureError::Unbounded)?;
        let count = range.len();
        if count <= LEAF_TRIS {
            continue;
        }
        let mut c_lo = Vec3::new(f64::INFINITY, f64::INFINITY, f64::INFINITY);
        let mut c_hi = Vec3::new(f64::NEG_INFINITY, f64::NEG_INFINITY, f64::NEG_INFINITY);
        for t in range.iter() {
            c_lo = c_lo.min(t.centroid);
            c_hi = c_hi.max(t.centroid);
        }
        let extent = c_hi - c_lo;
        let axis: fn(Vec3) -> f64 = if extent.x >= extent.y && extent.x >= extent.z {
            |p| p.x
        } else if extent.y >= extent.z {
            |p| p.y
        } else {
            |p| p.z
        };
        let span = axis(extent);
        let mid = if !span.is_finite() || span <= 1e-12 || depth >= 32 {
            start + count / 2
        } else {
            let min_c = axis(c_lo);
            let mut bins = [(Aabb3::EMPTY, 0u32); SAH_BINS];
            let bin_count = f64::from(u32::try_from(SAH_BINS)?);
            let inv_span = bin_count / span;
            for t in range.iter() {
                let raw = (axis(t.centroid) - min_c) * inv_span;
                if !raw.is_finite() {
                    return Err(PictureError::Unbounded);
                }
                let b = crate::idx(crate::trunc_u32(raw.clamp(0.0, bin_count - 1.0)));
                let (bounds, n) = bins.get_mut(b).ok_or(PictureError::Unbounded)?;
                *n += 1;
                *bounds = union_aabb(bounds, &t.bounds);
            }
            let mut left = [(0.0f64, 0u32); SAH_BINS - 1];
            let mut acc_b = Aabb3::EMPTY;
            let mut acc_n = 0u32;
            for (entry, (bounds, n)) in left.iter_mut().zip(bins.iter()) {
                acc_b = union_aabb(&acc_b, bounds);
                acc_n += *n;
                *entry = (surface_area(&acc_b), acc_n);
            }
            let mut best_cost = f64::INFINITY;
            let mut best_split = 0usize;
            let mut acc_rb = Aabb3::EMPTY;
            let mut acc_rn = 0u32;
            for (i, (&(area, count), (bounds, n))) in left.iter().zip(bins.iter().skip(1)).enumerate().rev() {
                acc_rb = union_aabb(&acc_rb, bounds);
                acc_rn += *n;
                if count > 0 && acc_rn > 0 {
                    let cost = area * f64::from(count) + surface_area(&acc_rb) * f64::from(acc_rn);
                    if cost < best_cost {
                        best_cost = cost;
                        best_split = i + 1;
                    }
                }
            }
            if best_split == 0 {
                start + count / 2
            } else {
                let split_val = min_c + span * f64::from(u32::try_from(best_split)?) / bin_count;
                let mut i = 0;
                let mut j = count;
                for _ in 0..count {
                    let pending = range.get_mut(i..j).ok_or(PictureError::Unbounded)?;
                    let (first, rest) = pending.split_first_mut().ok_or(PictureError::Unbounded)?;
                    if axis(first.centroid) < split_val {
                        i += 1;
                    } else {
                        j -= 1;
                        if let Some(last) = rest.last_mut() {
                            core::mem::swap(first, last);
                        }
                    }
                }
                start + if i == 0 || i == count { count / 2 } else { i }
            }
        };

        let left_idx = u32::try_from(nodes.len())?;
        let right_idx = left_idx.checked_add(1).ok_or(PictureError::Unbounded)?;
        let lb = range_bounds(tris.get(start..mid).ok_or(PictureError::Unbounded)?);
        let rb = range_bounds(tris.get(mid..end).ok_or(PictureError::Unbounded)?);
        push(nodes, scratch, BvhNode { bounds: lb, first: u32::try_from(start)?, count: u32::try_from(mid - start)? })?;
        push(nodes, scratch, BvhNode { bounds: rb, first: u32::try_from(mid)?, count: u32::try_from(end - mid)? })?;
        let node = nodes.get_mut(crate::idx(node_idx)).ok_or(PictureError::Unbounded)?;
        node.first = left_idx;
        node.count = 0;

        push(&mut work, scratch, (right_idx, mid, end, depth + 1))?;
        push(&mut work, scratch, (left_idx, start, mid, depth + 1))?;
    }

    // Deterministically cluster emissive triangles into up to 12 local area lights for noise-free NEE.
    let mut clusters = [(Vec3::ZERO, [0.0f64; 3], 0.0f64, Aabb3::EMPTY); 12];
    let mut cluster_n = 0usize;
    let merge_radius = ((root_bounds.hi - root_bounds.lo).length() * 0.08).clamp(0.18, 0.55);
    let merge_r2 = merge_radius * merge_radius;

    for t in tris.iter() {
        let [r, g, b] = t.emissive;
        let emax = r.max(g).max(b);
        if emax <= 0.25 {
            continue;
        }
        let area = 0.5 * t.e1.cross(t.e2).length();
        if area <= 1e-9 {
            continue;
        }
        // Once full, merge into the nearest cluster even outside the radius.
        let mut target = None;
        let mut best_d2 = if cluster_n == clusters.len() { f64::INFINITY } else { merge_r2 };
        for (ci, &(pos, _, weight, _)) in clusters.iter().take(cluster_n).enumerate() {
            let cur_c = pos * (1.0 / weight.max(1e-9));
            let d = t.centroid - cur_c;
            let d2 = d.dot(d);
            if d2 < best_d2 {
                best_d2 = d2;
                target = Some(ci);
            }
        }
        let ci = if let Some(idx) = target {
            idx
        } else {
            let idx = cluster_n;
            cluster_n += 1;
            idx
        };
        let (pos, power, weight, bounds) = clusters.get_mut(ci).ok_or(PictureError::Unbounded)?;
        *pos = *pos + t.centroid * area;
        *weight += area;
        *bounds = union_aabb(bounds, &t.bounds);
        for (channel, em) in power.iter_mut().zip(t.emissive) {
            *channel += em * area;
        }
    }

    let zero_light = EmissiveLight { pos: Vec3::ZERO, power: [0.0; 3], radius: 0.05 };
    let mut emissive_lights = [zero_light; 12];
    for (light, &(sum, power, weight, bounds)) in emissive_lights.iter_mut().zip(clusters.iter()).take(cluster_n) {
        let pos = sum * (1.0 / weight.max(1e-9));
        if !pos.to_array().iter().chain(power.iter()).all(|v| v.is_finite()) {
            return Err(PictureError::Unbounded);
        }
        let radius = ((bounds.hi - bounds.lo).length() * 0.5).max(0.06);
        *light = EmissiveLight { pos, power, radius };
    }

    Ok(MeshBvh { buffers, scene_bounds: root_bounds, emissive_lights, emissive_count: cluster_n })
}

#[inline]
fn union_aabb(a: &Aabb3, b: &Aabb3) -> Aabb3 {
    if a.is_empty() {
        *b
    } else if b.is_empty() {
        *a
    } else {
        a.union(b)
    }
}

#[inline]
fn surface_area(b: &Aabb3) -> f64 {
    if b.is_empty() {
        0.0
    } else {
        let d = b.hi - b.lo;
        2.0 * (d.x * d.y + d.y * d.z + d.z * d.x)
    }
}

fn range_bounds(tris: &[WorldTri]) -> Aabb3 {
    let mut b = Aabb3::EMPTY;
    for t in tris {
        b = union_aabb(&b, &t.bounds);
    }
    b
}

impl MeshBvh<'_> {
    #[inline]
    fn trace(&self, origin: Vec3, dir: Vec3, best_t: f64, stats: &mut PictureStats) -> Option<MeshHit> {
        self.as_ref(&[]).trace(origin, dir, best_t, stats)
    }

    #[inline]
    fn occluded(&self, origin: Vec3, dir: Vec3, max_t: f64, stats: &mut PictureStats) -> bool {
        self.as_ref(&[]).occluded(origin, dir, max_t, stats)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RayQuery {
    Closest,
    Any,
    Opaque,
}

impl MeshBvhRef<'_> {
    fn trace(self, origin: Vec3, dir: Vec3, best_t: f64, stats: &mut PictureStats) -> Option<MeshHit> {
        self.query(origin, dir, best_t, RayQuery::Closest, stats)
    }

    fn query(self, origin: Vec3, dir: Vec3, mut best_t: f64, query: RayQuery, stats: &mut PictureStats) -> Option<MeshHit> {
        let root = self.nodes.first()?;
        let mut stack = [0u32; 64];
        let mut sp = 1usize;
        stats.boxes = stats.boxes.saturating_add(1);
        if slab(&root.bounds, origin, dir).map_or(true, |(t0, _)| t0 > best_t) {
            return None;
        }
        let mut best: Option<MeshHit> = None;

        // Each node has exactly one parent and can be pushed at most once.
        for _ in 0..self.nodes.len() {
            if sp == 0 {
                break;
            }
            sp -= 1;
            let node = self.nodes.get(crate::idx(*stack.get(sp)?))?;
            if node.count > 0 {
                let end = node.first.checked_add(node.count)?;
                let leaf = self.tris.get(crate::idx(node.first)..crate::idx(end))?;
                for (idx, tri) in (node.first..end).zip(leaf) {
                    if query == RayQuery::Opaque && tri.transmission > 0.35 {
                        continue;
                    }
                    stats.points = stats.points.saturating_add(1);
                    if let Some((t, u, v)) = intersect_tri(origin, dir, tri, best_t) {
                        best_t = t;
                        best = Some(MeshHit { t, u, v, tri_idx: idx });
                        if query != RayQuery::Closest {
                            return best;
                        }
                    }
                }
            } else {
                let l = node.first;
                let r = l.checked_add(1)?;
                stats.boxes = stats.boxes.saturating_add(2);
                let hl = slab(&self.nodes.get(crate::idx(l))?.bounds, origin, dir).filter(|&(t0, _)| t0 <= best_t);
                let hr = slab(&self.nodes.get(crate::idx(r))?.bounds, origin, dir).filter(|&(t0, _)| t0 <= best_t);
                if let (RayQuery::Closest, Some((tl, _)), Some((tr, _))) = (query, hl, hr) {
                    // Closest-hit queries push the farther child first, keeping left-first ties.
                    let (far, near) = if tl <= tr { (r, l) } else { (l, r) };
                    *stack.get_mut(sp)? = far;
                    *stack.get_mut(sp + 1)? = near;
                    sp += 2;
                } else {
                    // Shadow rays always push left then right to preserve early-exit statistics.
                    if hl.is_some() {
                        *stack.get_mut(sp)? = l;
                        sp += 1;
                    }
                    if hr.is_some() {
                        *stack.get_mut(sp)? = r;
                        sp += 1;
                    }
                }
            }
        }
        best
    }

    fn occluded(self, origin: Vec3, dir: Vec3, max_t: f64, stats: &mut PictureStats) -> bool {
        self.query(origin, dir, max_t, RayQuery::Any, stats).is_some()
    }

    /// Shadow-ray occlusion test that lets clear refractive glass (`transmission > 0.35`) transmit
    /// direct sunlight and local emissive light into interiors, cockpits, and optical barrels.
    fn occluded_opaque(self, origin: Vec3, dir: Vec3, max_t: f64, stats: &mut PictureStats) -> bool {
        self.query(origin, dir, max_t, RayQuery::Opaque, stats).is_some()
    }
}

/// Möller–Trumbore ray-triangle intersection in f64 (two-sided, watertight eps guard).
#[inline]
fn intersect_tri(origin: Vec3, dir: Vec3, tri: &WorldTri, max_t: f64) -> Option<(f64, f64, f64)> {
    let pvec = dir.cross(tri.e2);
    let det = tri.e1.dot(pvec);
    // det scales with the triangle's area in square metres. Test the angle
    // against the unit normal so scaling a mesh cannot hide its faces.
    if !det.is_normal() || tri.ng.dot(dir).abs() < 1e-15 {
        return None;
    }
    let inv_det = 1.0 / det;
    let tvec = origin - tri.a;
    let u = tvec.dot(pvec) * inv_det;
    if !(-1e-9..=1.0 + 1e-9).contains(&u) {
        return None;
    }
    let qvec = tvec.cross(tri.e1);
    let v = dir.dot(qvec) * inv_det;
    if !v.is_finite() || v < -1e-9 || u + v > 1.0 + 1e-9 {
        return None;
    }
    let t = tri.e2.dot(qvec) * inv_det;
    if t > LEAST_STEP && t < max_t {
        let u = u.clamp(0.0, 1.0);
        Some((t, u, v.clamp(0.0, 1.0 - u)))
    } else {
        None
    }
}

// ---- Shading + Wireframe -----------------------------------------------------------------

/// Deterministic Fibonacci hemisphere directions (`8` cosine-distributed directions in local +Z
/// hemisphere) for zero-RNG mesh ambient occlusion.
const HEMI_DIRS: [[f64; 3]; 8] = [
    [0.35355339, 0.00000000, 0.93541435],
    [-0.45198512, 0.41391344, 0.78979504],
    [0.06804998, -0.74298924, 0.66583496],
    [0.57845937, 0.59202330, 0.56115342],
    [-0.86996393, -0.07250085, 0.48775647],
    [0.62511417, -0.66322274, 0.41154329],
    [-0.01106651, 0.93956283, 0.34219763],
    [-0.65913068, -0.71300496, 0.23910394],
];

fn mesh_ao(
    bvh: &MeshBvh<'_>,
    p: Vec3,
    n: Vec3,
    bias: f64,
    max_dist: f64,
    steps: u8,
    strength: f64,
    stats: &mut PictureStats,
) -> f64 {
    let strength = strength.clamp(0.0, 1.0);
    if steps == 0 || !(strength > 0.0) {
        return 1.0;
    }
    // Build orthonormal tangent basis `(t, b, n)` deterministically from `n`.
    let helper = if n.z.abs() < 0.9 { Vec3::new(0.0, 0.0, 1.0) } else { Vec3::new(1.0, 0.0, 0.0) };
    let tangent = helper.cross(n).normalized().unwrap_or(Vec3::new(1.0, 0.0, 0.0));
    let bitangent = n.cross(tangent);
    let n_rays = steps.min(u8::try_from(HEMI_DIRS.len()).unwrap_or(u8::MAX));
    let origin = p + n * bias;
    let mut hits = 0u8;
    for &[x, y, z] in HEMI_DIRS.iter().take(usize::from(n_rays)) {
        let dir = (tangent * x + bitangent * y + n * z).normalized().unwrap_or(n);
        if bvh.occluded(origin, dir, max_dist, stats) {
            hits += 1;
        }
    }
    let open = 1.0 - f64::from(hits) / f64::from(n_rays);
    (1.0 - strength) + strength * open
}

#[derive(Clone, Copy)]
struct SampledSurface {
    uv: [f64; 2],
    tangent_normal: Option<[f64; 3]>,
    albedo_linear: [f64; 3],
    albedo_srgb: [f64; 3],
    metallic: f64,
    roughness: f64,
}

/// Sample exported glTF maps once, before any optional CC0 or smart-material layers.
fn sample_baked(frame: HitFrame<'_>, maps: Option<MaterialMaps<'_>>) -> SampledSurface {
    let HitFrame { tri, w, u, v, .. } = frame;
    let [[u0, v0], [u1, v1], [u2, v2]] = tri.uv;
    let uv = [
        f64::from(u0) * w + f64::from(u1) * u + f64::from(u2) * v,
        f64::from(v0) * w + f64::from(v1) * u + f64::from(v2) * v,
    ];
    let mut surface = SampledSurface {
        uv,
        tangent_normal: None,
        albedo_linear: tri.albedo_linear,
        albedo_srgb: tri.albedo_srgb,
        metallic: tri.metallic,
        roughness: tri.roughness,
    };
    if let (true, Some(maps)) = (tri.has_uv, maps) {
        let [uv_u, uv_v] = uv;
        if let (false, Some(tex)) = (tri.has_tint_override, maps.base_colour) {
            let s_lin = tex.sample_srgb_linear_bilinear(uv_u, uv_v);
            for (base, tint) in surface.albedo_linear.iter_mut().zip(s_lin) {
                *base = (*base * tint).clamp(0.0, 1.0);
            }
            surface.albedo_srgb = surface.albedo_linear.map(linear_to_srgb);
        }
        if let Some(tex) = maps.metallic_roughness {
            let [_, roughness, metallic, _] = tex.sample_bilinear(uv_u, uv_v);
            surface.roughness = (surface.roughness * roughness).clamp(0.04, 1.0);
            surface.metallic = (surface.metallic * metallic).clamp(0.0, 1.0);
        }
        if let (true, Some(tex)) = (tri.has_tan, maps.normal) {
            surface.tangent_normal = Some(decode_tangent_normal(tex.sample_bilinear(uv_u, uv_v), maps.normal_scale));
        }
    }
    surface
}

fn shade_mesh_hit(
    bvh: &MeshBvh<'_>,
    cam: &Camera,
    ctx: &ShadeContext,
    o: &MeshPictureOpts<'_, '_, '_>,
    highlights: &[MeshHighlight],
    material_maps: &[MaterialMaps<'_>],
    diagonal: f64,
    seed: i64,
    frame: HitFrame<'_>,
    depth: f64,
    stats: &mut PictureStats,
) -> [f64; 4] {
    let HitFrame { tri, p, dir, mut n, ng: ng_face, w, u, v } = frame;

    // PBR shades its own hits, including secondary bounces, with these same maps.
    let pbr_hit = matches!((o.mode, o.shading), (RenderMode::Shaded, Shading::Pbr(_)))
        && !matches!(o.wireframe, Wireframe::Only { .. });
    let surface = sample_baked(frame, if pbr_hit { None } else { material_maps.get(crate::idx(tri.role_idx)).copied() });
    if let Some(tn) = surface.tangent_normal {
        let [a, b, c] = tri.tan;
        let t_raw = a * w + b * u + c * v;
        if let Some(t) = (t_raw - n * t_raw.dot(n)).normalized() {
            n = perturb_normal(n, t, n.cross(t) * tri.tan_w, tn);
        }
    }

    let mut colour = match o.mode {
        RenderMode::Normals => [(n.x * 0.5 + 0.5).clamp(0.0, 1.0), (n.y * 0.5 + 0.5).clamp(0.0, 1.0), (n.z * 0.5 + 0.5).clamp(0.0, 1.0), 1.0],
        RenderMode::Depth => {
            let proj = (p - cam.eye).dot(cam.forward);
            let span = (ctx.z_far - ctx.z_near).max(LEAST_STEP);
            let v = 1.0 - ((proj - ctx.z_near) / span).clamp(0.0, 1.0);
            [v, v, v, 1.0]
        }
        RenderMode::Matcap => shade_matcap::<false>(cam, surface.albedo_srgb, n),
        RenderMode::Zebra(zebra) => shade_zebra(cam, dir, n, &zebra),
        RenderMode::Shaded => match o.wireframe {
            Wireframe::Only { .. } => {
                // Clean matte surface under wireframe-only inspection.
                let s = 0.72 + 0.28 * n.dot(ctx.classic_light).max(0.0);
                if ctx.linear_blend {
                    let b = srgb_to_linear(236) * s;
                    [b, b, b, 1.0]
                } else {
                    let b = 0.92 * s;
                    [b, b, b, 1.0]
                }
            }
            Wireframe::Off | Wireframe::Overlay { .. } => match o.shading {
                Shading::Classic => shade_classic(ctx, surface.albedo_srgb, n),
                Shading::Studio(studio) => shade_mesh_studio(bvh, cam, ctx, &studio, p, dir, n, ng_face, tri, &surface, stats),
                Shading::Pbr(pbr) => {
                    let params = PbrRenderParams::from_mesh_opts(o);
                    let (hdr, _) = shade_mesh_pbr_hdr(
                        bvh.as_ref(material_maps), ctx, &params, &pbr, frame, pbr.reflection_bounces, seed, stats,
                    );
                    let [r, g, b] = apply_tonemap(hdr, pbr.exposure, pbr.tonemap);
                    [r, g, b, 1.0]
                }
            },
        },
    };

    let mut overlay = |rgb: [u8; 3], alpha: f64| {
        for (dst, channel) in colour.iter_mut().zip(rgb) {
            let value = if ctx.linear_blend { srgb_to_linear(channel) } else { f64::from(channel) / 255.0 };
            *dst = (*dst * (1.0 - alpha) + value * alpha).clamp(0.0, 1.0);
        }
    };

    // Optional anti-aliased screen-space wireframe overlay.
    match o.wireframe {
        Wireframe::Off => {}
        Wireframe::Overlay { width_px, colour: wc } | Wireframe::Only { width_px, colour: wc } => {
            let px_size = cam.tolerance_at(depth, 1.0);
            let [a, b, c] = tri.alt_scale;
            let d_world = (w * a).min(u * b).min(v * c);
            let d_px = d_world / px_size;
            let half_w = (width_px * 0.5).max(0.25);
            if d_px < half_w + 0.5 {
                let alpha = (1.0 - ((d_px - (half_w - 0.5)).clamp(0.0, 1.0))).clamp(0.0, 1.0);
                overlay(wc, alpha);
            }
        }
    }

    // Optional spatial feature highlights (missed tolerance callouts & critical feature outlines)
    // evaluated in the hit part's exact local frame.
    if !highlights.is_empty() {
        let px_size = cam.tolerance_at(depth, 1.0);
        let Some(inverse) = bvh.buffers.0.inv_xforms.get(crate::idx(tri.part_idx)) else { return colour };
        let p_local = transform_point(inverse, p);
        for h in highlights {
            if h.part_index != tri.part_idx {
                continue;
            }
            let sd = h.region.signed_distance(p_local);
            match h.style {
                HighlightStyle::Missed { colour: hc } => {
                    let ring_half = 1.6 * px_size;
                    let alpha = if sd.abs() <= ring_half + 0.5 * px_size {
                        let t = ((sd.abs() - ring_half) / px_size).clamp(0.0, 1.0);
                        0.94 * (1.0 - t) + if sd <= 0.0 { 0.45 * t } else { 0.0 }
                    } else if sd < 0.0 {
                        // Subtle 45-degree screen-space diagonal hatch so missed regions remain
                        // unmistakably readable on any underlying material colour.
                        let phase = rem_euclid(diagonal * 0.14, 1.0);
                        if phase < 0.32 { 0.62 } else { 0.36 }
                    } else {
                        0.0
                    };
                    if alpha > 0.0 {
                        overlay(hc, alpha);
                    }
                }
                HighlightStyle::Outline { colour: hc } => {
                    let ring_half = 1.1 * px_size;
                    if sd.abs() <= ring_half + 0.5 * px_size {
                        let t = ((sd.abs() - ring_half) / px_size).clamp(0.0, 1.0);
                        let alpha = 0.85 * (1.0 - t);
                        if alpha > 0.0 {
                            overlay(hc, alpha);
                        }
                    }
                }
            }
        }
    }

    colour
}

fn shade_mesh_studio(
    bvh: &MeshBvh<'_>,
    cam: &Camera,
    ctx: &ShadeContext,
    studio: &StudioOpts,
    p: Vec3,
    dir: Vec3,
    n: Vec3,
    ng: Vec3,
    tri: &WorldTri,
    surface: &SampledSurface,
    stats: &mut PictureStats,
) -> [f64; 4] {
    let v = dir * -1.0;
    let bias = (ctx.scene_diag * 2e-4).max(LEAST_STEP * 100.0);
    let ao = mesh_ao(bvh, p, ng, bias, ctx.scene_diag * 0.12, studio.ao_steps, studio.ao_strength, stats);
    let shadow = if studio.shadow_steps > 0 && studio.shadow_strength > 0.0 && n.dot(ctx.key_dir) > 0.0 {
        let hit_shadow = bvh.occluded(p + ng * bias, ctx.key_dir, ctx.scene_diag * 2.0, stats);
        let vis = if hit_shadow { 0.0 } else { 1.0 };
        (1.0 - studio.shadow_strength.clamp(0.0, 1.0)) + studio.shadow_strength.clamp(0.0, 1.0) * vis
    } else if n.dot(ctx.key_dir) <= 0.0 {
        1.0 - studio.shadow_strength.clamp(0.0, 1.0)
    } else {
        1.0
    };

    let albedo = if studio.srgb { surface.albedo_linear } else { surface.albedo_srgb };
    // Metallic surfaces reflect tinted specular and attenuate diffuse; rough surfaces broaden highlights.
    let diff_weight = 1.0 - 0.65 * surface.metallic;
    let spec_weight = studio.specular * (0.4 + 1.2 * (1.0 - surface.roughness) + 0.6 * surface.metallic);
    let shininess = (studio.shininess * (1.15 - surface.roughness).max(0.15)).clamp(4.0, 256.0);

    let light = StudioLight { n, v, ao, shadow, specular: spec_weight, shininess };
    let illumination = studio_lighting(cam, ctx, studio, light);
    let strip_contrib = eval_strip_lights(cam, &studio.strip_lights, n, v, surface.roughness, ao);

    let mut out = [1.0; 4];
    let (strip_diff, strip_spec) = strip_contrib.unzip();
    let mut strips = strip_diff.iter().flatten().zip(strip_spec.iter().flatten());
    let lights = illumination.diffuse.into_iter().zip(illumination.key_tint).zip(illumination.rim);
    for (((dst, base), emissive), ((diffuse, tint), rim)) in out.iter_mut().zip(albedo).zip(tri.emissive).zip(lights) {
        let diff = base * diff_weight * diffuse;
        let spec_tint = (1.0 - surface.metallic) * tint + surface.metallic * base;
        let mut col = diff + illumination.spec * spec_tint + rim + emissive;
        if let Some((&s_diff, &s_spec)) = strips.next() {
            let strip_spec_tint = (1.0 - surface.metallic) + surface.metallic * base;
            col += base * diff_weight * s_diff + s_spec * strip_spec_tint;
        }
        *dst = col.clamp(0.0, 1.0);
    }
    out
}

// ---- Photoreal PBR (GGX + HDRI IBL + CC0 Textures + SDF Smart Materials + Bounces) -------

/// Deterministic Vogel-disk 8-point offsets for soft area shadows (zero RNG, zero banding).
const VOGEL_DISK_8: [[f64; 2]; 8] = [
    [0.25000000, 0.00000000],
    [-0.31932325, 0.29245940],
    [0.04885020, -0.55671855],
    [0.44949576, 0.48477474],
    [-0.72858899, -0.07291663],
    [0.54166402, -0.60619752],
    [-0.00797848, 0.87584050],
    [-0.64096839, -0.71315826],
];

/// Evaluate deterministic soft area shadow visibility in `[0, 1]` toward `light_dir`,
/// rotated per sample via a deterministic pixel seed so supersampled penumbras have zero banding.
fn mesh_soft_shadow(
    bvh: MeshBvhRef<'_>,
    p: Vec3,
    ng: Vec3,
    light_dir: Vec3,
    angular_radius: f64,
    bias: f64,
    max_t: f64,
    samples: u8,
    seed: i64,
    stats: &mut PictureStats,
) -> f64 {
    if samples == 0 {
        return 1.0;
    }
    let origin = p + ng * bias;
    if samples == 1 || angular_radius <= 1e-5 {
        return if bvh.occluded_opaque(origin, light_dir, max_t, stats) { 0.0 } else { 1.0 };
    }
    let helper = if light_dir.z.abs() < 0.9 { Vec3::new(0.0, 0.0, 1.0) } else { Vec3::new(1.0, 0.0, 0.0) };
    let u = helper.cross(light_dir).normalized().unwrap_or(Vec3::new(1.0, 0.0, 0.0));
    let v = light_dir.cross(u);
    let ang = hash2(seed, 17, 0x51a3) * core::f64::consts::TAU;
    let ca = blaze_math::cos(ang);
    let sa = blaze_math::sin(ang);
    let n = samples.min(u8::try_from(VOGEL_DISK_8.len()).unwrap_or(u8::MAX));
    let mut lit = 0u8;
    for &[x, y] in VOGEL_DISK_8.iter().take(usize::from(n)) {
        let rx = (x * ca - y * sa) * angular_radius;
        let ry = (x * sa + y * ca) * angular_radius;
        let dir = (light_dir + u * rx + v * ry).normalized().unwrap_or(light_dir);
        if !bvh.occluded_opaque(origin, dir, max_t, stats) {
            lit += 1;
        }
    }
    f64::from(lit) / f64::from(n)
}

/// Deterministic 1-bounce BVH hemisphere global illumination + directional sky visibility +
/// indirect emissive lighting (using Cranley-Patterson rotated cosine-weighted hemisphere rays).
///
/// Returns `(diffuse_irradiance, sky_visibility)`:
/// - Open rays sample the true directional HDRI sky (`sample_environment`).
/// - Occluded rays bounce hit-surface emissive light (e.g. warm hearth windows & cyan ion
///   thrusters lighting nearby wood/stone/nozzles!) plus 1-bounce sunlit diffuse color bleeding.
fn eval_bvh_gi(
    bvh: MeshBvhRef<'_>,
    pbr: &PbrOpts,
    p: Vec3,
    n: Vec3,
    ng: Vec3,
    bias: f64,
    max_t: f64,
    n_rays: u8,
    seed: i64,
    world_up: Vec3,
    dom: blaze_pbr::DominantLight,
    stats: &mut PictureStats,
) -> ([f64; 3], f64) {
    let count = n_rays.min(12);
    if count == 0 {
        return ([0.0; 3], 1.0);
    }
    let helper = if n.z.abs() < 0.9 { Vec3::new(0.0, 0.0, 1.0) } else { Vec3::new(1.0, 0.0, 0.0) };
    let t_ax = helper.cross(n).normalized().unwrap_or(Vec3::new(1.0, 0.0, 0.0));
    let b_ax = n.cross(t_ax);

    let rot = hash2(seed, 31, 0x9e37) * core::f64::consts::TAU;
    let r_jitter = hash2(seed, 53, 0x7f4a);
    let golden = 2.399963229728653; // pi * (3 - sqrt(5))
    let origin = p + ng * bias;
    let ao_reach = max_t * 0.28;

    let mut irr = [0.0f64; 3];
    let mut vis_sum = 0.0f64;
    let mut weight_sum = 0.0f64;

    for i in 0..count {
        // Stratified cosine-weighted hemisphere sample via Malley's disk projection.
        let r2 = (f64::from(i) + 0.15 + 0.70 * fract(r_jitter + f64::from(i) * 0.6180339887)) / f64::from(count);
        let r = blaze_math::sqrt(r2.clamp(0.002, 0.985));
        let phi = rot + f64::from(i) * golden;
        let lx = r * blaze_math::cos(phi);
        let ly = r * blaze_math::sin(phi);
        let lz = blaze_math::sqrt((1.0 - r * r).max(0.001));
        let wi = (t_ax * lx + b_ax * ly + n * lz).normalized().unwrap_or(n);
        if wi.dot(ng) <= 0.015 {
            continue;
        }
        weight_sum += 1.0;
        stats.rays = stats.rays.saturating_add(1);
        if let Some((hit, tri)) = bvh.trace_surface(origin, wi, max_t, stats) {
            if tri.transmission > 0.35 {
                // Clear glass transmits soft sky irradiance into interiors and cockpits!
                let sky = sample_environment(pbr.environment, wi, world_up);
                let tr = (tri.transmission * 0.85).clamp(0.0, 0.9);
                irr = crate::shade::zip_rgb(irr, sky, |a, b| a + b * tr);
                vis_sum += tr;
                continue;
            }
            let mut hn = tri.ng;
            if hn.dot(wi) > 0.0 {
                hn = hn * -1.0;
            }
            // Fast 1-bounce diffuse color bleeding from hit triangle (emissive lights are handled
            // noise-free via deterministic Next-Event Estimation `eval_emissive_nee`!).
            let ndotl = hn.dot(dom.direction).max(0.0);
            let sky_fill = 0.22 + 0.28 * (0.5 + 0.5 * hn.dot(world_up));
            let bounce_scale = (1.0 - tri.metallic * 0.7) * 0.85;
            for ((sum, colour), base) in irr.iter_mut().zip(dom.colour).zip(tri.albedo_linear) {
                let direct_b = colour * pbr.direct_intensity * ndotl * 0.24;
                let amb_b = 0.35 * sky_fill * pbr.ibl_intensity;
                *sum += (base * bounce_scale * (direct_b + amb_b)).min(3.0);
            }
            // Distance-weighted sky visibility for smooth contact AO under eaves & crevices.
            let dist_open = smoothstep_f64(0.0, ao_reach, hit.t) * 0.35;
            vis_sum += dist_open;
        } else {
            let sky = sample_environment(pbr.environment, wi, world_up);
            irr = crate::shade::zip_rgb(irr, sky, |a, b| a + b);
            vis_sum += 1.0;
        }
    }

    if weight_sum <= 0.0 {
        return ([0.0; 3], 1.0);
    }
    let inv = 1.0 / weight_sum;
    let raw_vis = (vis_sum * inv).clamp(0.0, 1.0);
    let ao_vis = (1.0 - pbr.ao_strength) + pbr.ao_strength * raw_vis;
    (irr.map(|c| c * inv), ao_vis)
}

/// Noise-free Next-Event Estimation (NEE) from clustered emissive meshes (e.g. warm brass porch
/// lantern lighting cedar walls & oak doors, or cyan ion thrusters illuminating thruster nozzles
/// and glossy hangar decks).
fn eval_emissive_nee(
    bvh: MeshBvhRef<'_>,
    surf: &SurfacePbr,
    p: Vec3,
    n: Vec3,
    ng: Vec3,
    t_vec: Vec3,
    b_vec: Vec3,
    view_v: Vec3,
    bias: f64,
    stats: &mut PictureStats,
) -> [f64; 3] {
    let mut out = [0.0f64; 3];
    if bvh.emissive_count == 0 {
        return out;
    }
    let origin = p + ng * bias;
    for light in bvh.emissive_lights.iter().take(bvh.emissive_count) {
        let to_l = light.pos - p;
        let d2 = to_l.dot(to_l);
        if !d2.is_finite() || d2 <= 0.0 {
            continue;
        }
        let d = blaze_math::sqrt(d2);
        if d <= light.radius * 0.65 {
            continue;
        }
        let l_dir = to_l * (1.0 / d);
        if n.dot(l_dir) <= 1e-4 || ng.dot(l_dir) <= 0.0 {
            continue;
        }
        let atten = 1.0 / (4.0 * core::f64::consts::PI * (d2 + light.radius * light.radius * 0.65));
        let [r, g, b] = light.power;
        let max_rad = r.max(g).max(b) * atten;
        if max_rad < 4e-3 {
            continue;
        }
        let max_t = (d - light.radius * 0.92 - bias).max(bias);
        if max_t > bias && bvh.occluded_opaque(origin, l_dir, max_t, stats) {
            continue;
        }
        let brdf = eval_direct_brdf(surf, n, t_vec, b_vec, view_v, l_dir);
        // Scale radiant flux slightly so real-world-sized bulbs/thrusters cast natural visible pools.
        let gain = 3.2 * atten;
        for ((dst, reflectance), power) in out.iter_mut().zip(brdf).zip(light.power) {
            *dst += reflectance * power * gain;
        }
    }
    out
}

/// Shade a primary miss ray in linear HDR: environment-matched PBR ground (alpine stone/meadow
/// terrain, glossy paneled hangar floor with real aircraft reflections, or photographic studio
/// sweep) fading smoothly into the procedural HDRI environment & atmospheric horizon.
fn shade_pbr_miss_hdr(
    bvh: MeshBvhRef<'_>,
    ctx: &ShadeContext,
    o: &PbrRenderParams<'_>,
    pbr: &PbrOpts,
    origin: Vec3,
    dir: Vec3,
    seed: i64,
    stats: &mut PictureStats,
) -> ([f64; 3], f64, GBufferPixel) {
    let world_up = Vec3::new(0.0, 0.0, 1.0);
    let [bg_r, bg_g, bg_b, _] = ctx.bg_linear;
    let env_hdr = if pbr.env_background {
        sample_environment(pbr.environment, dir, world_up)
    } else {
        [bg_r, bg_g, bg_b]
    };

    if pbr.ground_plane && !bvh.scene_bounds.is_empty() && dir.z < -1e-6 {
        let z_floor = bvh.scene_bounds.lo.z - (ctx.scene_diag * 1e-4).max(1e-5);
        let t = (z_floor - origin.z) / dir.z;
        if t.is_finite() && t > LEAST_STEP {
            let p = origin + dir * t;
            let cx = 0.5 * (bvh.scene_bounds.lo.x + bvh.scene_bounds.hi.x);
            let cy = 0.5 * (bvh.scene_bounds.lo.y + bvh.scene_bounds.hi.y);
            let dx = p.x - cx;
            let dy = p.y - cy;
            let dist_sq = dx * dx + dy * dy;
            let dist = if dist_sq.is_finite() { blaze_math::sqrt(dist_sq.max(0.0)) } else { f64::INFINITY };
            let max_r = ctx.scene_diag * 14.0;
            // Smooth horizon atmosphere target (slightly above z=0 so floor dissolves seamlessly into sky haze, zero dark band!).
            let horizon_dir = Vec3::new(dir.x, dir.y, 0.018).normalized().unwrap_or(dir);
            let horizon_hdr = if pbr.env_background {
                sample_environment(pbr.environment, horizon_dir, world_up)
            } else {
                [bg_r, bg_g, bg_b]
            };
            if dist < max_r {
                let fade = 1.0 - smoothstep_f64(max_r * 0.16, max_r, dist);
                let mut n = world_up;
                let t_ax = Vec3::new(1.0, 0.0, 0.0);
                let b_ax = Vec3::new(0.0, 1.0, 0.0);
                let v = dir * -1.0;
                let bias = (ctx.scene_diag * 2e-4).max(1e-4);
                let dom = dominant_light(pbr.environment, world_up);

                // Procedural environment-matched PBR ground material!
                let (ground_albedo, ground_rough, ground_reflect) = match pbr.environment {
                    EnvironmentPreset::GoldenHour | EnvironmentPreset::OvercastSky => {
                        // Photographic alpine mountain clearing: mossy dark forest loam, dry pine
                        // needles, weathered meadow grass tufts, and crushed slate drainage gravel.
                        let macro_n = fbm3(Vec3::new(p.x * 0.14, p.y * 0.14, 0.4), 4);
                        let mid_n = fbm3(Vec3::new(p.x * 0.72 + 2.3, p.y * 0.72 - 1.7, 1.2), 4);
                        let fine_n = fbm3(Vec3::new(p.x * 4.8, p.y * 4.8, 2.7), 3);
                        let pebbles = fbm3(Vec3::new(p.x * 16.0, p.y * 16.0, 4.1), 2);
                        let apron = 1.0 - smoothstep_f64(ctx.scene_diag * 0.30, ctx.scene_diag * 0.62, dist);
                        let meadow_col = [
                            0.048 + 0.045 * macro_n + 0.028 * mid_n + 0.014 * fine_n,
                            0.072 + 0.056 * macro_n + 0.025 * fine_n,
                            0.028 + 0.018 * macro_n,
                        ];
                        let loam_col = [
                            0.082 + 0.042 * mid_n + 0.025 * fine_n,
                            0.058 + 0.032 * mid_n + 0.018 * fine_n,
                            0.036 + 0.018 * mid_n,
                        ];
                        let gravel_col = [
                            0.115 + 0.055 * pebbles + 0.032 * fine_n,
                            0.110 + 0.050 * pebbles + 0.030 * fine_n,
                            0.102 + 0.045 * pebbles + 0.025 * fine_n,
                        ];
                        let w_loam = smoothstep_f64(0.36, 0.72, mid_n * 0.7 + macro_n * 0.3);
                        let forest_col = crate::shade::zip_rgb(meadow_col, loam_col, |a, b| a + (b - a) * w_loam);
                        let w_g = (apron * (0.50 + 0.50 * mid_n)).clamp(0.0, 1.0);
                        let col = crate::shade::zip_rgb(forest_col, gravel_col, |a, b| a + (b - a) * w_g);
                        // Crisp multi-scale raking micro-bump so low golden-hour sun catches soil & gravel!
                        let gx = (fbm3(Vec3::new((p.x + 0.045) * 3.6, p.y * 3.6, 0.9), 3)
                            - fbm3(Vec3::new((p.x - 0.045) * 3.6, p.y * 3.6, 0.9), 3))
                            + 0.45 * (fbm3(Vec3::new((p.x + 0.015) * 14.0, p.y * 14.0, 2.2), 2)
                                - fbm3(Vec3::new((p.x - 0.015) * 14.0, p.y * 14.0, 2.2), 2));
                        let gy = (fbm3(Vec3::new(p.x * 3.6, (p.y + 0.045) * 3.6, 0.9), 3)
                            - fbm3(Vec3::new(p.x * 3.6, (p.y - 0.045) * 3.6, 0.9), 3))
                            + 0.45 * (fbm3(Vec3::new(p.x * 14.0, (p.y + 0.015) * 14.0, 2.2), 2)
                                - fbm3(Vec3::new(p.x * 14.0, (p.y - 0.015) * 14.0, 2.2), 2));
                        n = Vec3::new(-gx * 0.48, -gy * 0.48, 1.0).normalized().unwrap_or(world_up);
                        let rough = (0.88 - 0.16 * w_g + 0.08 * fine_n).clamp(0.62, 0.97);
                        (col, rough, 0.0)
                    }
                    EnvironmentPreset::HangarBay => {
                        // Polished dark concrete/epoxy aerospace hangar deck with crisp 2.0m expansion joints!
                        let tile = 1.8;
                        let fx = rem_euclid(p.x / tile, 1.0);
                        let fy = rem_euclid(p.y / tile, 1.0);
                        let seam = ((fx.min(1.0 - fx) / 0.012).min(fy.min(1.0 - fy) / 0.012)).clamp(0.0, 1.0);
                        let wear = fbm3(Vec3::new(p.x * 0.65, p.y * 0.65, 0.3), 4);
                        let micro = fbm3(Vec3::new(p.x * 3.8, p.y * 3.8, 1.7), 2);
                        let base_v = (0.72 + 0.38 * wear) * (0.45 + 0.55 * seam);
                        let [r, g, b] = pbr.ground_colour;
                        let col = [r * base_v, g * base_v * 1.02, b * base_v * 1.06];
                        let rough = (0.24 + 0.20 * (1.0 - wear) + 0.06 * micro + 0.35 * (1.0 - seam)).clamp(0.16, 0.85);
                        (col, rough, 0.42 * seam)
                    }
                    EnvironmentPreset::StudioSoftbox => {
                        // Sleek satin commercial studio sweep floor with subtle contact-hardening reflection.
                        let subtle = 0.95 + 0.08 * fbm3(Vec3::new(p.x * 0.6, p.y * 0.6, 0.2), 2);
                        let col = pbr.ground_colour.map(|c| c * subtle);
                        (col, 0.24, 0.34)
                    }
                };

                let (gi_irr, sky_vis) = eval_bvh_gi(
                    bvh,
                    pbr,
                    p,
                    n,
                    world_up,
                    bias,
                    ctx.scene_diag * 2.2,
                    pbr.ao_steps.min(8),
                    seed,
                    world_up,
                    dom,
                    stats,
                );
                let shadow = mesh_soft_shadow(
                    bvh,
                    p,
                    world_up,
                    dom.direction,
                    dom.angular_radius,
                    bias,
                    ctx.scene_diag * 3.5,
                    pbr.shadow_samples,
                    seed,
                    stats,
                );
                let ground_surf = SurfacePbr {
                    base_colour: ground_albedo,
                    metallic: 0.0,
                    roughness: ground_rough,
                    ao: sky_vis,
                    ..SurfacePbr::DEFAULT
                };
                let direct = eval_direct_brdf(&ground_surf, n, t_ax, b_ax, v, dom.direction);
                let mut ibl = eval_ibl_with_irradiance(
                    pbr.environment,
                    &ground_surf,
                    n,
                    t_ax,
                    b_ax,
                    v,
                    world_up,
                    pbr.ibl_intensity,
                    if pbr.ao_steps > 0 { Some(gi_irr) } else { None },
                );

                // VNDF rough GGX glossy floor reflection on Hangar/Studio floors: sharp at contact,
                // naturally softening with distance just like real concrete and studio floors!
                if ground_reflect > 0.05 && pbr.reflection_bounces > 0 {
                    let ndotv = n.dot(v).clamp(1e-4, 1.0);
                    let u1 = hash2(seed, 71, 0x4b1d);
                    let u2 = hash2(seed, 89, 0x8c3a);
                    let r_dir = sample_ggx_vndf(v, n, t_ax, b_ax, (ground_rough * 0.62).clamp(0.04, 0.45), 0.0, u1, u2);
                    if r_dir.z > 0.01 {
                        stats.rays = stats.rays.saturating_add(1);
                        if let Some((rhit, rtri)) = bvh.trace_surface(p + world_up * bias, r_dir, ctx.scene_diag * 3.0, stats) {
                            let rp = p + world_up * bias + r_dir * rhit.t;
                            let frame = rhit.frame(rtri, rp, r_dir, MeshNormalSource::Shading);
                            let (rcol, _) = shade_mesh_pbr_hdr(
                                bvh, ctx, o, pbr, frame, 0, seed ^ 0x2a7, stats,
                            );
                            let [fres, _, _] = fresnel_schlick_roughness(ndotv, [0.05; 3], ground_rough);
                            let dist_fade = (1.0 - smoothstep_f64(0.0, ctx.scene_diag * 1.4, rhit.t)).max(0.15);
                            let rw_blend = (ground_reflect * (0.35 + 1.8 * fres) * dist_fade).clamp(0.0, 0.65);
                            ibl = crate::shade::zip_rgb(ibl, rcol, |a, b| a * (1.0 - rw_blend * 0.5) + b * rw_blend);
                        }
                    }
                }

                let nee = eval_emissive_nee(bvh, &ground_surf, p, n, world_up, t_ax, b_ax, v, bias, stats);
                let floor_hdr = lit_rgb(direct, dom.colour, pbr.direct_intensity, shadow, ibl, nee);
                let blended = crate::shade::zip_rgb(horizon_hdr, floor_hdr, |a, b| a + (b - a) * fade);
                let gp = GBufferPixel {
                    albedo: blaze_cad_mesh::geom::narrow(ground_albedo),
                    normal: blaze_cad_mesh::geom::narrow(n.to_array()),
                    depth: t,
                    preserve: if fade < 0.25 { 0.85 } else { 0.0 },
                };
                return (blended, t, gp);
            }
            return (horizon_hdr, f64::INFINITY, GBufferPixel::SKY);
        }
    }

    (env_hdr, f64::INFINITY, GBufferPixel::SKY)
}

fn lit_rgb(
    direct: [f64; 3], colour: [f64; 3], intensity: f64, shadow: f64, ibl: [f64; 3], nee: [f64; 3],
) -> [f64; 3] {
    let direct = crate::shade::zip_rgb(direct, colour, |d, c| d * c * intensity * shadow);
    let reflected = crate::shade::zip_rgb(direct, ibl, |d, i| d + i);
    crate::shade::zip_rgb(reflected, nee, |r, e| r + e)
}

fn shade_pbr_miss(
    bvh: MeshBvhRef<'_>,
    ctx: &ShadeContext,
    o: &PbrRenderParams<'_>,
    pbr: &PbrOpts,
    origin: Vec3,
    dir: Vec3,
    seed: i64,
    stats: &mut PictureStats,
) -> ([f64; 4], f64) {
    let (hdr, t, _) = shade_pbr_miss_hdr(bvh, ctx, o, pbr, origin, dir, seed, stats);
    if pbr.env_background || t.is_finite() {
        let [r, g, b] = apply_tonemap(hdr, pbr.exposure, pbr.tonemap);
        ([r, g, b, 1.0], t)
    } else {
        (ctx.bg_linear, f64::INFINITY)
    }
}

#[derive(Clone, Copy)]
struct HitFrame<'a> {
    tri: &'a WorldTri,
    p: Vec3,
    dir: Vec3,
    n: Vec3,
    ng: Vec3,
    w: f64,
    u: f64,
    v: f64,
}

impl<'a> MeshBvhRef<'a> {
    /// Resolve the triangle before shading a secondary ray.
    fn trace_surface(self, origin: Vec3, dir: Vec3, max_t: f64, stats: &mut PictureStats) -> Option<(MeshHit, &'a WorldTri)> {
        let hit = self.trace(origin, dir, max_t, stats)?;
        let tri = self.tris.get(crate::idx(hit.tri_idx))?;
        Some((hit, tri))
    }
}

impl MeshHit {
    fn frame<'a>(&self, tri: &'a WorldTri, p: Vec3, dir: Vec3, source: MeshNormalSource) -> HitFrame<'a> {
        let w = (1.0 - self.u - self.v).max(0.0);
        let normal = match source {
            MeshNormalSource::Shading => (tri.n0 * w + tri.n1 * self.u + tri.n2 * self.v).normalized().unwrap_or(tri.ng),
            MeshNormalSource::Geometric => tri.ng,
        };
        // Orient both normals toward the camera for double-sided surfaces.
        let facing = |n: Vec3| if n.dot(dir) > 0.0 { n * -1.0 } else { n };
        HitFrame { tri, p, dir, n: facing(normal), ng: facing(tri.ng), w, u: self.u, v: self.v }
    }
}

/// Evaluate linear HDR radiance + G-buffer pixel guidance (`albedo`, `normal`, `preserve`) at a
/// mesh hit using `blaze-pbr` (Cook-Torrance GGX + VNDF rough reflections + 1-bounce BVH GI +
/// emissive NEE + CC0 textures + SDF smart-material wear/grime + closed-solid glass pass-through).
fn shade_mesh_pbr_hdr(
    bvh: MeshBvhRef<'_>,
    ctx: &ShadeContext,
    o: &PbrRenderParams<'_>,
    pbr: &PbrOpts,
    frame: HitFrame<'_>,
    bounces_left: u8,
    seed: i64,
    stats: &mut PictureStats,
) -> ([f64; 3], GBufferPixel) {
    let HitFrame { tri, p, dir, n: n_base, ng, w, u, v: v_bary } = frame;
    let world_up = Vec3::new(0.0, 0.0, 1.0);
    let view_v = dir * -1.0;

    // Build orthonormal tangent frame `(t_vec, b_vec, n_base)`.
    let (t_vec, b_vec) = if tri.has_tan {
        let [a, b, c] = tri.tan;
        let t_interp = a * w + b * u + c * v_bary;
        let t_orth = (t_interp - n_base * n_base.dot(t_interp)).normalized().unwrap_or_else(|| {
            let helper = if n_base.z.abs() < 0.9 { Vec3::new(0.0, 0.0, 1.0) } else { Vec3::new(1.0, 0.0, 0.0) };
            helper.cross(n_base).normalized().unwrap_or(Vec3::new(1.0, 0.0, 0.0))
        });
        (t_orth, n_base.cross(t_orth) * tri.tan_w)
    } else {
        let helper = if n_base.z.abs() < 0.9 { Vec3::new(0.0, 0.0, 1.0) } else { Vec3::new(1.0, 0.0, 0.0) };
        let t_orth = helper.cross(n_base).normalized().unwrap_or(Vec3::new(1.0, 0.0, 0.0));
        (t_orth, n_base.cross(t_orth))
    };

    let role = crate::idx(tri.role_idx);
    let maps = bvh.material_maps.get(role).copied().or_else(|| bvh.maps.get(role).map(|m| m.view(bvh.pixels)));
    let baked = sample_baked(frame, maps);
    let mut surf = SurfacePbr {
        base_colour: baked.albedo_linear,
        metallic: baked.metallic,
        roughness: baked.roughness,
        ao: 1.0,
        emissive: tri.emissive,
        clearcoat: tri.clearcoat,
        clearcoat_roughness: tri.clearcoat_roughness,
        anisotropy: tri.anisotropy,
        sheen_colour: tri.sheen_colour,
        sheen_roughness: tri.sheen_roughness,
        transmission: tri.transmission,
        ior: tri.ior,
    };

    let mut n = n_base;
    let uv = baked.uv;
    let mut combined_tn = baked.tangent_normal;
    if let (true, Some(Some(part_nmap))) = (tri.has_uv, o.part_normal_maps.get(crate::idx(tri.part_idx))) {
        let detail = sample_bilinear_normal(part_nmap, uv, 1.0);
        combined_tn = Some(match combined_tn {
            Some(base) => rnm_blend(base, detail),
            None => detail,
        });
    }

    if let Some(look) = o.material_looks.get(role) {
        let pack = &look.textures;
        let [u_coord, v_coord] = uv;
        let [scale_u, scale_v] = pack.uv_scale;
        let scaled_uv = [u_coord * scale_u, v_coord * scale_v];
        let sample_map = |tex: &TextureView<'_>| -> [f64; 4] {
            if tri.has_uv {
                if pack.hex_tile { sample_hex_tile(tex, scaled_uv, 0.45) } else { sample_bilinear(tex, scaled_uv) }
            } else {
                sample_triplanar(tex, p, n_base, 1.0 / scale_u.max(1e-3), pack.hex_tile)
            }
        };
        if let (false, Some(tex)) = (tri.has_tint_override, &pack.albedo) {
            let s = if tri.has_uv {
                if pack.hex_tile { sample_hex_tile_srgb(tex, scaled_uv, 0.45) } else { sample_bilinear_srgb(tex, scaled_uv) }
            } else {
                sample_triplanar_srgb(tex, p, n_base, 1.0 / scale_u.max(1e-3), pack.hex_tile)
            };
            for (base, tint) in surf.base_colour.iter_mut().zip(s) {
                *base *= tint;
            }
        }
        if let Some(orm_tex) = &pack.orm {
            let [ao, roughness, metallic, _] = sample_map(orm_tex);
            surf.ao *= ao.clamp(0.0, 1.0);
            surf.roughness = (roughness * surf.roughness).clamp(0.04, 1.0);
            surf.metallic = (metallic * surf.metallic).clamp(0.0, 1.0);
        }
        if let Some(tex) = &pack.normal {
            if tri.has_uv {
                let detail = if pack.hex_tile {
                    sample_hex_tile_normal(tex, scaled_uv, 0.45, pack.normal_scale)
                } else {
                    sample_bilinear_normal(tex, scaled_uv, pack.normal_scale)
                };
                combined_tn = Some(match combined_tn {
                    Some(base) => rnm_blend(base, detail),
                    None => detail,
                });
            } else {
                n = sample_triplanar_normal(tex, p, n_base, 1.0 / scale_u.max(1e-3), pack.hex_tile, pack.normal_scale);
            }
        }
    }
    if let Some(tn) = combined_tn {
        n = perturb_normal(n_base, t_vec, b_vec, tn);
    }
    // Keep the perturbed normal in the front-facing hemisphere.
    if n != n_base && n.dot(view_v) < 0.02 {
        n = (n + view_v * (0.04 - n.dot(view_v))).normalized().unwrap_or(n_base);
    }

    if let Some(look) = o.material_looks.get(role) {
        // 2. Apply SDF-mask smart-material layering (edge wear, crevice grime, upward dust, macro breakup).
        let masks = if tri.has_col {
            let [[a0, r0, c0, h0], [a1, r1, c1, h1], [a2, r2, c2, h2]] = tri.col;
            SurfaceMasks {
                ao: a0 * w + a1 * u + a2 * v_bary,
                curvature: r0 * w + r1 * u + r2 * v_bary,
                cavity: c0 * w + c1 * u + c2 * v_bary,
                height: h0 * w + h1 * u + h2 * v_bary,
            }
        } else {
            SurfaceMasks::NEUTRAL
        };
        // Keep the sampled lattice position inside the validated bounds
        // even when a distant ray loses precision in origin + dir * t.
        let surface_p = tri.a + tri.e1 * u + tri.e2 * v_bary;
        surf = apply_smart_material(surf, masks, surface_p, n, world_up, &look.smart, pbr.instance_wear);
    } else if tri.has_col {
        // Even without an explicit SmartMaterial, honor baked SDF AO in `COLOR_0.r`.
        let [[a, ..], [b, ..], [c, ..]] = tri.col;
        let baked_ao = a * w + b * u + c * v_bary;
        surf.ao *= baked_ao.clamp(0.0, 1.0);
    }

    // 3. Direct dominant light + 1-bounce BVH hemisphere GI (directional sky visibility,
    //    color bleeding, and indirect emissive light!) combined with baked SDF & texture AO.
    let bias = (ctx.scene_diag * 2e-4).max(LEAST_STEP * 100.0);
    let dom = dominant_light(pbr.environment, world_up);
    let micro_ao = surf.ao.clamp(0.0, 1.0);
    let gi_steps = if bounces_left == pbr.reflection_bounces {
        pbr.ao_steps
    } else if bounces_left + 1 == pbr.reflection_bounces {
        // Enclosed interiors & optical barrels seen through glass still need true occlusion/GI
        // so interior rooms stay warmly enclosed instead of leaking unoccluded outdoor sky!
        pbr.ao_steps.min(3)
    } else {
        0
    };
    let gi_override = if gi_steps > 0 {
        let (gi_irr, rt_ao) = eval_bvh_gi(
            bvh,
            pbr,
            p,
            n,
            ng,
            bias,
            ctx.scene_diag * 2.2,
            gi_steps,
            seed,
            world_up,
            dom,
            stats,
        );
        surf.ao = (micro_ao * rt_ao).clamp(0.0, 1.0);
        Some(gi_irr.map(|v| v * micro_ao))
    } else {
        None
    };

    // 4. Direct dominant light with Cranley-Patterson rotated Vogel-disk soft area shadows.
    let shadow = if n.dot(dom.direction) > 0.0 {
        let s_samples = if bounces_left == pbr.reflection_bounces { pbr.shadow_samples } else { pbr.shadow_samples.min(1) };
        mesh_soft_shadow(bvh, p, ng, dom.direction, dom.angular_radius, bias, ctx.scene_diag * 2.5, s_samples, seed, stats)
    } else {
        0.0
    };
    let direct = eval_direct_brdf(&surf, n, t_vec, b_vec, view_v, dom.direction);

    // 5. Environment IBL (1-bounce GI diffuse + prefiltered GGX specular + clearcoat + sheen).
    let mut ibl = eval_ibl_with_irradiance(
        pbr.environment,
        &surf,
        n,
        t_vec,
        b_vec,
        view_v,
        world_up,
        pbr.ibl_intensity,
        gi_override,
    );

    // 6. Real BVH secondary ray bounces for glossy/metallic reflections & refractive glass canopies!
    if bounces_left > 0 {
        let ndotv = n.dot(view_v).clamp(1e-4, 1.0);
        let f = fresnel_schlick_roughness(ndotv, surf.f0(), surf.roughness);

        // Glossy / metallic / clearcoat VNDF GGX rough reflection bounce (contact hardening!).
        let spec_strength = (1.0 - surf.roughness).max(surf.clearcoat * (1.0 - surf.clearcoat_roughness));
        if spec_strength > 0.30 {
            let eff_r = if surf.clearcoat > 0.35 && surf.clearcoat_roughness < surf.roughness {
                surf.clearcoat_roughness
            } else {
                surf.roughness
            };
            let u1 = hash2(seed, 101, 0x6c4e);
            let u2 = hash2(seed, 137, 0x3b91);
            let r_dir = if eff_r < 0.06 {
                (n * (2.0 * ndotv) - view_v).normalized().unwrap_or(n)
            } else {
                sample_ggx_vndf(view_v, n, t_vec, b_vec, eff_r * 0.72, surf.anisotropy, u1, u2)
            };
            if r_dir.dot(ng) > 0.02 {
                stats.rays = stats.rays.saturating_add(1);
                if let Some((rhit, rtri)) = bvh.trace_surface(p + ng * bias, r_dir, ctx.scene_diag * 3.0, stats) {
                    let rp = p + ng * bias + r_dir * rhit.t;
                    let frame = rhit.frame(rtri, rp, r_dir, MeshNormalSource::Shading);
                    let (bounce_col, _) = shade_mesh_pbr_hdr(
                        bvh, ctx, o, pbr, frame, bounces_left - 1, seed ^ 0x5c3, stats,
                    );
                    let blend = ((spec_strength - 0.32) / 0.68).clamp(0.0, 0.85);
                    for ((dst, bounced), fresnel) in ibl.iter_mut().zip(bounce_col).zip(f) {
                        *dst = *dst * (1.0 - blend * fresnel) + bounced * blend * fresnel;
                    }
                }
            }
        }

        // Physical dielectric transmission bounce (sees interior cockpit / cabin rooms through
        // closed-solid CAD glass slabs by stepping cleanly past the glass exit face!).
        if surf.transmission > 0.05 {
            let eta = 1.0 / surf.ior.max(1.0);
            let k = (1.0 - eta * eta * (1.0 - ndotv * ndotv)).max(0.0);
            let refract_dir = ((view_v * -eta) + n * (eta * ndotv - blaze_math::sqrt(k))).normalized().unwrap_or(dir);
            let mut t_origin = p - ng * (bias * 2.0);
            let mut ray_dir = refract_dir;
            let mut behind_opt: Option<[f64; 3]> = None;
            // Allow stepping across up to 2 transmissive glass boundaries (entry -> exit face of solid pane!)
            for _step in 0..3 {
                stats.rays = stats.rays.saturating_add(1);
                if let Some((thit, ttri)) = bvh.trace_surface(t_origin, ray_dir, ctx.scene_diag * 3.0, stats) {
                    let tp = t_origin + ray_dir * thit.t;
                    if ttri.transmission > 0.05 && ttri.part_idx == tri.part_idx {
                        // Exiting the back face of the same solid CAD glass pane: continue straight into the interior!
                        t_origin = tp + ray_dir * (bias * 3.0);
                        ray_dir = dir;
                        continue;
                    }
                    let frame = thit.frame(ttri, tp, ray_dir, MeshNormalSource::Shading);
                    let (behind, _) = shade_mesh_pbr_hdr(
                        bvh, ctx, o, pbr, frame, bounces_left - 1, seed ^ 0x9b1, stats,
                    );
                    behind_opt = Some(behind);
                    break;
                } else {
                    break;
                }
            }
            if let Some(behind) = behind_opt {
                let tr = surf.transmission.clamp(0.0, 1.0);
                for (((dst, fresnel), transmitted), base) in ibl.iter_mut().zip(f).zip(behind).zip(surf.base_colour) {
                    let wt = (1.0 - fresnel) * tr;
                    *dst = *dst * (1.0 - wt * 0.90) + transmitted * base * wt;
                }
            }
        }
    }

    // 7. Noise-free Next-Event Estimation from local emissive meshes (porch lanterns, interior
    //    Edison lamps visible through glass windows, cockpit HUDs, and cyan ion cores).
    let nee = if bounces_left + 1 >= pbr.reflection_bounces {
        eval_emissive_nee(bvh, &surf, p, n, ng, t_vec, b_vec, view_v, bias, stats)
    } else {
        [0.0; 3]
    };

    let lit = lit_rgb(direct, dom.colour, pbr.direct_intensity, shadow, ibl, nee);
    let hdr = crate::shade::zip_rgb(lit, surf.emissive, |c, e| (c + e).max(0.0));
    let [r, g, b] = surf.emissive;
    let emax = r.max(g).max(b);
    let preserve = if emax > 0.4 || surf.transmission > 0.25 {
        0.95
    } else if surf.roughness < 0.14 && (surf.metallic > 0.6 || surf.clearcoat > 0.7) {
        0.65
    } else {
        0.0
    };
    let gp = GBufferPixel {
        albedo: blaze_cad_mesh::geom::narrow(surf.base_colour),
        normal: blaze_cad_mesh::geom::narrow(n.to_array()),
        depth: 0.0, // filled with primary hit.t by caller
        preserve,
    };
    (hdr, gp)
}

#[inline]
fn smoothstep_f64(edge0: f64, edge1: f64, x: f64) -> f64 {
    let span = edge1 - edge0;
    if !span.is_normal() {
        return if x > edge0 { 1.0 } else { 0.0 };
    }
    let t = ((x - edge0) / span).clamp(0.0, 1.0);
    t * t * (3.0 - 2.0 * t)
}
