//! WHAT THE CAD LIBRARY HANDS TO THE WORLD (docs/plan/design/end-state.md, D183): parts as a
//! binary glTF, verified solids as binary STL, 2D cross-sections as vector SVG, images as PNG,
//! and a one-line-per-part summary for a person or an agent.
//!
//! | module | what |
//! |---|---|
//! | [`scene`] | [`Scene`], [`Part`], [`Material`], [`MaterialTextures`], [`TexturePack`] and what a part carries: [`Transform`], [`MassFacts`], [`Joint`], [`Collider`], [`Lod`] |
//! | [`glb`] | [`glb()`], [`glb_textured()`]: glTF 2.0 in one `.glb`, float or [`KHR_mesh_quantization`](Encoding::Quantized), UVs, tangents, embedded PNG textures |
//! | [`glb_read`] | [`read_glb()`]: binary glTF 2.0 reader reconstructing meshes, hierarchy, PBR materials, and decoded PNG images |
//! | [`step`] | [`step()`], [`step_primitive()`], [`step_mesh()`]: ISO 10303-21 STEP AP214 exporter with native analytic surfaces (`PLANE`, `CYLINDRICAL_SURFACE`, `SPHERICAL_SURFACE`, `CONICAL_SURFACE`, `TOROIDAL_SURFACE`) and exact planar `MANIFOLD_SOLID_BREP` from verified meshes |
//! | [`threemf`] | [`threemf()`], [`threemf_mesh()`]: pure `#![no_std]` 3MF OPC ZIP+XML exporter with multi-part assemblies, transforms, units, and `<m:colorgroup>` AMS color palettes |
//! | [`obj`] | [`obj()`], [`obj_verified()`], [`read_obj()`], [`read_obj_welded()`]: deterministic Wavefront OBJ writer and strict bounded reader |
//! | [`stl`] | [`stl()`]: standard binary STL from a verified closed manifold mesh, in mm or m |
//! | [`stl_read`] | [`read_stl()`], [`read_stl_binary()`], [`read_stl_ascii()`], [`read_stl_welded()`]: strict bounded binary & ASCII STL reader |
//! | [`svg`] | [`svg()`]: standalone SVG 1.1 2D cross-section via Marching Squares with saddle decider |
//! | [`blueprint`] | [`blueprint()`]: 1200×900 4-view (`Top`, `Front`, `Right`, `Iso`) dimensioned vector engineering blueprint SVG with sharp/silhouette edges and ISO title block |
//! | [`png`] | [`png()`], [`decode_png()`]: an RGBA8 or 8-bit grey PNG encoder and decoder, zlib on blaze-deflate, CRC-32 per chunk |
//! | [`summary`] | [`summary()`]: one part per line, plain text |
//! | `json` | the JSON emitter the glTF's JSON chunk is written with, on blaze-text |
//!
//! # The same bytes everywhere
//!
//! Every output is a function of its input alone (rule 25): keys in a fixed order, numbers in
//! the shortest form that reads back as the same `f64` (blaze-text's writer, never `core::fmt`),
//! no hash table iterated, nothing read from a clock, the environment or a thread. Two exports
//! of one scene are byte-identical, and the tests hold one single-triangle `.glb` byte for byte.
//!
//! # Memory
//!
//! Every function that allocates takes the allocator of its output (`alloc`) and of its scratch
//! (`scratch`) and returns a typed error naming a refusal; nothing allocates through `Global`.
//! Keep the output allocator alive until the result is consumed. Release `cap::Vec` outputs,
//! decoded images and loaded OBJ, STL and GLB records with `drop_with(alloc)` or guard them
//! with `blaze_own::LinearGuard` before subsequent fallible work.

#![no_std]
#![feature(allocator_api, register_tool, custom_inner_attributes, default_field_values)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap};

fn guard<'a, T: DropWith<Alloc<'a>> + 'a>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> LinearGuard<T, impl FnOnce(T) + 'a> {
    LinearGuard::new(value, move |owned: T| owned.drop_with(alloc))
}

/// Release scratch or unfinished output storage through its original allocator on every exit path.
fn work_vec<'a, T: 'a>(
    capacity: usize,
    alloc: Alloc<'a>,
) -> Result<LinearGuard<cap::Vec<T>, impl FnOnce(cap::Vec<T>) + 'a>, AllocFailure> {
    let buf = with alloc = alloc { cap::Vec::try_with_capacity(capacity)? };
    Ok(guard(buf, alloc))
}

// TryFromIntError carries only the range failure. Name it in the caller's error domain.
fn checked_int<T, U, E>(value: T, overflow: E) -> Result<U, E>
where
    U: TryFrom<T, Error = core::num::TryFromIntError>,
{
    match U::try_from(value) {
        Ok(n) => Ok(n),
        Err(_) => Err(overflow),
    }
}

const MM_PER_M: f64 = 1000.0;
const MM_PER_INCH: f64 = 25.4;

pub mod blueprint;
pub mod flecs;
pub mod glb;
pub mod glb_read;
mod json;
pub mod obj;
mod plant;
pub mod png;
pub mod scene;
mod sink;
pub mod step;
pub mod stl;
pub mod stl_read;
pub mod summary;
pub mod svg;
pub mod threemf;

#[cfg(test)]
mod io_tests;
#[cfg(test)]
mod tests;

pub use blueprint::{
    BLUEPRINT_HEIGHT, BLUEPRINT_WIDTH, BlueprintError, BlueprintOpts, BlueprintUnit, DEFAULT_CREASE_COS, blueprint,
};
pub use flecs::{FlecsError, FlecsOpts, flecs_prefab, flecs_prefab_planted};
pub use glb::{
    Encoding, Field, GlbError, GlbOpts, MaterialField, MeshSlot, NormalBits, glb, glb_planted, glb_textured,
    glb_textured_planted,
};
pub use glb_read::{GlbReadError, GlbReadOpts, LoadedGlb, LoadedImage, LoadedLod, LoadedMaterial, LoadedPart, read_glb};
pub use json::JsonFault;
pub use obj::{
    LoadedObj, ObjError, ObjOpts, ObjPart, ObjReadError, ObjReadOpts, ObjUnit, obj, obj_verified, read_obj,
    read_obj_welded,
};
pub use plant::{FlecsPlant, GlbPlant, PngPlant, StlPlant, SummaryPlant, SvgPlant};
pub use png::{DecodedPng, Image, PngError, PngKind, PngOpts, decode_png, png, png_planted};
pub use scene::{
    Anisotropy, Clearcoat, Collider, ImageData, ImageId, Joint, JointKind, Lod, MassFacts, Material, MaterialTextures,
    Matrix, NormalTexture, OcclusionTexture, Part, PbrTextures, Scene, Sheen, Socket, TextureImage, TexturePack,
    TextureRef, Transform, Transmission, Trs, Up,
};
pub use step::{
    DETERMINISTIC_TIMESTAMP, StepAxis, StepError, StepNamedShape, StepOpts, StepPrimitive, StepShape, StepUnit, step,
    step_mesh, step_primitive,
};
pub use stl::{FACET_BYTES, HEADER_BYTES, StlError, StlOpts, StlUnit, stl, stl_planted};
pub use stl_read::{
    LoadedStl, StlFormat, StlReadError, StlReadOpts, read_stl, read_stl_ascii, read_stl_binary, read_stl_welded,
};
pub use summary::{SummaryError, SummaryOpts, summary, summary_planted};
pub use svg::{DEFAULT_FILL, DEFAULT_STROKE, SectionGrid, SvgError, SvgOpts, svg, svg_planted};
pub use threemf::{
    ThreeMfCompression, ThreeMfError, ThreeMfOpts, ThreeMfPart, ThreeMfUnit, threemf, threemf_mesh,
};

/// The caps of every writer here (D165: a field each, the shipped values one constant).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Limits {
    /// The most parts a scene may have.
    pub most_parts: u32,
    /// The most bytes a `.glb` may be: at most `u32::MAX`, the format's own length field.
    pub most_glb_bytes: u32,
    /// The most pixels an image may have.
    pub most_pixels: u64,
    /// The most bytes a binary `.stl` may be.
    pub most_stl_bytes: u64,
    /// The most grid cells `(nx - 1) · (ny - 1)` an `.svg` section may contour.
    pub most_svg_cells: u64,
}

impl Limits {
    /// What blaze ships: a million parts, the format's own 4 GiB for `.glb` and `.stl`,
    /// 2^28 pixels (16,384 × 16,384) for PNG, and 2^24 cells (4,096 × 4,096) for SVG sections.
    pub const SHIPPED: Limits = Limits {
        most_parts: 1 << 20,
        most_glb_bytes: u32::MAX,
        most_pixels: 1 << 28,
        most_stl_bytes: 1 << 32,
        most_svg_cells: 1 << 24,
    };
}
