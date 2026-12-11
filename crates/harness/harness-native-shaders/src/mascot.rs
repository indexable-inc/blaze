//! Kip's Metal shaders in pure Rust, compiled natively by Blaze (`gpu::emit::emit_msl`).
//!
//! Kip, den's mascot (harness-native-kip): a voxel character drawn off screen into a picture of its
//! own device pixels (4x MSAA, with depth), then set into the frame as a premultiplied quad over a
//! soft contact shadow.
//!
//! Light is flat per face and worked in linear light: a key light, a fill from the sky above and
//! the ground below, a rim from behind, each corner's ambient occlusion from the mesher (Lysenko's
//! voxel AO, harness-native-kip's model.rs), and a faint line between cells that fades out once a
//! cell is only a few pixels across. Inks marked to glow (the antennae's tips) add their own light
//! while the character thinks. The picture is written as extended sRGB like every other pass.
use gpu::emit::{IrEntry, IrTy, ShaderModule};
use gpu::prelude::*;

pub const MAX_PARTS: i32 = 24;
pub const MAX_INKS: i32 = 16;

#[repr(C)]
#[derive(Copy, Clone, Debug, gpu::Pod, gpu::ShaderStruct)]
pub struct MascotFrame {
    /// Each part's transform from its cells to the picture's clip space (x, y, depth), three rows.
    pub parts: [Vec4; 72],
    /// Each part's transform of a normal into view space (the inverse transpose), three rows.
    pub normals: [Vec4; 72],
    /// Linear rgb; w how much it glows.
    pub inks: [Vec4; 16],
    /// xyz the direction toward the key light (view space), w unused.
    pub key: Vec4,
    /// Linear rgb times its strength.
    pub key_color: Vec4,
    /// The fill from above, linear rgb.
    pub sky: Vec4,
    /// The fill from below, linear rgb.
    pub ground: Vec4,
    /// The rim from behind, linear rgb times its strength; w how tight it is.
    pub rim: Vec4,
    /// xyz the direction toward the rim light (view space).
    pub rim_dir: Vec4,
    /// x ambient occlusion's strength, y the cell lines' strength, z unused, w glow (0 to 1).
    pub shade: Vec4,
}

#[repr(C)]
#[derive(Copy, Clone, Debug, Default, PartialEq, gpu::Pod, gpu::ShaderStruct)]
pub struct MascotVertex {
    /// The corner in its part's cells; w the part.
    pub pos: Vec4,
    /// Normal (0 +x, 1 -x, 2 +y, 3 -y, 4 +z, 5 -z), ink, occlusion (0 darkest to 3 open), corner.
    pub info: UVec4,
}

#[gpu::helper]
fn face_normal(idx: u32) -> Vec3 {
    if idx == 0u32 {
        return vec3(1.0, 0.0, 0.0);
    }
    if idx == 1u32 {
        return vec3(-1.0, 0.0, 0.0);
    }
    if idx == 2u32 {
        return vec3(0.0, 1.0, 0.0);
    }
    if idx == 3u32 {
        return vec3(0.0, -1.0, 0.0);
    }
    if idx == 4u32 {
        return vec3(0.0, 0.0, 1.0);
    }
    vec3(0.0, 0.0, -1.0)
}

#[gpu::helper]
fn face_uv(corner: u32) -> Vec2 {
    let x = if corner == 1u32 || corner == 2u32 { 1.0 } else { 0.0 };
    let y = if corner == 2u32 || corner == 3u32 { 1.0 } else { 0.0 };
    vec2(x, y)
}

#[gpu::helper]
pub fn m_srgb_to_linear(v: f32) -> f32 {
    let a = v.abs();
    let l = if a <= 0.04045 { a / 12.92 } else { pow((a + 0.055) / 1.055, 2.4) };
    return if v < 0.0 { -l } else { l };
}

#[gpu::helper]
pub fn m_linear_to_srgb(v: f32) -> f32 {
    let a = v.abs();
    let s = if a <= 0.0031308 { a * 12.92 } else { 1.055 * pow(a, 1.0 / 2.4) - 0.055 };
    return if v < 0.0 { -s } else { s };
}

#[derive(Copy, Clone, gpu::Varyings)]
pub struct MeshV {
    pub pos: Position,
    pub normal: Flat<Vec3>,
    pub color: Flat<Vec4>,
    pub ao: f32,
    pub uv: Vec2,
}

#[gpu::vertex(ir)]
pub fn mascot_vs(vid: VertexIndex, mf: &MascotFrame, verts: &[MascotVertex]) -> MeshV {
    let v = at(verts, vid.get());
    let p = (v.pos.w as i32).clamp(0i32, 23i32) as u32;
    let q = vec4(v.pos.x, v.pos.y, v.pos.z, 1.0);
    let base = p * 3u32;
    let c = vec3(
        dot(mf.parts[base as usize], q),
        dot(mf.parts[(base + 1u32) as usize], q),
        dot(mf.parts[(base + 2u32) as usize], q),
    );
    let n0 = face_normal(v.info.x.min(5u32));
    let n = vec3(
        dot(mf.normals[base as usize].xyz(), n0),
        dot(mf.normals[(base + 1u32) as usize].xyz(), n0),
        dot(mf.normals[(base + 2u32) as usize].xyz(), n0),
    );
    MeshV {
        pos: Position(vec4(c.x, c.y, c.z, 1.0)),
        normal: Flat(normalize(n)),
        color: Flat(mf.inks[v.info.y.min(15u32) as usize]),
        ao: to_f32(v.info.z) / 3.0,
        uv: face_uv(v.info.w & 3u32),
    }
}

#[gpu::fragment(ir)]
pub fn mascot_fs(v: MeshV, mf: &MascotFrame) -> Vec4 {
    let n = normalize(v.normal.0);
    let albedo = v.color.0.xyz();
    let ao = lerp(1.0 - mf.shade.x, 1.0, smoothstep(0.0, 1.0, v.ao));
    let fill = lerp(mf.ground.xyz(), mf.sky.xyz(), n.y * 0.5 + 0.5);
    let key = mf.key_color.xyz() * dot(n, mf.key.xyz()).max(0.0);
    let rim = mf.rim.xyz() * pow(dot(n, mf.rim_dir.xyz()).max(0.0), mf.rim.w.max(1.0));
    let mut lit = albedo * (fill * ao + key * lerp(1.0, ao, 0.5)) + rim * ao;
    lit += albedo * v.color.0.w * mf.shade.w * 1.4;

    // The line between cells: within a pixel of a cell's edge, gone once a cell is under about six pixels.
    let w = fwidth(v.uv).max(vec2(1e-4, 1e-4));
    let e = v.uv.min(vec2(1.0, 1.0) - v.uv) / w;
    let seam = 1.0 - saturate(e.x.min(e.y) - 0.25);
    let cell = 1.0 / w.x.max(w.y);
    lit *= 1.0 - mf.shade.y * seam * saturate((cell - 6.0) / 10.0);

    vec4(m_linear_to_srgb(lit.x), m_linear_to_srgb(lit.y), m_linear_to_srgb(lit.z), 1.0)
}

// The composite: the picture, or the shadow under it.

/// Shared frame uniform buffer (re-exported from `harness::Frame`).
pub use crate::harness::Frame;

#[repr(C)]
#[derive(Copy, Clone, gpu::Pod, gpu::ShaderStruct)]
pub struct MascotQuad {
    /// x, y, w, h (points, y down).
    pub rect: Vec4,
    /// x opacity, y what it is (0 the picture, 1 the shadow), z, w unused.
    pub shape: Vec4,
    /// The shadow's colour (extended sRGB) and alpha.
    pub color: Vec4,
}

#[derive(Copy, Clone, gpu::Varyings)]
pub struct QuadV {
    pub pos: Position,
    pub uv: Vec2,
}

#[gpu::vertex(ir)]
pub fn mascot_quad_vs(vid: VertexIndex, frame: &Frame, quad: &MascotQuad) -> QuadV {
    let c = crate::harness::corner_uv(vid.get());
    let pt = quad.rect.xy() + c * quad.rect.zw() - frame.place.xy();
    QuadV {
        pos: Position(vec4(pt.x / frame.view.x * 2.0 - 1.0, 1.0 - pt.y / frame.view.y * 2.0, 0.0, 1.0)),
        uv: c,
    }
}

/// Premultiplied: the picture as it is, the shadow a soft ellipse darkest under the feet.
#[gpu::fragment(ir)]
pub fn mascot_quad_fs(v: QuadV, quad: &MascotQuad, src: &Texture2d, smp: &Sampler) -> Vec4 {
    if quad.shape.y < 0.5 {
        return src.sample(smp, v.uv) * quad.shape.x;
    }
    let d = length(v.uv * 2.0 - vec2(1.0, 1.0));
    let a = (1.0 - smoothstep(0.2, 1.0, d)) * quad.color.w * quad.shape.x;
    vec4(quad.color.x * a, quad.color.y * a, quad.color.z * a, a)
}

/// Linked shader module for the mascot passes.
pub const MODULE: ShaderModule<'static> = ShaderModule {
    structs: &[MascotFrame::IR, MascotVertex::IR, Frame::IR, MascotQuad::IR],
    helpers: &[
        face_normal::IR,
        face_uv::IR,
        m_srgb_to_linear::IR,
        m_linear_to_srgb::IR,
        crate::harness::corner_uv::IR,
    ],
    entries: &[
        IrEntry {
            desc: &mascot_vs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Struct("MascotFrame"), IrTy::Struct("MascotVertex")],
            body: mascot_vs::IR_BODY,
        },
        IrEntry {
            desc: &mascot_fs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Struct("MascotFrame")],
            body: mascot_fs::IR_BODY,
        },
        IrEntry {
            desc: &mascot_quad_vs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Struct("Frame"), IrTy::Struct("MascotQuad")],
            body: mascot_quad_vs::IR_BODY,
        },
        IrEntry {
            desc: &mascot_quad_fs::ENTRY,
            param_types: &[IrTy::Void, IrTy::Struct("MascotQuad"), IrTy::Void, IrTy::Void],
            body: mascot_quad_fs::IR_BODY,
        },
    ],
};
