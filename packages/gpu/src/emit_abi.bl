//! Zero-allocation `#![no_std]` MSL 2.4 & WGSL code generator targeting the clean-slate
//! "No Graphics API" hardware ABI ([`crate::abi`]).
//!
//! Instead of emitting per-resource binding tables (`[[buffer(1)]]`, `[[buffer(2)]]`, ...) or
//! fixed-function vertex input assembly (`[[attribute(N)]]`), every kernel takes a single
//! `const device <RootStruct>* root [[buffer(0)]]` pointer (or `@group(0) @binding(0)` root
//! storage buffer in WGSL) carrying 64-bit GPU pointers and 32-bit bindless [`crate::abi::TexId`]
//! indices.

#![forbid(unsafe_code)]

use crate::abi::{PipelineKey, ThinRasterDesc};
use core::fmt::{self, Write};

/// Field type inside a single-root-pointer ABI struct.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum RootFieldTy {
    /// 32-bit IEEE-754 float (`float` / `f32`).
    F32,
    /// 32-bit unsigned integer (`uint` / `u32`).
    U32,
    /// 4-lane float vector (`float4` / `vec4<f32>`).
    Vec4,
    /// 64-bit read-only GPU device pointer to `f32` (`const device float*` / `vec2<u32>`).
    GpuPtrF32Const,
    /// 64-bit read-write GPU device pointer to `f32` (`device float*` / `vec2<u32>`).
    GpuPtrF32Mut,
    /// 64-bit read-only GPU device pointer to `u32` (`const device uint*` / `vec2<u32>`).
    GpuPtrU32Const,
    /// 32-bit bindless texture descriptor heap index (`uint` / `u32`).
    TexId,
}

impl RootFieldTy {
    #[inline]
    const fn tag(self) -> u8 {
        match self {
            Self::F32 => 1,
            Self::U32 => 2,
            Self::Vec4 => 3,
            Self::GpuPtrF32Const => 4,
            Self::GpuPtrF32Mut => 5,
            Self::GpuPtrU32Const => 6,
            Self::TexId => 7,
        }
    }

    /// Returns the native MSL 2.4 type spelling for this root field.
    #[inline]
    pub const fn msl_type(self) -> &'static str {
        match self {
            Self::F32 => "float",
            Self::U32 | Self::TexId => "uint",
            Self::Vec4 => "float4",
            Self::GpuPtrF32Const => "const device float*",
            Self::GpuPtrF32Mut => "device float*",
            Self::GpuPtrU32Const => "const device uint*",
        }
    }

    /// Returns the WGSL type spelling for this root field.
    #[inline]
    pub const fn wgsl_type(self) -> &'static str {
        match self {
            Self::F32 => "f32",
            Self::U32 | Self::TexId => "u32",
            Self::Vec4 => "vec4<f32>",
            Self::GpuPtrF32Const | Self::GpuPtrF32Mut | Self::GpuPtrU32Const => "vec2<u32>",
        }
    }

    #[inline]
    const fn msl_comment(self) -> Option<&'static str> {
        match self {
            Self::TexId => Some("TexId"),
            Self::F32 | Self::U32 | Self::Vec4 | Self::GpuPtrF32Const
            | Self::GpuPtrF32Mut | Self::GpuPtrU32Const => None,
        }
    }

    #[inline]
    const fn wgsl_comment(self) -> Option<&'static str> {
        match self {
            Self::GpuPtrF32Const => Some("GpuAddr (const f32*)"),
            Self::GpuPtrF32Mut => Some("GpuAddr (mut f32*)"),
            Self::GpuPtrU32Const => Some("GpuAddr (const u32*)"),
            Self::TexId => Some("TexId"),
            Self::F32 | Self::U32 | Self::Vec4 => None,
        }
    }
}

/// Named field inside a single-root-pointer ABI struct.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct RootField {
    pub name: &'static str,
    pub ty: RootFieldTy,
}

/// Unified kernel stage kind under the clean-slate single-root-pointer ABI.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum UnifiedKernelKind {
    /// General compute kernel with explicit workgroup dimensions `[x, y, z]`.
    Compute { workgroup: [u32; 3] },
    /// Programmable vertex fetch reading directly from `root-><vertex_ptr_field>[vid]`.
    ProgrammableVertex { vertex_ptr_field: &'static str },
    /// Bindless fragment shader indexing `tex_heap[root-><tex_base_field> + offset]` with an
    /// inline `constexpr sampler`.
    BindlessFragment { tex_base_field: &'static str },
}

/// Complete description of a unified-ABI GPU kernel for MSL 2.4 and WGSL emission.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct UnifiedKernelDesc<'a> {
    pub name: &'static str,
    pub kind: UnifiedKernelKind,
    pub root_struct_name: &'static str,
    pub root_fields: &'a [RootField],
    pub raster: Option<ThinRasterDesc>,
    pub body: &'a str,
}

const FNV_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

#[inline]
const fn fnv_byte(hash: u64, byte: u8) -> u64 {
    (hash ^ u64::from_le_bytes([byte, 0, 0, 0, 0, 0, 0, 0])).wrapping_mul(FNV_PRIME)
}

#[inline]
const fn fnv_bytes(mut hash: u64, mut bytes: &[u8]) -> u64 {
    while let Some((byte, rest)) = bytes.split_first() {
        hash = fnv_byte(hash, *byte);
        bytes = rest;
    }
    hash
}

#[inline]
const fn fnv_u32(hash: u64, value: u32) -> u64 {
    fnv_bytes(hash, &value.to_le_bytes())
}

#[inline]
const fn fnv_u64(hash: u64, value: u64) -> u64 {
    fnv_bytes(hash, &value.to_le_bytes())
}

#[inline]
const fn fnv_str(hash: u64, s: &str) -> u64 {
    fnv_bytes(fnv_u64(hash, crate::u64_from_usize(s.len())), s.as_bytes())
}

impl<'a> UnifiedKernelDesc<'a> {
    fn validate_root(&self) -> fmt::Result {
        // WGSL needs a first member to carry the root's 16-byte alignment.
        if self.root_fields.is_empty() {
            return Err(fmt::Error);
        }
        for (index, field) in self.root_fields.iter().enumerate() {
            if field.name.is_empty() || self.root_fields.iter().take(index).any(|f| f.name == field.name) {
                return Err(fmt::Error);
            }
        }
        // These accesses are generated by the entry wrapper, independent of the supplied body.
        let valid = match self.kind {
            UnifiedKernelKind::Compute { workgroup } => crate::entry::check_workgroup(workgroup).is_ok(),
            UnifiedKernelKind::ProgrammableVertex { vertex_ptr_field } => self.root_fields.iter().any(|f| {
                f.name == vertex_ptr_field && matches!(
                    f.ty,
                    RootFieldTy::GpuPtrF32Const | RootFieldTy::GpuPtrF32Mut | RootFieldTy::GpuPtrU32Const
                )
            }),
            UnifiedKernelKind::BindlessFragment { tex_base_field } => self.root_fields.iter().any(|f| {
                f.name == tex_base_field && matches!(f.ty, RootFieldTy::TexId | RootFieldTy::U32)
            }),
        };
        if valid { Ok(()) } else { Err(fmt::Error) }
    }

    /// Computes a deterministic 64-bit content hash over all shader-side inputs
    /// (name, kind, root struct name, root fields, and body).
    pub const fn shader_hash(&self) -> u64 {
        let mut h = FNV_OFFSET_BASIS;
        h = fnv_str(h, self.name);
        match self.kind {
            UnifiedKernelKind::Compute { workgroup: [x, y, z] } => {
                h = fnv_byte(h, 1);
                h = fnv_u32(h, x);
                h = fnv_u32(h, y);
                h = fnv_u32(h, z);
            }
            UnifiedKernelKind::ProgrammableVertex { vertex_ptr_field } => {
                h = fnv_byte(h, 2);
                h = fnv_str(h, vertex_ptr_field);
            }
            UnifiedKernelKind::BindlessFragment { tex_base_field } => {
                h = fnv_byte(h, 3);
                h = fnv_str(h, tex_base_field);
            }
        }
        h = fnv_str(h, self.root_struct_name);
        h = fnv_u64(h, crate::u64_from_usize(self.root_fields.len()));
        let mut fields = self.root_fields;
        while let Some((field, rest)) = fields.split_first() {
            h = fnv_str(h, field.name);
            h = fnv_byte(h, field.ty.tag());
            fields = rest;
        }
        h = fnv_str(h, self.body);
        h
    }

    /// Derives the content-addressed [`PipelineKey`] using [`PipelineKey::for_compute`] for
    /// compute kernels and [`PipelineKey::for_raster`] for vertex/fragment kernels.
    pub const fn pipeline_key(&self) -> PipelineKey {
        let hash = self.shader_hash();
        match self.kind {
            UnifiedKernelKind::Compute { .. } => PipelineKey::for_compute(hash),
            UnifiedKernelKind::ProgrammableVertex { .. }
            | UnifiedKernelKind::BindlessFragment { .. } => match self.raster {
                Some(raster) => PipelineKey::for_raster(hash, &raster),
                None => PipelineKey::for_raster(hash, &ThinRasterDesc::EMPTY),
            },
        }
    }
}

fn write_indented_body<W: Write>(body: &str, out: &mut W) -> fmt::Result {
    for line in body.lines() {
        if line.is_empty() {
            writeln!(out)?;
        } else {
            writeln!(out, "    {line}")?;
        }
    }
    Ok(())
}

fn stage_label(kind: UnifiedKernelKind) -> &'static str {
    match kind {
        UnifiedKernelKind::Compute { .. } => "compute",
        UnifiedKernelKind::ProgrammableVertex { .. } => "raster:vertex",
        UnifiedKernelKind::BindlessFragment { .. } => "raster:fragment",
    }
}

/// Emits a zero-binding-table Metal Shading Language (MSL 2.4) shader targeting [`crate::abi`].
///
/// Every emitted entry point accepts a single `const device <RootStruct>* root [[buffer(0)]]`
/// parameter with native 64-bit device pointers and 32-bit `TexId` indices, avoiding descriptor
/// table boilerplate and fixed-function vertex input assembly.
pub fn emit_unified_msl<W: Write>(desc: &UnifiedKernelDesc<'_>, out: &mut W) -> fmt::Result {
    desc.validate_root()?;
    let key = desc.pipeline_key();
    writeln!(out, "// PipelineKey: 0x{:016x} ({})", key.raw(), stage_label(desc.kind))?;
    match desc.kind {
        UnifiedKernelKind::Compute { workgroup: [x, y, z] } => {
            writeln!(out, "// ABI: single root pointer at [[buffer(0)]] (zero descriptor tables)")?;
            writeln!(out, "// Workgroup: ({x}, {y}, {z})")?;
        }
        UnifiedKernelKind::ProgrammableVertex { .. } => {
            writeln!(
                out,
                "// ABI: single root pointer at [[buffer(0)]] (programmable vertex fetch, zero input assembly)"
            )?;
        }
        UnifiedKernelKind::BindlessFragment { .. } => {
            writeln!(
                out,
                "// ABI: single root pointer at [[buffer(0)]] + 32-bit TexId bindless heap"
            )?;
        }
    }

    writeln!(out, "#include <metal_stdlib>")?;
    writeln!(out, "using namespace metal;")?;
    writeln!(out)?;

    writeln!(out, "struct alignas(16) {} {{", desc.root_struct_name)?;
    for field in desc.root_fields {
        match field.ty.msl_comment() {
            Some(comment) => writeln!(out, "    {} {}; // {comment}", field.ty.msl_type(), field.name)?,
            None => writeln!(out, "    {} {};", field.ty.msl_type(), field.name)?,
        }
    }
    writeln!(out, "}};")?;
    writeln!(out)?;

    match desc.kind {
        UnifiedKernelKind::Compute { .. } => {
            writeln!(out, "kernel void {}(", desc.name)?;
            writeln!(out, "    const device {}* root [[buffer(0)]],", desc.root_struct_name)?;
            writeln!(out, "    uint3 tid [[thread_position_in_grid]],")?;
            writeln!(out, "    uint3 lid [[thread_position_in_threadgroup]],")?;
            writeln!(out, "    uint3 gid [[threadgroup_position_in_grid]]")?;
            writeln!(out, ") {{")?;
            write_indented_body(desc.body, out)?;
            writeln!(out, "}}")?;
        }
        UnifiedKernelKind::ProgrammableVertex { vertex_ptr_field } => {
            writeln!(out, "struct {}_out {{", desc.name)?;
            writeln!(out, "    float4 position [[position]];")?;
            writeln!(out, "    float2 uv;")?;
            writeln!(out, "}};")?;
            writeln!(out)?;
            writeln!(out, "vertex {0}_out {0}(", desc.name)?;
            writeln!(out, "    const device {}* root [[buffer(0)]],", desc.root_struct_name)?;
            writeln!(out, "    uint vid [[vertex_id]],")?;
            writeln!(out, "    uint iid [[instance_id]]")?;
            writeln!(out, ") {{")?;
            writeln!(out, "    const auto fetched = root->{vertex_ptr_field}[vid];")?;
            writeln!(out, "    (void)fetched;")?;
            write_indented_body(desc.body, out)?;
            writeln!(out, "}}")?;
        }
        UnifiedKernelKind::BindlessFragment { tex_base_field } => {
            writeln!(out, "struct {}_in {{", desc.name)?;
            writeln!(out, "    float4 position [[position]];")?;
            writeln!(out, "    float2 uv;")?;
            writeln!(out, "}};")?;
            writeln!(out)?;
            writeln!(out, "fragment float4 {}(", desc.name)?;
            writeln!(out, "    {}_in in [[stage_in]],", desc.name)?;
            writeln!(out, "    const device {}* root [[buffer(0)]],", desc.root_struct_name)?;
            writeln!(out, "    array<texture2d<float>, 1024> tex_heap [[texture(0)]]")?;
            writeln!(out, ") {{")?;
            writeln!(out, "    constexpr sampler linear_sampler(")?;
            writeln!(out, "        coord::normalized,")?;
            writeln!(out, "        address::clamp_to_edge,")?;
            writeln!(out, "        filter::linear,")?;
            writeln!(out, "        mip_filter::linear")?;
            writeln!(out, "    );")?;
            writeln!(out, "    const uint offset = 0u;")?;
            writeln!(
                out,
                "    const float4 texel = tex_heap[root->{tex_base_field} + offset].sample(linear_sampler, in.uv);"
            )?;
            writeln!(out, "    (void)texel;")?;
            write_indented_body(desc.body, out)?;
            writeln!(out, "}}")?;
        }
    }

    Ok(())
}

/// Emits a clean WGSL shader equivalent targeting [`crate::abi`].
///
/// Binds a single `@group(0) @binding(0) var<storage, read> root: <RootStruct>;` buffer
/// replacing per-resource descriptor tables, and emits matching `PipelineKey` metadata.
pub fn emit_unified_wgsl<W: Write>(desc: &UnifiedKernelDesc<'_>, out: &mut W) -> fmt::Result {
    desc.validate_root()?;
    let key = desc.pipeline_key();
    writeln!(out, "// PipelineKey: 0x{:016x} ({})", key.raw(), stage_label(desc.kind))?;
    writeln!(
        out,
        "// ABI: single root-data storage binding at @group(0) @binding(0) (zero binding-table bloat)"
    )?;

    writeln!(out, "struct {} {{", desc.root_struct_name)?;
    for (index, field) in desc.root_fields.iter().enumerate() {
        // Match Metal's alignas(16), including tail padding for scalar/pointer-only roots.
        let align = if index == 0 { "@align(16) " } else { "" };
        write!(out, "    {align}{}: {},", field.name, field.ty.wgsl_type())?;
        if let Some(comment) = field.ty.wgsl_comment() {
            write!(out, " // {comment}")?;
        }
        writeln!(out)?;
    }
    writeln!(out, "}}")?;
    writeln!(out)?;

    writeln!(out, "// Root data buffer replacing per-resource descriptor tables.")?;
    writeln!(out, "@group(0) @binding(0) var<storage, read> root: {};", desc.root_struct_name)?;
    if matches!(desc.kind, UnifiedKernelKind::BindlessFragment { .. }) {
        writeln!(out, "// Bindless 32-bit TexId descriptor heap + sampler.")?;
        writeln!(out, "@group(0) @binding(1) var tex_heap: binding_array<texture_2d<f32>, 1024>;")?;
        writeln!(out, "@group(0) @binding(2) var linear_sampler: sampler;")?;
    }
    writeln!(out)?;

    match desc.kind {
        UnifiedKernelKind::Compute { workgroup: [x, y, z] } => {
            writeln!(out, "@compute @workgroup_size({x}, {y}, {z})")?;
            writeln!(out, "fn {}(", desc.name)?;
            writeln!(out, "    @builtin(global_invocation_id) tid: vec3<u32>,")?;
            writeln!(out, "    @builtin(local_invocation_id) lid: vec3<u32>,")?;
            writeln!(out, "    @builtin(workgroup_id) gid: vec3<u32>,")?;
            writeln!(out, ") {{")?;
            write_indented_body(desc.body, out)?;
            writeln!(out, "}}")?;
        }
        UnifiedKernelKind::ProgrammableVertex { vertex_ptr_field } => {
            writeln!(out, "struct {}_out {{", desc.name)?;
            writeln!(out, "    @builtin(position) position: vec4<f32>,")?;
            writeln!(out, "    @location(0) uv: vec2<f32>,")?;
            writeln!(out, "}}")?;
            writeln!(out)?;
            writeln!(
                out,
                "// Programmable vertex fetch via root.{vertex_ptr_field} (zero vertex-buffer input assembly)."
            )?;
            writeln!(out, "@vertex")?;
            writeln!(out, "fn {}(", desc.name)?;
            writeln!(out, "    @builtin(vertex_index) vid: u32,")?;
            writeln!(out, "    @builtin(instance_index) iid: u32,")?;
            writeln!(out, ") -> {}_out {{", desc.name)?;
            writeln!(out, "    let vertex_ptr: vec2<u32> = root.{vertex_ptr_field};")?;
            writeln!(out, "    _ = vertex_ptr;")?;
            write_indented_body(desc.body, out)?;
            writeln!(out, "}}")?;
        }
        UnifiedKernelKind::BindlessFragment { tex_base_field } => {
            writeln!(out, "struct {}_in {{", desc.name)?;
            writeln!(out, "    @builtin(position) position: vec4<f32>,")?;
            writeln!(out, "    @location(0) uv: vec2<f32>,")?;
            writeln!(out, "}}")?;
            writeln!(out)?;
            writeln!(
                out,
                "// Bindless fragment sampling indexed by 32-bit TexId root.{tex_base_field}."
            )?;
            writeln!(out, "@fragment")?;
            writeln!(out, "fn {}(in: {}_in) -> @location(0) vec4<f32> {{", desc.name, desc.name)?;
            writeln!(out, "    let offset: u32 = 0u;")?;
            writeln!(
                out,
                "    let texel: vec4<f32> = textureSample(tex_heap[root.{tex_base_field} + offset], linear_sampler, in.uv);"
            )?;
            write_indented_body(desc.body, out)?;
            writeln!(out, "}}")?;
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{
        RootField, RootFieldTy, UnifiedKernelDesc, UnifiedKernelKind, emit_unified_msl,
        emit_unified_wgsl,
    };
    use crate::abi::{DepthFormat, PipelineKey, PixelFormat, ThinRasterDesc};
    use crate::emit::StackWriter;
    use core::fmt::{self, Write};

    #[test]
    fn emit_unified_compute_msl_and_wgsl_single_root_pointer() -> fmt::Result {
        const FIELDS: [RootField; 4] = [
            RootField { name: "src", ty: RootFieldTy::GpuPtrF32Const },
            RootField { name: "dst", ty: RootFieldTy::GpuPtrF32Mut },
            RootField { name: "scale", ty: RootFieldTy::F32 },
            RootField { name: "count", ty: RootFieldTy::U32 },
        ];
        let desc = UnifiedKernelDesc {
            name: "saxpy",
            kind: UnifiedKernelKind::Compute { workgroup: [64, 1, 1] },
            root_struct_name: "SaxpyRoot",
            root_fields: &FIELDS,
            raster: None,
            body: "if (tid.x < root->count) { root->dst[tid.x] = root->src[tid.x] * root->scale; }",
        };

        for workgroup in [[0, 1, 1], [32, 32, 2], [1 << 31, 1 << 31, 4]] {
            let invalid = UnifiedKernelDesc { kind: UnifiedKernelKind::Compute { workgroup }, ..desc };
            let mut out = StackWriter::<4096>::new();
            assert!(emit_unified_msl(&invalid, &mut out).is_err());
            assert!(emit_unified_wgsl(&invalid, &mut out).is_err());
            assert!(out.as_str().is_empty());
        }
        let mut msl = StackWriter::<4096>::new();
        emit_unified_msl(&desc, &mut msl)?;
        let msl_src = msl.as_str();

        assert!(msl_src.contains("#include <metal_stdlib>"));
        assert!(msl_src.contains("using namespace metal;"));
        assert!(msl_src.contains("struct alignas(16) SaxpyRoot"));
        assert!(msl_src.contains("const device float* src;"));
        assert!(msl_src.contains("device float* dst;"));
        assert!(msl_src.contains("const device SaxpyRoot* root [[buffer(0)]]"));
        assert!(!msl_src.contains("[[buffer(1)]]"));

        let expected_key = PipelineKey::for_compute(desc.shader_hash());
        assert_eq!(desc.pipeline_key(), expected_key);
        let mut key_hdr = StackWriter::<64>::new();
        write!(&mut key_hdr, "// PipelineKey: 0x{:016x} (compute)", expected_key.raw())?;
        assert!(msl_src.contains(key_hdr.as_str()));

        let mut wgsl = StackWriter::<4096>::new();
        emit_unified_wgsl(&desc, &mut wgsl)?;
        let wgsl_src = wgsl.as_str();

        assert!(wgsl_src.contains("struct SaxpyRoot"));
        assert!(wgsl_src.contains("@align(16) src: vec2<u32>,"));
        assert_eq!(wgsl_src.matches("@align(16)").count(), 1);
        assert!(wgsl_src.contains("@group(0) @binding(0) var<storage, read> root: SaxpyRoot;"));
        assert!(!wgsl_src.contains("@binding(1)"));
        assert!(wgsl_src.contains("@compute @workgroup_size(64, 1, 1)"));
        assert!(wgsl_src.contains("fn saxpy("));
        assert!(wgsl_src.contains(key_hdr.as_str()));
        Ok(())
    }

    #[test]
    fn emit_programmable_vertex_fetch_has_no_input_assembly() -> fmt::Result {
        const FIELDS: [RootField; 3] = [
            RootField { name: "vertices", ty: RootFieldTy::GpuPtrF32Const },
            RootField { name: "indices", ty: RootFieldTy::GpuPtrU32Const },
            RootField { name: "tint", ty: RootFieldTy::Vec4 },
        ];
        let raster = ThinRasterDesc::single_color(PixelFormat::Bgra8Unorm, Some(DepthFormat::Depth32Float));
        let desc = UnifiedKernelDesc {
            name: "mesh_vs",
            kind: UnifiedKernelKind::ProgrammableVertex { vertex_ptr_field: "vertices" },
            root_struct_name: "MeshRoot",
            root_fields: &FIELDS,
            raster: Some(raster),
            body: "mesh_vs_out out;\nout.position = float4(fetched, 0.0, 0.0, 1.0);\nout.uv = float2(0.0, 0.0);\nreturn out;",
        };

        let mut msl = StackWriter::<4096>::new();
        emit_unified_msl(&desc, &mut msl)?;
        let msl_src = msl.as_str();

        assert!(msl_src.contains("struct alignas(16) MeshRoot"));
        assert!(msl_src.contains("const device float* vertices;"));
        assert!(msl_src.contains("const device uint* indices;"));
        assert!(msl_src.contains("const device MeshRoot* root [[buffer(0)]]"));
        assert!(msl_src.contains("uint vid [[vertex_id]]"));
        assert!(msl_src.contains("root->vertices[vid]"));
        assert!(!msl_src.contains("[[stage_in]]"));
        assert!(!msl_src.contains("[[attribute("));
        assert!(!msl_src.contains("[[buffer(1)]]"));

        let expected_key = PipelineKey::for_raster(desc.shader_hash(), &raster);
        assert_eq!(desc.pipeline_key(), expected_key);
        let mut key_hdr = StackWriter::<64>::new();
        write!(&mut key_hdr, "// PipelineKey: 0x{:016x} (raster:vertex)", expected_key.raw())?;
        assert!(msl_src.contains(key_hdr.as_str()));

        let mut wgsl = StackWriter::<4096>::new();
        emit_unified_wgsl(&desc, &mut wgsl)?;
        let wgsl_src = wgsl.as_str();

        assert!(wgsl_src.contains("@group(0) @binding(0) var<storage, read> root: MeshRoot;"));
        assert!(wgsl_src.contains("@vertex"));
        assert!(wgsl_src.contains("@builtin(vertex_index) vid: u32"));
        assert!(wgsl_src.contains("root.vertices"));
        assert!(wgsl_src.contains(key_hdr.as_str()));
        Ok(())
    }

    #[test]
    fn emit_bindless_fragment_uses_32bit_tex_id_and_inline_sampler() -> fmt::Result {
        const FIELDS: [RootField; 2] = [
            RootField { name: "tex_base", ty: RootFieldTy::TexId },
            RootField { name: "tint", ty: RootFieldTy::Vec4 },
        ];
        let raster = ThinRasterDesc::single_color(PixelFormat::Rgba16Float, Some(DepthFormat::Depth32Float));
        let desc = UnifiedKernelDesc {
            name: "pbr_fs",
            kind: UnifiedKernelKind::BindlessFragment { tex_base_field: "tex_base" },
            root_struct_name: "MaterialRoot",
            root_fields: &FIELDS,
            raster: Some(raster),
            body: "return texel * root->tint;",
        };

        let mut msl_a = StackWriter::<4096>::new();
        let mut msl_b = StackWriter::<4096>::new();
        emit_unified_msl(&desc, &mut msl_a)?;
        emit_unified_msl(&desc, &mut msl_b)?;
        assert_eq!(msl_a.as_str(), msl_b.as_str());

        let msl_src = msl_a.as_str();
        assert!(msl_src.contains("uint tex_base;"));
        assert!(msl_src.contains("const device MaterialRoot* root [[buffer(0)]]"));
        assert!(!msl_src.contains("[[buffer(1)]]"));
        assert!(!msl_src.contains("[[sampler(0)]]"));
        assert!(msl_src.contains("constexpr sampler"));
        assert!(msl_src.contains("array<texture2d<float>, 1024> tex_heap [[texture(0)]]"));
        assert!(msl_src.contains("tex_heap[root->tex_base + offset]"));

        let expected_key = PipelineKey::for_raster(desc.shader_hash(), &raster);
        assert_eq!(desc.pipeline_key(), expected_key);
        let mut key_hdr = StackWriter::<64>::new();
        write!(&mut key_hdr, "// PipelineKey: 0x{:016x} (raster:fragment)", expected_key.raw())?;
        assert!(msl_src.contains(key_hdr.as_str()));

        // Changing ThinRasterDesc (e.g. MSAA sample count) updates the PipelineKey deterministically.
        let msaa_desc = UnifiedKernelDesc { raster: Some(raster.with_msaa(4)), ..desc };
        assert_ne!(msaa_desc.pipeline_key(), expected_key);

        let mut wgsl = StackWriter::<4096>::new();
        emit_unified_wgsl(&desc, &mut wgsl)?;
        let wgsl_src = wgsl.as_str();
        assert!(wgsl_src.contains("@group(0) @binding(0) var<storage, read> root: MaterialRoot;"));
        assert!(wgsl_src.contains("@fragment"));
        assert!(wgsl_src.contains("tex_heap[root.tex_base + offset]"));
        assert!(wgsl_src.contains(key_hdr.as_str()));
        Ok(())
    }
}
