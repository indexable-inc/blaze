//! Direct **Metal 4 / Metal Shading Language (MSL) 4.1** emitter from structured
//! [`blaze_lir::Verified`] LIR.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators:
//! writes directly into a branded [`UnmanagedString<'id>`] owned by the caller.

use core::alloc::Allocator;

use blaze_lir::{
    AddrSpace, Block, FloatCond, GpuBuiltinKind, GpuDerivKind, IntCond, Op, RayQueryKind, Scalar,
    SubgroupKind, TexSampleKind, Ty, Verified, View,
    func::{Conv, SigId, SlotKind},
    gpu_barrier,
    ty::Form,
};
use blaze_own::{BrandedAlloc, LinearGuard, UnmanagedString, UnmanagedVec};

use crate::{
    bounds::{BoundsAction, BoundsPlan, MemAccessPlan, PtrRoot},
    error::{EmitError, push_hex_u32, push_i64, push_indent, push_u32, push_u64},
    gpu_fuel::LoopFuelPlan,
    safe_kernel::{
        SharedBufferSpec, UnsafeUncheckedGpuOptOut, VerifiedSafeGpuKernel,
        resolve_safe_shared_buffers,
    },
    structurize::{JumpKind, Stmt, StmtId, StructuredCfg, structurize},
};

const TARGET: &str = "MSL 4.1";

/// Compiler language-standard flag for Apple's Metal 4.1 compiler (`xcrun -sdk macosx metal`).
pub const MSL_STD_FLAG: &str = "-std=metal4.1";

const MSL_RAYTRACING_HELPERS: &str = "\
struct RtHit {\n\
  uint hit;\n\
  float t;\n\
  uint instance_id;\n\
  uint primitive_id;\n\
  float2 bary;\n\
};\n\n\
static inline RtHit _gpu_trace_closest(\n\
  metal::raytracing::instance_acceleration_structure tlas,\n\
  float3 origin, float3 dir, float t_min, float t_max, uint mask) {\n\
  metal::raytracing::ray r(origin, dir, t_min, t_max);\n\
  metal::raytracing::intersector<metal::raytracing::triangle_data, metal::raytracing::instancing> isect;\n\
  isect.assume_geometry_type(metal::raytracing::geometry_type::triangle);\n\
  isect.force_opacity(metal::raytracing::forced_opacity::opaque);\n\
  auto res = isect.intersect(r, tlas, mask);\n\
  if (res.type == metal::raytracing::intersection_type::triangle) {\n\
    return RtHit{ 1u, res.distance, res.instance_id, res.primitive_id, res.triangle_barycentric_coord };\n\
  }\n\
  return RtHit{ 0u, t_max, 0u, 0u, float2(0.0f) };\n\
}\n\n\
static inline bool _gpu_trace_occluded(\n\
  metal::raytracing::instance_acceleration_structure tlas,\n\
  float3 origin, float3 dir, float t_min, float t_max, uint mask) {\n\
  metal::raytracing::ray r(origin, dir, t_min, t_max);\n\
  metal::raytracing::intersector<metal::raytracing::triangle_data, metal::raytracing::instancing> isect;\n\
  isect.assume_geometry_type(metal::raytracing::geometry_type::triangle);\n\
  isect.force_opacity(metal::raytracing::forced_opacity::opaque);\n\
  isect.accept_any_intersection(true);\n\
  auto res = isect.intersect(r, tlas, mask);\n\
  return res.type != metal::raytracing::intersection_type::none;\n\
}\n\n";

/// Options controlling Metal 4 / MSL 4.1 emission.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MslOpts<'a> {
    /// Entry function name emitted in MSL source (e.g. `"main0"`).
    pub entry_name: &'a str,
    /// Emit `#include <metal_raytracing>` along with `struct RtHit`, `_gpu_trace_closest`, and
    /// `_gpu_trace_occluded` even when LIR does not contain `Op::RayQuery` / `Ty::TLAS`
    /// (defaults to `false`).
    pub has_raytracing: bool,
    /// Bitmask of entry parameter indices whose `Ty::TEX2D` handles emit as writable storage
    /// textures (`texture2d<float, access::write>`) rather than sampled `texture2d<float>`.
    pub writable_texture_mask: u64,
    /// Optional workgroup-shared memory buffers emitted as `threadgroup <T> <name>[<len>];` at
    /// kernel body entry (defaults to `&[]`; when empty on [`emit_msl`], inherits any buffers
    /// verified on [`VerifiedSafeGpuKernel`]).
    pub shared_buffers: &'a [SharedBufferSpec],
}

impl<'a> MslOpts<'a> {
    pub const fn new(entry_name: &'a str) -> Self {
        Self {
            entry_name,
            has_raytracing: false,
            writable_texture_mask: 0,
            shared_buffers: &[],
        }
    }

    /// Declares workgroup-shared memory buffers emitted as `threadgroup <T> <name>[<len>];`.
    pub const fn with_shared_buffers(mut self, shared_buffers: &'a [SharedBufferSpec]) -> Self {
        self.shared_buffers = shared_buffers;
        self
    }

    /// Enables Metal hardware ray-tracing headers (`#include <metal_raytracing>`) and emits
    /// `struct RtHit`, `_gpu_trace_closest`, and `_gpu_trace_occluded`.
    pub const fn with_raytracing(mut self, has_raytracing: bool) -> Self {
        self.has_raytracing = has_raytracing;
        self
    }

    /// Marks entry parameter index `param_index` (`Ty::TEX2D`) as a writable storage texture
    /// (`texture2d<float, access::write>`).
    pub const fn with_writable_texture(mut self, param_index: u32) -> Self {
        if param_index < 64 {
            self.writable_texture_mask |= 1u64 << param_index;
        }
        self
    }

    /// Returns whether entry parameter index `param_index` is configured as a writable texture.
    #[inline]
    pub const fn is_writable_texture(self, param_index: u32) -> bool {
        param_index < 64 && ((self.writable_texture_mask >> param_index) & 1) != 0
    }
}

/// Appends a Metal 4 / MSL 4.1 writable 2D storage texture parameter declaration
/// (`texture2d<float, access::write> <name> [[texture(<texture_slot>)]]`) into `out`.
pub fn emit_msl_texture2d_write_binding<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    name: &str,
    texture_slot: u32,
    alloc: &BrandedAlloc<'id, A>,
) {
    out.push_str(alloc, "texture2d<float, access::write> ");
    out.push_str(alloc, name);
    out.push_str(alloc, " [[texture(");
    push_u32(out, alloc, texture_slot);
    out.push_str(alloc, ")]]");
}

/// Emits a **verified safe** Metal 4 / MSL 4.1 shader translation unit from a Rule-74
/// [`VerifiedSafeGpuKernel`] proof token (bounds clamping + loop fuel + uniformity verified once).
pub fn emit_msl<'id, A: Allocator>(
    kernel: &VerifiedSafeGpuKernel<'_, '_>,
    opts: MslOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, EmitError> {
    let shared_buffers = resolve_safe_shared_buffers(kernel, opts.shared_buffers)?;
    emit_msl_inner(
        kernel.view(),
        kernel.conv(),
        kernel.structured(),
        Some(kernel.bounds()),
        Some(kernel.fuel()),
        shared_buffers,
        opts,
        alloc,
    )
}

/// Explicit alias for [`emit_msl`] emphasizing safe verified emission.
#[inline]
pub fn emit_msl_safe<'id, A: Allocator>(
    kernel: &VerifiedSafeGpuKernel<'_, '_>,
    opts: MslOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, EmitError> {
    emit_msl(kernel, opts, alloc)
}

/// Emits an **unhardened** Metal 4 / MSL 4.1 shader without [`VerifiedSafeGpuKernel`] safety
/// verification. Requires an explicit [`UnsafeUncheckedGpuOptOut`] audit marker (Rule 73).
pub fn emit_msl_unchecked_opt_out<'id, A: Allocator>(
    func: Verified<'_>,
    opts: MslOpts<'_>,
    _opt_out: UnsafeUncheckedGpuOptOut,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, EmitError> {
    let view = func.view();
    let sig = view.sig(SigId(view.head.sig));
    let conv = Conv::from_byte(sig.conv).ok_or(EmitError::UnsupportedConv(Conv::C))?;
    if !matches!(conv, Conv::GpuVertex | Conv::GpuFragment | Conv::GpuKernel | Conv::GpuDevice) {
        return Err(EmitError::UnsupportedConv(conv));
    }
    let structured = LinearGuard::new(structurize(func, alloc)?, |s: StructuredCfg<'id>| s.free(alloc));
    emit_msl_inner(view, conv, &structured, None, None, opts.shared_buffers, opts, alloc)
}

fn emit_msl_inner<'id, 'c, A: Allocator>(
    view: View<'_>,
    conv: Conv,
    structured: &StructuredCfg<'c>,
    bounds: Option<&BoundsPlan<'c>>,
    fuel: Option<&LoopFuelPlan<'c>>,
    shared_buffers: &[SharedBufferSpec],
    opts: MslOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, EmitError> {
    let sig = view.sig(SigId(view.head.sig));

    let mut used_builtins = [false; 9];
    let mut uses_raytracing = opts.has_raytracing;
    for i in 0..view.len() {
        let ty = Ty(view.tys[i]);
        if ty == Ty::TLAS {
            uses_raytracing = true;
        }
        match view.op(i) {
            Op::GpuBuiltin => {
                let mut o = view.operands(i);
                let imm = o.imm() as usize;
                if imm < used_builtins.len() {
                    used_builtins[imm] = true;
                }
            }
            Op::RayQuery => {
                uses_raytracing = true;
            }
            _ => {}
        }
    }

    let ret_ty = match sig.rets.len() {
        0 => Ty::NONE,
        1 => Ty(sig.rets[0].ty),
        _ => return Err(EmitError::InvalidOperand { inst: 0, what: "multi-return GPU entry" }),
    };
    let vertex_pos_struct = conv == Conv::GpuVertex && ret_ty == Ty::vector(Scalar::F32, 4).unwrap();

    let mut out = LinearGuard::new(UnmanagedString::new(), |s: UnmanagedString<'id>| s.free(alloc));
    let mut scopes = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, MslScope>| v.free(alloc));

    {
        let mut ctx = MslCtx {
            view,
            cfg: structured,
            bounds,
            fuel,
            conv,
            ret_ty,
            vertex_pos_struct,
            out: &mut out,
            scopes: &mut scopes,
            next_scope_id: 1,
        };

        // 1. Headers.
        ctx.out.push_str(alloc, "// Generated by blaze-gpu-emit (MSL 4.1)\n#include <metal_stdlib>\nusing namespace metal;\n");
        if uses_raytracing {
            ctx.out.push_str(alloc, "#include <metal_raytracing>\nusing namespace metal::raytracing;\n");
        }
        ctx.out.push(alloc, '\n');
        if uses_raytracing {
            ctx.out.push_str(alloc, MSL_RAYTRACING_HELPERS);
        }

        // 2. Compound struct declarations if any.
        for row in 0..view.compounds.len() {
            let cty = Ty::compound(row as u32).ok_or(EmitError::LimitExceeded { what: "compound row" })?;
            let members = view.members(cty);
            ctx.out.push_str(alloc, "struct _bz_c");
            push_u32(ctx.out, alloc, row as u32);
            ctx.out.push_str(alloc, " {\n");
            for (mi, &m) in members.iter().enumerate() {
                ctx.out.push_str(alloc, "  ");
                ctx.write_ty(Ty(m), alloc)?;
                ctx.out.push_str(alloc, " f");
                push_u32(ctx.out, alloc, mi as u32);
                ctx.out.push_str(alloc, ";\n");
            }
            ctx.out.push_str(alloc, "};\n\n");
        }

        if vertex_pos_struct {
            ctx.out.push_str(alloc, "struct _bz_vs_out {\n  float4 pos [[position]];\n};\n\n");
        }

        // 3. Function signature.
        match conv {
            Conv::GpuVertex => {
                ctx.out.push_str(alloc, "vertex ");
                if vertex_pos_struct {
                    ctx.out.push_str(alloc, "_bz_vs_out");
                } else if ret_ty == Ty::NONE {
                    ctx.out.push_str(alloc, "void");
                } else {
                    ctx.write_ty(ret_ty, alloc)?;
                }
            }
            Conv::GpuFragment => {
                ctx.out.push_str(alloc, "fragment ");
                if ret_ty == Ty::NONE {
                    ctx.out.push_str(alloc, "void");
                } else {
                    ctx.write_ty(ret_ty, alloc)?;
                }
            }
            Conv::GpuKernel => ctx.out.push_str(alloc, "kernel void"),
            Conv::GpuDevice => {
                ctx.out.push_str(alloc, "static inline ");
                if ret_ty == Ty::NONE {
                    ctx.out.push_str(alloc, "void");
                } else {
                    ctx.write_ty(ret_ty, alloc)?;
                }
            }
            _ => return Err(EmitError::UnsupportedConv(conv)),
        }
        ctx.out.push(alloc, ' ');
        ctx.out.push_str(alloc, opts.entry_name);
        ctx.out.push(alloc, '(');

        let entry_params = view.params(Block(0));
        let mut buf_slot = 0u32;
        let mut tex_slot = 0u32;
        let mut samp_slot = 0u32;
        let mut param_count = 0u32;

        for (p_idx, p_inst) in entry_params.clone().enumerate() {
            if param_count > 0 {
                ctx.out.push_str(alloc, ", ");
            }
            param_count += 1;
            let p_ty = Ty(view.tys[p_inst]);
            if conv == Conv::GpuDevice {
                if p_ty == Ty::TEX2D && opts.is_writable_texture(p_idx as u32) {
                    ctx.out.push_str(alloc, "texture2d<float, access::write>");
                } else {
                    ctx.write_ty(p_ty, alloc)?;
                }
                ctx.out.push_str(alloc, " v");
                push_u32(ctx.out, alloc, p_inst as u32);
            } else if p_ty.is_ptr() {
                ctx.write_ty(p_ty, alloc)?;
                ctx.out.push_str(alloc, " v");
                push_u32(ctx.out, alloc, p_inst as u32);
                ctx.out.push_str(alloc, " [[buffer(");
                push_u32(ctx.out, alloc, buf_slot);
                ctx.out.push_str(alloc, ")]]");
                buf_slot += 1;
            } else if p_ty == Ty::TEX2D {
                if opts.is_writable_texture(p_idx as u32) {
                    ctx.out.push_str(alloc, "texture2d<float, access::write> v");
                } else {
                    ctx.out.push_str(alloc, "texture2d<float> v");
                }
                push_u32(ctx.out, alloc, p_inst as u32);
                ctx.out.push_str(alloc, " [[texture(");
                push_u32(ctx.out, alloc, tex_slot);
                ctx.out.push_str(alloc, ")]]");
                tex_slot += 1;
            } else if p_ty == Ty::SAMPLER {
                ctx.out.push_str(alloc, "sampler v");
                push_u32(ctx.out, alloc, p_inst as u32);
                ctx.out.push_str(alloc, " [[sampler(");
                push_u32(ctx.out, alloc, samp_slot);
                ctx.out.push_str(alloc, ")]]");
                samp_slot += 1;
            } else if p_ty == Ty::TLAS {
                ctx.out.push_str(alloc, "instance_acceleration_structure v");
                push_u32(ctx.out, alloc, p_inst as u32);
                ctx.out.push_str(alloc, " [[buffer(");
                push_u32(ctx.out, alloc, buf_slot);
                ctx.out.push_str(alloc, ")]]");
                buf_slot += 1;
            } else {
                ctx.out.push_str(alloc, "constant ");
                ctx.write_ty(p_ty, alloc)?;
                ctx.out.push_str(alloc, "& v");
                push_u32(ctx.out, alloc, p_inst as u32);
                ctx.out.push_str(alloc, " [[buffer(");
                push_u32(ctx.out, alloc, buf_slot);
                ctx.out.push_str(alloc, ")]]");
                buf_slot += 1;
            }
        }

        // Companion runtime byte-length bindings for dynamically clamped buffers.
        if let Some(bplan) = bounds {
            for (p_idx, p_inst) in (entry_params.start..entry_params.end).enumerate() {
                if !bplan.needs_runtime_len(p_idx) {
                    continue;
                }
                if param_count > 0 {
                    ctx.out.push_str(alloc, ", ");
                }
                param_count += 1;
                if conv == Conv::GpuDevice {
                    ctx.out.push_str(alloc, "uint _bz_len_v");
                    push_u32(ctx.out, alloc, p_inst as u32);
                } else {
                    ctx.out.push_str(alloc, "constant uint& _bz_len_v");
                    push_u32(ctx.out, alloc, p_inst as u32);
                    ctx.out.push_str(alloc, " [[buffer(");
                    push_u32(ctx.out, alloc, buf_slot);
                    ctx.out.push_str(alloc, ")]]");
                    buf_slot += 1;
                }
            }
        }

        if conv != Conv::GpuDevice {
            const BUILTIN_DECLS: [(usize, &str); 9] = [
                (GpuBuiltinKind::GlobalId as usize, "uint3 _bz_gid [[thread_position_in_grid]]"),
                (GpuBuiltinKind::LocalId as usize, "uint3 _bz_lid [[thread_position_in_threadgroup]]"),
                (GpuBuiltinKind::WorkgroupId as usize, "uint3 _bz_wgid [[threadgroup_position_in_grid]]"),
                (GpuBuiltinKind::SubgroupId as usize, "uint _bz_sgid [[simdgroup_index_in_threadgroup]]"),
                (GpuBuiltinKind::SubgroupLane as usize, "uint _bz_sglane [[thread_index_in_simdgroup]]"),
                (GpuBuiltinKind::VertexId as usize, "uint _bz_vid [[vertex_id]]"),
                (GpuBuiltinKind::InstanceId as usize, "uint _bz_iid [[instance_id]]"),
                (GpuBuiltinKind::FragCoord as usize, "float4 _bz_fragcoord [[position]]"),
                (GpuBuiltinKind::FrontFacing as usize, "bool _bz_frontfacing [[front_facing]]"),
            ];
            for (idx, decl) in BUILTIN_DECLS {
                if used_builtins[idx] {
                    if param_count > 0 {
                        ctx.out.push_str(alloc, ", ");
                    }
                    param_count += 1;
                    ctx.out.push_str(alloc, decl);
                }
            }
        }
        ctx.out.push_str(alloc, ") {\n");

        // 4. Local & workgroup-shared memory slots.
        for (s_idx, slot) in view.slots.iter().enumerate() {
            let size = slot.size.max(1);
            if SlotKind::from_byte(slot.kind) == Some(SlotKind::WorkgroupShared) {
                ctx.out.push_str(alloc, "  threadgroup uchar ss");
            } else {
                ctx.out.push_str(alloc, "  thread uchar ss");
            }
            push_u32(ctx.out, alloc, s_idx as u32);
            ctx.out.push(alloc, '[');
            push_u32(ctx.out, alloc, size);
            ctx.out.push_str(alloc, "];\n");
        }

        // 4b. Declared workgroup-shared memory buffers (`threadgroup <T> <name>[<len>];`).
        for spec in shared_buffers {
            ctx.out.push_str(alloc, "  threadgroup ");
            ctx.out.push_str(alloc, spec.elem_ty.msl_name());
            ctx.out.push(alloc, ' ');
            ctx.out.push_str(alloc, spec.name);
            ctx.out.push(alloc, '[');
            push_u32(ctx.out, alloc, spec.len);
            ctx.out.push_str(alloc, "];\n");
        }

        if structured.uses_multilevel_dispatch {
            ctx.out.push_str(alloc, "  uint _bz_br = 0u;\n");
        }

        // 1-register thread-local GPU loop fuel (emitted ONLY if at least one loop needs fuel!).
        if let Some(fplan) = fuel
            && fplan.needs_fuel_counter()
        {
            ctx.out.push_str(alloc, "  uint _bz_gpu_fuel = ");
            push_u32(ctx.out, alloc, fplan.initial_fuel);
            ctx.out.push_str(alloc, "u;\n");
        }

        // 5. Pre-declare non-entry SSA values & block params.
        for inst in 0..view.len() {
            if entry_params.contains(&inst) {
                continue;
            }
            let ty = Ty(view.tys[inst]);
            if ty == Ty::NONE {
                continue;
            }
            ctx.out.push_str(alloc, "  ");
            ctx.write_ty(ty, alloc)?;
            ctx.out.push_str(alloc, " v");
            push_u32(ctx.out, alloc, inst as u32);
            ctx.out.push_str(alloc, " = ");
            ctx.write_zero_init(ty, alloc)?;
            ctx.out.push_str(alloc, ";\n");
        }

        // 6. Emit structured body.
        ctx.emit_stmt(structured.root, 1, alloc)?;
        ctx.out.push_str(alloc, "}\n");
    }

    Ok(LinearGuard::dismiss(out))
}

#[derive(Clone, Copy, Debug)]
struct MslScope {
    id: u32,
}

struct MslCtx<'a, 'v, 'id, 'c> {
    view: View<'v>,
    cfg: &'a StructuredCfg<'c>,
    bounds: Option<&'a BoundsPlan<'c>>,
    fuel: Option<&'a LoopFuelPlan<'c>>,
    conv: Conv,
    ret_ty: Ty,
    vertex_pos_struct: bool,
    out: &'a mut UnmanagedString<'id>,
    scopes: &'a mut UnmanagedVec<'id, MslScope>,
    next_scope_id: u32,
}

impl<'a, 'v, 'id, 'c> MslCtx<'a, 'v, 'id, 'c> {
    fn fresh_scope_id(&mut self) -> u32 {
        let id = self.next_scope_id;
        self.next_scope_id = id.wrapping_add(1);
        id
    }

    fn write_scalar<A: Allocator>(&mut self, s: Scalar, alloc: &BrandedAlloc<'id, A>) -> Result<(), EmitError> {
        let name = match s {
            Scalar::None => "void",
            Scalar::I1 => "bool",
            Scalar::I8 => "char",
            Scalar::I16 => "short",
            Scalar::I32 => "int",
            Scalar::I64 => "long",
            Scalar::F16 => "half",
            Scalar::F32 => "float",
            Scalar::Tex2d => "texture2d<float>",
            Scalar::Sampler => "sampler",
            Scalar::Tlas => "instance_acceleration_structure",
            Scalar::I128 | Scalar::F64 | Scalar::F128 | Scalar::Ptr => {
                return Err(EmitError::UnsupportedType { ty: Ty::scalar(s), target: TARGET });
            }
        };
        self.out.push_str(alloc, name);
        Ok(())
    }

    fn write_unsigned_scalar<A: Allocator>(&mut self, s: Scalar, alloc: &BrandedAlloc<'id, A>) -> Result<(), EmitError> {
        let name = match s {
            Scalar::I1 => "bool",
            Scalar::I8 => "uchar",
            Scalar::I16 => "ushort",
            Scalar::I32 => "uint",
            Scalar::I64 => "ulong",
            _ => return self.write_scalar(s, alloc),
        };
        self.out.push_str(alloc, name);
        Ok(())
    }

    fn write_ty<A: Allocator>(&mut self, ty: Ty, alloc: &BrandedAlloc<'id, A>) -> Result<(), EmitError> {
        match ty.form() {
            Form::Scalar => {
                if ty.elem() == Scalar::Ptr {
                    let space = match ty.addr_space() {
                        AddrSpace::Global => "device uchar*",
                        AddrSpace::Shared => "threadgroup uchar*",
                        AddrSpace::Constant | AddrSpace::Param => "constant uchar*",
                        AddrSpace::Local | AddrSpace::Generic => "thread uchar*",
                    };
                    self.out.push_str(alloc, space);
                    Ok(())
                } else {
                    self.write_scalar(ty.elem(), alloc)
                }
            }
            Form::Vector => {
                let lanes = ty.lanes();
                if lanes != 2 && lanes != 4 {
                    return Err(EmitError::UnsupportedType { ty, target: TARGET });
                }
                self.write_scalar(ty.elem(), alloc)?;
                push_u32(self.out, alloc, lanes);
                Ok(())
            }
            Form::Compound => {
                let row = (ty.0 & 0x7fff) as u32;
                self.out.push_str(alloc, "_bz_c");
                push_u32(self.out, alloc, row);
                Ok(())
            }
            Form::Scalable => Err(EmitError::UnsupportedType { ty, target: TARGET }),
        }
    }

    fn write_unsigned_ty<A: Allocator>(&mut self, ty: Ty, alloc: &BrandedAlloc<'id, A>) -> Result<(), EmitError> {
        match ty.form() {
            Form::Scalar => self.write_unsigned_scalar(ty.elem(), alloc),
            Form::Vector => {
                let lanes = ty.lanes();
                self.write_unsigned_scalar(ty.elem(), alloc)?;
                push_u32(self.out, alloc, lanes);
                Ok(())
            }
            _ => self.write_ty(ty, alloc),
        }
    }

    fn write_ptr_elem_space(space: AddrSpace) -> &'static str {
        match space {
            AddrSpace::Global => "device",
            AddrSpace::Shared => "threadgroup",
            AddrSpace::Constant | AddrSpace::Param => "constant",
            AddrSpace::Local | AddrSpace::Generic => "thread",
        }
    }

    fn write_zero_init<A: Allocator>(&mut self, ty: Ty, alloc: &BrandedAlloc<'id, A>) -> Result<(), EmitError> {
        match ty.form() {
            Form::Scalar => match ty.elem() {
                Scalar::I1 => self.out.push_str(alloc, "false"),
                Scalar::I8 | Scalar::I16 | Scalar::I32 | Scalar::I64 => self.out.push_str(alloc, "0"),
                Scalar::F16 | Scalar::F32 => self.out.push_str(alloc, "0.0f"),
                Scalar::Ptr => self.out.push_str(alloc, "nullptr"),
                _ => return Err(EmitError::UnsupportedType { ty, target: TARGET }),
            },
            Form::Vector => {
                self.write_ty(ty, alloc)?;
                self.out.push_str(alloc, "(0)");
            }
            Form::Compound => self.out.push_str(alloc, "{}"),
            Form::Scalable => return Err(EmitError::UnsupportedType { ty, target: TARGET }),
        }
        Ok(())
    }

    fn emit_moves<A: Allocator>(
        &mut self,
        range: crate::structurize::RangeU32,
        indent: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), EmitError> {
        let moves = self.cfg.edge_moves(range);
        if moves.is_empty() {
            return Ok(());
        }
        if moves.len() == 1 {
            let m = moves[0];
            push_indent(self.out, alloc, indent);
            self.out.push(alloc, 'v');
            push_u32(self.out, alloc, m.param.0);
            self.out.push_str(alloc, " = v");
            push_u32(self.out, alloc, m.arg.0);
            self.out.push_str(alloc, ";\n");
            return Ok(());
        }
        push_indent(self.out, alloc, indent);
        self.out.push_str(alloc, "{\n");
        for (idx, m) in moves.iter().enumerate() {
            let mty = self.view.ty(m.param);
            push_indent(self.out, alloc, indent + 1);
            self.write_ty(mty, alloc)?;
            self.out.push_str(alloc, " _p");
            push_u32(self.out, alloc, idx as u32);
            self.out.push_str(alloc, " = v");
            push_u32(self.out, alloc, m.arg.0);
            self.out.push_str(alloc, ";\n");
        }
        for (idx, m) in moves.iter().enumerate() {
            push_indent(self.out, alloc, indent + 1);
            self.out.push(alloc, 'v');
            push_u32(self.out, alloc, m.param.0);
            self.out.push_str(alloc, " = _p");
            push_u32(self.out, alloc, idx as u32);
            self.out.push_str(alloc, ";\n");
        }
        push_indent(self.out, alloc, indent);
        self.out.push_str(alloc, "}\n");
        Ok(())
    }

    fn emit_early_return<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) -> Result<(), EmitError> {
        if self.ret_ty == Ty::NONE {
            self.out.push_str(alloc, "return;");
        } else if self.vertex_pos_struct {
            self.out.push_str(alloc, "return _bz_vs_out{ float4(0) };");
        } else {
            self.out.push_str(alloc, "return ");
            self.write_zero_init(self.ret_ty, alloc)?;
            self.out.push(alloc, ';');
        }
        Ok(())
    }

    fn emit_fuel_tick<A: Allocator>(
        &mut self,
        target: Block,
        indent: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), EmitError> {
        if let Some(fplan) = self.fuel
            && fplan.loop_needs_fuel(target)
        {
            push_indent(self.out, alloc, indent);
            self.out.push_str(alloc, "_bz_gpu_fuel -= 1u; if (_bz_gpu_fuel == 0u) { ");
            self.emit_early_return(alloc)?;
            self.out.push_str(alloc, " }\n");
        }
        Ok(())
    }

    fn emit_stmt<A: Allocator>(
        &mut self,
        id: StmtId,
        indent: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), EmitError> {
        match self.cfg.stmt(id) {
            Stmt::Nop => {}
            Stmt::Seq(range) => {
                for &child in self.cfg.seq(range) {
                    self.emit_stmt(child, indent, alloc)?;
                }
            }
            Stmt::BasicBlock(block) => {
                let range = self.view.block(block);
                let params_end = self.view.params(block).end;
                let term = range.end.saturating_sub(1);
                for inst in params_end..term {
                    self.emit_inst(inst, indent, alloc)?;
                }
            }
            Stmt::AssignParams(range) => self.emit_moves(range, indent, alloc)?,
            Stmt::Block { target: _, body, after, has_multilevel_exit } => {
                let scope_id = self.fresh_scope_id();
                self.scopes.push(alloc, MslScope { id: scope_id });
                push_indent(self.out, alloc, indent);
                self.out.push_str(alloc, "for (;;) {\n");
                self.emit_stmt(body, indent + 1, alloc)?;
                push_indent(self.out, alloc, indent + 1);
                self.out.push_str(alloc, "break;\n");
                push_indent(self.out, alloc, indent);
                self.out.push_str(alloc, "}\n");
                let _ = self.scopes.pop();
                if self.cfg.uses_multilevel_dispatch {
                    push_indent(self.out, alloc, indent);
                    self.out.push_str(alloc, "if (_bz_br == ");
                    push_u32(self.out, alloc, scope_id);
                    self.out.push_str(alloc, "u) { _bz_br = 0u; }\n");
                    if has_multilevel_exit {
                        push_indent(self.out, alloc, indent);
                        self.out.push_str(alloc, "if (_bz_br != 0u) { break; }\n");
                    }
                }
                self.emit_stmt(after, indent, alloc)?;
            }
            Stmt::Loop { header, body, has_multilevel_exit } => {
                let scope_id = self.fresh_scope_id();
                self.scopes.push(alloc, MslScope { id: scope_id });
                push_indent(self.out, alloc, indent);
                self.out.push_str(alloc, "for (;;) {\n");
                self.emit_stmt(body, indent + 1, alloc)?;
                if self.cfg.uses_multilevel_dispatch {
                    push_indent(self.out, alloc, indent + 1);
                    self.out.push_str(alloc, "if (_bz_br == ");
                    push_u32(self.out, alloc, scope_id);
                    self.out.push_str(alloc, "u) {\n");
                    push_indent(self.out, alloc, indent + 2);
                    self.out.push_str(alloc, "_bz_br = 0u;\n");
                    self.emit_fuel_tick(header, indent + 2, alloc)?;
                    push_indent(self.out, alloc, indent + 2);
                    self.out.push_str(alloc, "continue;\n");
                    push_indent(self.out, alloc, indent + 1);
                    self.out.push_str(alloc, "}\n");
                }
                push_indent(self.out, alloc, indent + 1);
                self.out.push_str(alloc, "break;\n");
                push_indent(self.out, alloc, indent);
                self.out.push_str(alloc, "}\n");
                let _ = self.scopes.pop();
                if self.cfg.uses_multilevel_dispatch && has_multilevel_exit {
                    push_indent(self.out, alloc, indent);
                    self.out.push_str(alloc, "if (_bz_br != 0u) { break; }\n");
                }
            }
            Stmt::If { cond, then_body, else_body } => {
                push_indent(self.out, alloc, indent);
                self.out.push_str(alloc, "if (v");
                push_u32(self.out, alloc, cond.0);
                self.out.push_str(alloc, ") {\n");
                self.emit_stmt(then_body, indent + 1, alloc)?;
                push_indent(self.out, alloc, indent);
                self.out.push_str(alloc, "} else {\n");
                self.emit_stmt(else_body, indent + 1, alloc)?;
                push_indent(self.out, alloc, indent);
                self.out.push_str(alloc, "}\n");
            }
            Stmt::Switch { scrutinee, arms, default_body } => {
                let arm_list = self.cfg.arms(arms);
                if arm_list.is_empty() {
                    self.emit_stmt(default_body, indent, alloc)?;
                } else {
                    let scr_elem = self.view.ty(scrutinee).elem();
                    let is_u64 = scr_elem == Scalar::I64;
                    push_indent(self.out, alloc, indent);
                    match scr_elem {
                        Scalar::I8 => self.out.push_str(alloc, "switch (uint(uchar(v"),
                        Scalar::I16 => self.out.push_str(alloc, "switch (uint(ushort(v"),
                        Scalar::I64 => self.out.push_str(alloc, "switch (ulong(v"),
                        _ => self.out.push_str(alloc, "switch (uint(v"),
                    }
                    push_u32(self.out, alloc, scrutinee.0);
                    match scr_elem {
                        Scalar::I8 | Scalar::I16 => self.out.push_str(alloc, "))) {\n"),
                        _ => self.out.push_str(alloc, ")) {\n"),
                    }
                    for arm in arm_list {
                        push_indent(self.out, alloc, indent + 1);
                        self.out.push_str(alloc, "case ");
                        if is_u64 {
                            push_u64(self.out, alloc, arm.value as u64);
                            self.out.push_str(alloc, "ul: {\n");
                        } else {
                            push_u32(self.out, alloc, arm.value as u32);
                            self.out.push_str(alloc, "u: {\n");
                        }
                        self.emit_stmt(arm.body, indent + 2, alloc)?;
                        if !self.cfg.stmt_ends_with_terminator(arm.body) {
                            push_indent(self.out, alloc, indent + 2);
                            self.out.push_str(alloc, "break;\n");
                        }
                        push_indent(self.out, alloc, indent + 1);
                        self.out.push_str(alloc, "}\n");
                    }
                    push_indent(self.out, alloc, indent + 1);
                    self.out.push_str(alloc, "default: {\n");
                    self.emit_stmt(default_body, indent + 2, alloc)?;
                    if !self.cfg.stmt_ends_with_terminator(default_body) {
                        push_indent(self.out, alloc, indent + 2);
                        self.out.push_str(alloc, "break;\n");
                    }
                    push_indent(self.out, alloc, indent + 1);
                    self.out.push_str(alloc, "}\n");
                    push_indent(self.out, alloc, indent);
                    self.out.push_str(alloc, "}\n");
                }
            }
            Stmt::Jump { kind, depth, target, moves } => {
                self.emit_moves(moves, indent, alloc)?;
                if depth == 0 {
                    if kind == JumpKind::Continue {
                        self.emit_fuel_tick(target, indent, alloc)?;
                    }
                    push_indent(self.out, alloc, indent);
                    self.out.push_str(alloc, match kind {
                        JumpKind::Break => "break;\n",
                        JumpKind::Continue => "continue;\n",
                    });
                } else {
                    push_indent(self.out, alloc, indent);
                    let idx = self.scopes.len().saturating_sub(1 + depth as usize);
                    let target_id = self.scopes.as_slice()[idx].id;
                    self.out.push_str(alloc, "_bz_br = ");
                    push_u32(self.out, alloc, target_id);
                    self.out.push_str(alloc, "u; break;\n");
                }
            }
            Stmt::Return(range) => {
                let rets = self.cfg.returns(range);
                push_indent(self.out, alloc, indent);
                if rets.is_empty() {
                    self.out.push_str(alloc, "return;\n");
                } else if self.vertex_pos_struct {
                    self.out.push_str(alloc, "return _bz_vs_out{ v");
                    push_u32(self.out, alloc, rets[0].0);
                    self.out.push_str(alloc, " };\n");
                } else {
                    self.out.push_str(alloc, "return v");
                    push_u32(self.out, alloc, rets[0].0);
                    self.out.push_str(alloc, ";\n");
                }
            }
            Stmt::Discard => {
                push_indent(self.out, alloc, indent);
                self.out.push_str(alloc, "discard_fragment();\n");
            }
            Stmt::Trap(_) => {
                push_indent(self.out, alloc, indent);
                self.emit_early_return(alloc)?;
                self.out.push(alloc, '\n');
            }
            Stmt::Unreachable => {
                push_indent(self.out, alloc, indent);
                self.out.push_str(alloc, "__builtin_unreachable();\n");
            }
        }
        Ok(())
    }

    fn emit_lhs<A: Allocator>(&mut self, indent: u32, id: u32, alloc: &BrandedAlloc<'id, A>) {
        push_indent(self.out, alloc, indent);
        self.out.push(alloc, 'v');
        push_u32(self.out, alloc, id);
        self.out.push_str(alloc, " = ");
    }

    fn emit_inst<A: Allocator>(
        &mut self,
        inst: usize,
        indent: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), EmitError> {
        let op = self.view.op(inst);
        let ty = Ty(self.view.tys[inst]);
        let mut o = self.view.operands(inst);
        let id = inst as u32;

        match op {
            Op::Param | Op::SlotLive | Op::SlotDead | Op::Assume => {}
            Op::Iconst => {
                let raw = o.imm();
                self.emit_lhs(indent, id, alloc);
                match ty.elem() {
                    Scalar::I1 => self.out.push_str(alloc, if (raw & 1) != 0 { "true" } else { "false" }),
                    Scalar::I64 => {
                        push_i64(self.out, alloc, i64::from(raw as i32));
                        self.out.push(alloc, 'L');
                    }
                    _ => push_i64(self.out, alloc, i64::from(raw as i32)),
                }
                self.out.push_str(alloc, ";\n");
            }
            Op::IconstWide => {
                let words = o.constant();
                let lo = u64::from(words.first().copied().unwrap_or(0));
                let hi = u64::from(words.get(1).copied().unwrap_or(0));
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, "(long)");
                push_u64(self.out, alloc, (hi << 32) | lo);
                self.out.push_str(alloc, "ULL;\n");
            }
            Op::Fconst => {
                let bits = o.imm();
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, "as_type<");
                self.write_ty(ty, alloc)?;
                if ty.elem() == Scalar::F16 {
                    self.out.push_str(alloc, ">((ushort)");
                    push_hex_u32(self.out, alloc, bits & 0xffff);
                    self.out.push_str(alloc, "u);\n");
                } else {
                    self.out.push_str(alloc, ">(");
                    push_hex_u32(self.out, alloc, bits);
                    self.out.push_str(alloc, "u);\n");
                }
            }
            Op::Null => {
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, "nullptr;\n");
            }
            Op::Uninit => {
                self.emit_lhs(indent, id, alloc);
                self.write_zero_init(ty, alloc)?;
                self.out.push_str(alloc, ";\n");
            }
            Op::Add | Op::Sub | Op::Mul | Op::Sdiv | Op::Srem | Op::And | Op::Or | Op::Xor
            | Op::Shl | Op::Ashr | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv => {
                let (a, b) = (o.value(), o.value());
                let sym = match op {
                    Op::Add | Op::Fadd => " + v",
                    Op::Sub | Op::Fsub => " - v",
                    Op::Mul | Op::Fmul => " * v",
                    Op::Sdiv | Op::Fdiv => " / v",
                    Op::Srem => " % v",
                    Op::And => " & v",
                    Op::Or => " | v",
                    Op::Xor => " ^ v",
                    Op::Shl => " << v",
                    Op::Ashr => " >> v",
                    _ => unreachable!(),
                };
                self.emit_lhs(indent, id, alloc);
                self.out.push(alloc, 'v');
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, sym);
                push_u32(self.out, alloc, b.0);
                self.out.push_str(alloc, ";\n");
            }
            Op::Udiv | Op::Urem | Op::Lshr => {
                let (a, b) = (o.value(), o.value());
                let sym = match op {
                    Op::Udiv => " / ",
                    Op::Urem => " % ",
                    _ => " >> ",
                };
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, "as_type<");
                self.write_ty(ty, alloc)?;
                self.out.push_str(alloc, ">(as_type<");
                self.write_unsigned_ty(ty, alloc)?;
                self.out.push_str(alloc, ">(v");
                push_u32(self.out, alloc, a.0);
                self.out.push(alloc, ')');
                self.out.push_str(alloc, sym);
                self.out.push_str(alloc, "as_type<");
                self.write_unsigned_ty(ty, alloc)?;
                self.out.push_str(alloc, ">(v");
                push_u32(self.out, alloc, b.0);
                self.out.push_str(alloc, "));\n");
            }
            Op::Neg | Op::Fneg => {
                let a = o.value();
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, "-v");
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, ";\n");
            }
            Op::Not => {
                let a = o.value();
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, if ty.elem() == Scalar::I1 { "!v" } else { "~v" });
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, ";\n");
            }
            Op::Smin | Op::Smax | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum => {
                let (a, b) = (o.value(), o.value());
                let fn_name = match op {
                    Op::Smin | Op::FminNum | Op::Fminimum => "min(v",
                    _ => "max(v",
                };
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, fn_name);
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, ", v");
                push_u32(self.out, alloc, b.0);
                self.out.push_str(alloc, ");\n");
            }
            Op::Umin | Op::Umax => {
                let (a, b) = (o.value(), o.value());
                let fn_name = if op == Op::Umin { "min" } else { "max" };
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, "as_type<");
                self.write_ty(ty, alloc)?;
                self.out.push_str(alloc, ">(");
                self.out.push_str(alloc, fn_name);
                self.out.push_str(alloc, "(as_type<");
                self.write_unsigned_ty(ty, alloc)?;
                self.out.push_str(alloc, ">(v");
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, "), as_type<");
                self.write_unsigned_ty(ty, alloc)?;
                self.out.push_str(alloc, ">(v");
                push_u32(self.out, alloc, b.0);
                self.out.push_str(alloc, ")));\n");
            }
            Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround
            | Op::Clz | Op::Ctz | Op::Popcnt => {
                let a = o.value();
                let fn_name = match op {
                    Op::Fabs => "fabs(v",
                    Op::Sqrt => "sqrt(v",
                    Op::Floor => "floor(v",
                    Op::Ceil => "ceil(v",
                    Op::Ftrunc => "trunc(v",
                    Op::Nearest => "rint(v",
                    Op::Fround => "round(v",
                    Op::Clz => "clz(v",
                    Op::Ctz => "ctz(v",
                    Op::Popcnt => "popcount(v",
                    _ => unreachable!(),
                };
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, fn_name);
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, ");\n");
            }
            Op::Fma | Op::Fmuladd => {
                let (a, b, c) = (o.value(), o.value(), o.value());
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, "fma(v");
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, ", v");
                push_u32(self.out, alloc, b.0);
                self.out.push_str(alloc, ", v");
                push_u32(self.out, alloc, c.0);
                self.out.push_str(alloc, ");\n");
            }
            Op::Icmp => {
                let cond = o.int_cond();
                let (a, b) = (o.value(), o.value());
                let op_ty = self.view.ty(a);
                let (sym, unsigned) = match cond {
                    IntCond::Eq => (" == ", false),
                    IntCond::Ne => (" != ", false),
                    IntCond::Slt => (" < ", false),
                    IntCond::Sle => (" <= ", false),
                    IntCond::Sgt => (" > ", false),
                    IntCond::Sge => (" >= ", false),
                    IntCond::Ult => (" < ", true),
                    IntCond::Ule => (" <= ", true),
                    IntCond::Ugt => (" > ", true),
                    IntCond::Uge => (" >= ", true),
                };
                self.emit_lhs(indent, id, alloc);
                if unsigned && !op_ty.is_ptr() {
                    self.out.push_str(alloc, "(as_type<");
                    self.write_unsigned_ty(op_ty, alloc)?;
                    self.out.push_str(alloc, ">(v");
                    push_u32(self.out, alloc, a.0);
                    self.out.push(alloc, ')');
                    self.out.push_str(alloc, sym);
                    self.out.push_str(alloc, "as_type<");
                    self.write_unsigned_ty(op_ty, alloc)?;
                    self.out.push_str(alloc, ">(v");
                    push_u32(self.out, alloc, b.0);
                    self.out.push_str(alloc, "));\n");
                } else {
                    self.out.push_str(alloc, "(v");
                    push_u32(self.out, alloc, a.0);
                    self.out.push_str(alloc, sym);
                    self.out.push(alloc, 'v');
                    push_u32(self.out, alloc, b.0);
                    self.out.push_str(alloc, ");\n");
                }
            }
            Op::Fcmp => {
                let cond = o.float_cond();
                let (a, b) = (o.value(), o.value());
                self.emit_lhs(indent, id, alloc);
                match cond {
                    FloatCond::False => self.out.push_str(alloc, "false;\n"),
                    FloatCond::True => self.out.push_str(alloc, "true;\n"),
                    FloatCond::Ord => {
                        self.out.push_str(alloc, "(!isnan(v");
                        push_u32(self.out, alloc, a.0);
                        self.out.push_str(alloc, ") && !isnan(v");
                        push_u32(self.out, alloc, b.0);
                        self.out.push_str(alloc, "));\n");
                    }
                    FloatCond::Uno => {
                        self.out.push_str(alloc, "(isnan(v");
                        push_u32(self.out, alloc, a.0);
                        self.out.push_str(alloc, ") || isnan(v");
                        push_u32(self.out, alloc, b.0);
                        self.out.push_str(alloc, "));\n");
                    }
                    _ => {
                        let sym = match cond {
                            FloatCond::Oeq | FloatCond::Ueq => " == v",
                            FloatCond::One | FloatCond::Une => " != v",
                            FloatCond::Olt | FloatCond::Ult => " < v",
                            FloatCond::Ole | FloatCond::Ule => " <= v",
                            FloatCond::Ogt | FloatCond::Ugt => " > v",
                            FloatCond::Oge | FloatCond::Uge => " >= v",
                            _ => unreachable!(),
                        };
                        self.out.push_str(alloc, "(v");
                        push_u32(self.out, alloc, a.0);
                        self.out.push_str(alloc, sym);
                        push_u32(self.out, alloc, b.0);
                        self.out.push_str(alloc, ");\n");
                    }
                }
            }
            Op::Select => {
                let (c, a, b) = (o.value(), o.value(), o.value());
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, "select(v");
                push_u32(self.out, alloc, b.0);
                self.out.push_str(alloc, ", v");
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, ", v");
                push_u32(self.out, alloc, c.0);
                self.out.push_str(alloc, ");\n");
            }
            Op::Zext | Op::UitoFp => {
                let a = o.value();
                let from_ty = self.view.ty(a);
                self.emit_lhs(indent, id, alloc);
                self.out.push(alloc, '(');
                self.write_ty(ty, alloc)?;
                self.out.push_str(alloc, ")(as_type<");
                self.write_unsigned_ty(from_ty, alloc)?;
                self.out.push_str(alloc, ">(v");
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, "));\n");
            }
            Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::SitoFp | Op::FptoSi => {
                let a = o.value();
                self.emit_lhs(indent, id, alloc);
                self.out.push(alloc, '(');
                self.write_ty(ty, alloc)?;
                self.out.push_str(alloc, ")(v");
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, ");\n");
            }
            Op::FptoUi => {
                let a = o.value();
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, "as_type<");
                self.write_ty(ty, alloc)?;
                self.out.push_str(alloc, ">((");
                self.write_unsigned_ty(ty, alloc)?;
                self.out.push_str(alloc, ")(v");
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, "));\n");
            }
            Op::Bitcast => {
                let a = o.value();
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, "as_type<");
                self.write_ty(ty, alloc)?;
                self.out.push_str(alloc, ">(v");
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, ");\n");
            }
            Op::Freeze => {
                let a = o.value();
                self.emit_lhs(indent, id, alloc);
                self.out.push(alloc, 'v');
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, ";\n");
            }
            Op::SlotAddr => {
                let slot = o.slot();
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, "ss");
                push_u32(self.out, alloc, slot.0);
                self.out.push_str(alloc, ";\n");
            }
            Op::PtrAdd => {
                let (p, off) = (o.value(), o.value());
                self.emit_lhs(indent, id, alloc);
                self.out.push(alloc, 'v');
                push_u32(self.out, alloc, p.0);
                self.out.push_str(alloc, " + v");
                push_u32(self.out, alloc, off.0);
                self.out.push_str(alloc, ";\n");
            }
            Op::Load => {
                let (ptr, offset) = (o.value(), o.offset());
                if let Some(bplan) = self.bounds
                    && let Some(plan) = bplan.access(inst)
                {
                    self.emit_safe_load(indent, id, ty, plan, bplan, alloc)?;
                } else {
                    let space = Self::write_ptr_elem_space(self.view.ty(ptr).addr_space());
                    self.emit_lhs(indent, id, alloc);
                    self.out.push_str(alloc, "*reinterpret_cast<");
                    self.out.push_str(alloc, space);
                    self.out.push(alloc, ' ');
                    self.write_ty(ty, alloc)?;
                    self.out.push_str(alloc, "*>(v");
                    push_u32(self.out, alloc, ptr.0);
                    if offset != 0 {
                        self.out.push_str(alloc, " + ");
                        push_i64(self.out, alloc, i64::from(offset));
                    }
                    self.out.push_str(alloc, ");\n");
                }
            }
            Op::Store => {
                let (val, ptr, offset) = (o.value(), o.value(), o.offset());
                let val_ty = self.view.ty(val);
                if let Some(bplan) = self.bounds
                    && let Some(plan) = bplan.access(inst)
                {
                    self.emit_safe_store(indent, val, val_ty, plan, bplan, alloc)?;
                } else {
                    let space = Self::write_ptr_elem_space(self.view.ty(ptr).addr_space());
                    push_indent(self.out, alloc, indent);
                    self.out.push_str(alloc, "*reinterpret_cast<");
                    self.out.push_str(alloc, space);
                    self.out.push(alloc, ' ');
                    self.write_ty(val_ty, alloc)?;
                    self.out.push_str(alloc, "*>(v");
                    push_u32(self.out, alloc, ptr.0);
                    if offset != 0 {
                        self.out.push_str(alloc, " + ");
                        push_i64(self.out, alloc, i64::from(offset));
                    }
                    self.out.push_str(alloc, ") = v");
                    push_u32(self.out, alloc, val.0);
                    self.out.push_str(alloc, ";\n");
                }
            }
            Op::Splat => {
                let s = o.value();
                self.emit_lhs(indent, id, alloc);
                self.write_ty(ty, alloc)?;
                self.out.push_str(alloc, "(v");
                push_u32(self.out, alloc, s.0);
                self.out.push_str(alloc, ");\n");
            }
            Op::Extract => {
                let (vec, lane) = (o.value(), o.imm());
                self.emit_lhs(indent, id, alloc);
                self.out.push(alloc, 'v');
                push_u32(self.out, alloc, vec.0);
                self.out.push(alloc, '[');
                push_u32(self.out, alloc, lane);
                self.out.push_str(alloc, "];\n");
            }
            Op::Insert => {
                let (vec, val, lane) = (o.value(), o.value(), o.imm());
                self.emit_lhs(indent, id, alloc);
                self.out.push(alloc, 'v');
                push_u32(self.out, alloc, vec.0);
                self.out.push_str(alloc, "; v");
                push_u32(self.out, alloc, id);
                self.out.push(alloc, '[');
                push_u32(self.out, alloc, lane);
                self.out.push_str(alloc, "] = v");
                push_u32(self.out, alloc, val.0);
                self.out.push_str(alloc, ";\n");
            }
            Op::Project => {
                let (agg, field) = (o.value(), o.imm());
                self.emit_lhs(indent, id, alloc);
                self.out.push(alloc, 'v');
                push_u32(self.out, alloc, agg.0);
                self.out.push_str(alloc, ".f");
                push_u32(self.out, alloc, field);
                self.out.push_str(alloc, ";\n");
            }
            Op::AddrSpaceCast => {
                let src = o.value();
                let src_space = self.view.ty(src).addr_space();
                let dst_space = ty.addr_space();
                self.emit_lhs(indent, id, alloc);
                if src_space == dst_space {
                    self.out.push(alloc, 'v');
                    push_u32(self.out, alloc, src.0);
                    self.out.push_str(alloc, ";\n");
                } else {
                    self.out.push(alloc, '(');
                    self.write_ty(ty, alloc)?;
                    self.out.push_str(alloc, ")(v");
                    push_u32(self.out, alloc, src.0);
                    self.out.push_str(alloc, ");\n");
                }
            }
            Op::GpuBarrier => {
                let bits = o.imm();
                let scope_wg = (bits & gpu_barrier::SCOPE_WORKGROUP) != 0;
                let mem_shared = (bits & gpu_barrier::MEM_SHARED) != 0;
                let mem_global = (bits & gpu_barrier::MEM_GLOBAL) != 0;
                let flags_str = match (mem_shared, mem_global) {
                    (true, true) => "mem_flags::mem_device | mem_flags::mem_threadgroup",
                    (true, false) => "mem_flags::mem_threadgroup",
                    (false, true) => "mem_flags::mem_device",
                    (false, false) => "mem_flags::mem_none",
                };
                push_indent(self.out, alloc, indent);
                self.out.push_str(alloc, if scope_wg { "threadgroup_barrier(" } else { "simdgroup_barrier(" });
                self.out.push_str(alloc, flags_str);
                self.out.push_str(alloc, ");\n");
            }
            Op::SubgroupOp => {
                let raw = o.imm();
                let vals = o.values();
                let kind = SubgroupKind::from_word(raw)
                    .ok_or(EmitError::InvalidOperand { inst: id, what: "unknown SubgroupKind" })?;
                let mut it = vals.iter();
                self.emit_lhs(indent, id, alloc);
                match kind {
                    SubgroupKind::Ballot => {
                        let p = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "ballot pred" })?;
                        self.out.push(alloc, '(');
                        self.write_ty(ty, alloc)?;
                        self.out.push_str(alloc, ")(uint64_t)(simd_vote::vote_t)simd_ballot(v");
                        push_u32(self.out, alloc, p.0);
                        self.out.push_str(alloc, ");\n");
                    }
                    SubgroupKind::Shuffle => {
                        let x = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "shuffle val" })?;
                        let lane = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "shuffle lane" })?;
                        self.out.push_str(alloc, "simd_shuffle(v");
                        push_u32(self.out, alloc, x.0);
                        self.out.push_str(alloc, ", (ushort)v");
                        push_u32(self.out, alloc, lane.0);
                        self.out.push_str(alloc, ");\n");
                    }
                    SubgroupKind::ShuffleXor => {
                        let x = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "shuffle_xor val" })?;
                        let mask = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "shuffle_xor mask" })?;
                        self.out.push_str(alloc, "simd_shuffle_xor(v");
                        push_u32(self.out, alloc, x.0);
                        self.out.push_str(alloc, ", (ushort)v");
                        push_u32(self.out, alloc, mask.0);
                        self.out.push_str(alloc, ");\n");
                    }
                    SubgroupKind::ReduceAdd => {
                        let x = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "reduce_add val" })?;
                        self.out.push_str(alloc, "simd_sum(v");
                        push_u32(self.out, alloc, x.0);
                        self.out.push_str(alloc, ");\n");
                    }
                    SubgroupKind::ReduceMin => {
                        let x = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "reduce_min val" })?;
                        self.out.push_str(alloc, "simd_min(v");
                        push_u32(self.out, alloc, x.0);
                        self.out.push_str(alloc, ");\n");
                    }
                    SubgroupKind::ReduceMax => {
                        let x = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "reduce_max val" })?;
                        self.out.push_str(alloc, "simd_max(v");
                        push_u32(self.out, alloc, x.0);
                        self.out.push_str(alloc, ");\n");
                    }
                    SubgroupKind::PrefixAdd => {
                        let x = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "prefix_add val" })?;
                        self.out.push_str(alloc, "simd_prefix_inclusive_sum(v");
                        push_u32(self.out, alloc, x.0);
                        self.out.push_str(alloc, ");\n");
                    }
                    SubgroupKind::BroadcastFirst => {
                        let x = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "broadcast_first val" })?;
                        self.out.push_str(alloc, "simd_broadcast_first(v");
                        push_u32(self.out, alloc, x.0);
                        self.out.push_str(alloc, ");\n");
                    }
                    SubgroupKind::Elect => self.out.push_str(alloc, "simd_is_first();\n"),
                }
            }
            Op::GpuBuiltin => {
                let raw = o.imm();
                let kind = GpuBuiltinKind::from_word(raw)
                    .ok_or(EmitError::InvalidOperand { inst: id, what: "unknown GpuBuiltinKind" })?;
                if self.conv == Conv::GpuDevice {
                    return Err(EmitError::UnsupportedOp { inst: id, op, target: "MSL 4.1 device helper" });
                }
                self.emit_lhs(indent, id, alloc);
                match kind {
                    GpuBuiltinKind::GlobalId | GpuBuiltinKind::LocalId | GpuBuiltinKind::WorkgroupId => {
                        let src = match kind {
                            GpuBuiltinKind::GlobalId => "_bz_gid",
                            GpuBuiltinKind::LocalId => "_bz_lid",
                            GpuBuiltinKind::WorkgroupId => "_bz_wgid",
                            _ => unreachable!(),
                        };
                        if ty.form() == Form::Vector && ty.lanes() == 4 {
                            self.out.push_str(alloc, "int4(int(");
                            self.out.push_str(alloc, src);
                            self.out.push_str(alloc, ".x), int(");
                            self.out.push_str(alloc, src);
                            self.out.push_str(alloc, ".y), int(");
                            self.out.push_str(alloc, src);
                            self.out.push_str(alloc, ".z), 0);\n");
                        } else if ty.form() == Form::Vector && ty.lanes() == 2 {
                            self.out.push_str(alloc, "int2(int(");
                            self.out.push_str(alloc, src);
                            self.out.push_str(alloc, ".x), int(");
                            self.out.push_str(alloc, src);
                            self.out.push_str(alloc, ".y));\n");
                        } else {
                            self.out.push(alloc, '(');
                            self.write_ty(ty, alloc)?;
                            self.out.push_str(alloc, ")(");
                            self.out.push_str(alloc, src);
                            self.out.push_str(alloc, ".x);\n");
                        }
                    }
                    GpuBuiltinKind::SubgroupId => {
                        self.out.push(alloc, '(');
                        self.write_ty(ty, alloc)?;
                        self.out.push_str(alloc, ")(_bz_sgid);\n");
                    }
                    GpuBuiltinKind::SubgroupLane => {
                        self.out.push(alloc, '(');
                        self.write_ty(ty, alloc)?;
                        self.out.push_str(alloc, ")(_bz_sglane);\n");
                    }
                    GpuBuiltinKind::VertexId => {
                        self.out.push(alloc, '(');
                        self.write_ty(ty, alloc)?;
                        self.out.push_str(alloc, ")(_bz_vid);\n");
                    }
                    GpuBuiltinKind::InstanceId => {
                        self.out.push(alloc, '(');
                        self.write_ty(ty, alloc)?;
                        self.out.push_str(alloc, ")(_bz_iid);\n");
                    }
                    GpuBuiltinKind::FragCoord => self.out.push_str(alloc, "_bz_fragcoord;\n"),
                    GpuBuiltinKind::FrontFacing => self.out.push_str(alloc, "_bz_frontfacing;\n"),
                }
            }
            Op::GpuDeriv => {
                let raw = o.imm();
                let val = o.value();
                let kind = GpuDerivKind::from_word(raw)
                    .ok_or(EmitError::InvalidOperand { inst: id, what: "unknown GpuDerivKind" })?;
                let fn_name = match kind {
                    GpuDerivKind::Dpdx | GpuDerivKind::DpdxFine => "dfdx(v",
                    GpuDerivKind::Dpdy | GpuDerivKind::DpdyFine => "dfdy(v",
                    GpuDerivKind::Fwidth | GpuDerivKind::FwidthFine => "fwidth(v",
                };
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, fn_name);
                push_u32(self.out, alloc, val.0);
                self.out.push_str(alloc, ");\n");
            }
            Op::TexSample => {
                let raw = o.imm();
                let tex = o.value();
                let samp = o.value();
                let coords = o.values();
                let kind = TexSampleKind::from_word(raw)
                    .ok_or(EmitError::InvalidOperand { inst: id, what: "unknown TexSampleKind" })?;
                let mut it = coords.iter();
                let uv = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "tex_sample coord" })?;
                self.emit_lhs(indent, id, alloc);
                self.out.push(alloc, 'v');
                push_u32(self.out, alloc, tex.0);
                match kind {
                    TexSampleKind::Implicit => {
                        self.out.push_str(alloc, ".sample(v");
                        push_u32(self.out, alloc, samp.0);
                        self.out.push_str(alloc, ", v");
                        push_u32(self.out, alloc, uv.0);
                        self.out.push_str(alloc, ");\n");
                    }
                    TexSampleKind::Lod => {
                        let lod = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "tex_sample lod" })?;
                        self.out.push_str(alloc, ".sample(v");
                        push_u32(self.out, alloc, samp.0);
                        self.out.push_str(alloc, ", v");
                        push_u32(self.out, alloc, uv.0);
                        self.out.push_str(alloc, ", level(v");
                        push_u32(self.out, alloc, lod.0);
                        self.out.push_str(alloc, "));\n");
                    }
                    TexSampleKind::Grad => {
                        let dx = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "tex_sample ddx" })?;
                        let dy = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "tex_sample ddy" })?;
                        self.out.push_str(alloc, ".sample(v");
                        push_u32(self.out, alloc, samp.0);
                        self.out.push_str(alloc, ", v");
                        push_u32(self.out, alloc, uv.0);
                        self.out.push_str(alloc, ", gradient2d(v");
                        push_u32(self.out, alloc, dx.0);
                        self.out.push_str(alloc, ", v");
                        push_u32(self.out, alloc, dy.0);
                        self.out.push_str(alloc, "));\n");
                    }
                    TexSampleKind::Load => {
                        self.out.push_str(alloc, ".read(uint2(v");
                        push_u32(self.out, alloc, uv.0);
                        self.out.push_str(alloc, "));\n");
                    }
                }
            }
            Op::RayQuery => {
                let raw = o.imm();
                let args = o.values();
                let kind = RayQueryKind::from_word(raw)
                    .ok_or(EmitError::InvalidOperand { inst: id, what: "unknown RayQueryKind" })?;
                let mut it = args.iter();
                let tlas = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "ray_query tlas" })?;
                let arg1 = it.next();
                push_indent(self.out, alloc, indent);
                self.out.push_str(alloc, "{\n");
                push_indent(self.out, alloc, indent + 1);
                self.out.push_str(alloc, "intersector<triangle_data, instancing> _rq_isect;\n");
                if kind == RayQueryKind::Occluded {
                    push_indent(self.out, alloc, indent + 1);
                    self.out.push_str(alloc, "_rq_isect.accept_any_intersection(true);\n");
                }
                push_indent(self.out, alloc, indent + 1);
                self.out.push_str(alloc, "ray _rq_ray;\n");
                push_indent(self.out, alloc, indent + 1);
                if let Some(a1) = arg1 {
                    let a1_ty = self.view.ty(a1);
                    if a1_ty.form() == Form::Vector && a1_ty.lanes() == 4 && a1_ty.elem() == Scalar::F32 {
                        self.out.push_str(alloc, "_rq_ray.origin = v");
                        push_u32(self.out, alloc, a1.0);
                        self.out.push_str(alloc, ".xyz;\n");
                    } else {
                        self.out.push_str(alloc, "_rq_ray.origin = float3(float(v");
                        push_u32(self.out, alloc, a1.0);
                        self.out.push_str(alloc, "), 0.0f, 0.0f);\n");
                    }
                } else {
                    self.out.push_str(alloc, "_rq_ray.origin = float3(0.0f);\n");
                }
                push_indent(self.out, alloc, indent + 1);
                if let Some(a2) = it.next() {
                    let a2_ty = self.view.ty(a2);
                    if a2_ty.form() == Form::Vector && a2_ty.lanes() == 4 && a2_ty.elem() == Scalar::F32 {
                        self.out.push_str(alloc, "_rq_ray.direction = v");
                        push_u32(self.out, alloc, a2.0);
                        self.out.push_str(alloc, ".xyz;\n");
                    } else {
                        self.out.push_str(alloc, "_rq_ray.direction = float3(0.0f, 0.0f, 1.0f);\n");
                    }
                } else {
                    self.out.push_str(alloc, "_rq_ray.direction = float3(0.0f, 0.0f, 1.0f);\n");
                }
                push_indent(self.out, alloc, indent + 1);
                self.out.push_str(alloc, "_rq_ray.min_distance = 0.001f;\n");
                push_indent(self.out, alloc, indent + 1);
                self.out.push_str(alloc, "_rq_ray.max_distance = 1e6f;\n");
                push_indent(self.out, alloc, indent + 1);
                self.out.push_str(alloc, "auto _rq_res = _rq_isect.intersect(_rq_ray, v");
                push_u32(self.out, alloc, tlas.0);
                self.out.push_str(alloc, ");\n");
                self.emit_lhs(indent + 1, id, alloc);
                match kind {
                    RayQueryKind::Occluded => {
                        self.out.push_str(alloc, "(_rq_res.type != intersection_type::none);\n");
                    }
                    RayQueryKind::Trace => {
                        self.out.push_str(alloc, "(_rq_res.type != intersection_type::none) ? _rq_res.distance : -1.0f;\n");
                    }
                }
                push_indent(self.out, alloc, indent);
                self.out.push_str(alloc, "}\n");
            }
            other => {
                return Err(EmitError::UnsupportedOp { inst: id, op: other, target: TARGET });
            }
        }
        Ok(())
    }

    fn write_safe_root<A: Allocator>(&mut self, root: PtrRoot, alloc: &BrandedAlloc<'id, A>) -> &'static str {
        match root {
            PtrRoot::Slot { slot, is_shared, .. } => {
                self.out.push_str(alloc, "ss");
                push_u32(self.out, alloc, slot);
                if is_shared { "threadgroup" } else { "thread" }
            }
            PtrRoot::Param { inst, space, .. } => {
                self.out.push(alloc, 'v');
                push_u32(self.out, alloc, inst);
                Self::write_ptr_elem_space(space)
            }
        }
    }

    fn write_raw_byte_offset_u32<A: Allocator>(
        &mut self,
        plan: MemAccessPlan,
        bplan: &BoundsPlan<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) {
        let dyn_offs = bplan.dyn_offsets(plan.dyn_offsets);
        if dyn_offs.is_empty() {
            if plan.const_byte_offset >= 0 {
                push_u64(self.out, alloc, plan.const_byte_offset as u64);
                self.out.push(alloc, 'u');
            } else {
                self.out.push_str(alloc, "uint(");
                push_i64(self.out, alloc, plan.const_byte_offset);
                self.out.push(alloc, ')');
            }
            return;
        }
        let has_const = plan.const_byte_offset != 0;
        let need_parens = dyn_offs.len() > 1 || has_const;
        if need_parens {
            self.out.push(alloc, '(');
        }
        for (i, &dv) in dyn_offs.iter().enumerate() {
            if i > 0 {
                self.out.push_str(alloc, " + ");
            }
            self.out.push_str(alloc, "uint(v");
            push_u32(self.out, alloc, dv.0);
            self.out.push(alloc, ')');
        }
        if plan.const_byte_offset > 0 {
            self.out.push_str(alloc, " + ");
            push_u64(self.out, alloc, plan.const_byte_offset as u64);
            self.out.push(alloc, 'u');
        } else if plan.const_byte_offset < 0 {
            self.out.push_str(alloc, " - ");
            push_u64(self.out, alloc, plan.const_byte_offset.unsigned_abs());
            self.out.push(alloc, 'u');
        }
        if need_parens {
            self.out.push(alloc, ')');
        }
    }

    fn emit_safe_load<A: Allocator>(
        &mut self,
        indent: u32,
        id: u32,
        ty: Ty,
        plan: MemAccessPlan,
        bplan: &BoundsPlan<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), EmitError> {
        let space = match plan.root {
            PtrRoot::Slot { is_shared: true, .. } => "threadgroup",
            PtrRoot::Slot { is_shared: false, .. } => "thread",
            PtrRoot::Param { space, .. } => Self::write_ptr_elem_space(space),
        };
        let dyn_offs = bplan.dyn_offsets(plan.dyn_offsets);
        self.emit_lhs(indent, id, alloc);
        match plan.action {
            BoundsAction::ProvenInBounds => {
                // 0% clamping overhead: statically proven in-bounds!
                self.out.push_str(alloc, "*reinterpret_cast<");
                self.out.push_str(alloc, space);
                self.out.push(alloc, ' ');
                self.write_ty(ty, alloc)?;
                self.out.push_str(alloc, "*>(");
                let _ = self.write_safe_root(plan.root, alloc);
                if !dyn_offs.is_empty() || plan.const_byte_offset != 0 {
                    self.out.push_str(alloc, " + ");
                    self.write_raw_byte_offset_u32(plan, bplan, alloc);
                }
                self.out.push_str(alloc, ");\n");
            }
            BoundsAction::ClampStatic { len_bytes } => {
                let max_off = len_bytes.saturating_sub(plan.access_bytes);
                self.out.push_str(alloc, "*reinterpret_cast<");
                self.out.push_str(alloc, space);
                self.out.push(alloc, ' ');
                self.write_ty(ty, alloc)?;
                self.out.push_str(alloc, "*>(");
                let _ = self.write_safe_root(plan.root, alloc);
                self.out.push_str(alloc, " + min(");
                self.write_raw_byte_offset_u32(plan, bplan, alloc);
                self.out.push_str(alloc, ", ");
                push_u32(self.out, alloc, max_off);
                self.out.push_str(alloc, "u));\n");
            }
            BoundsAction::ClampDynamic => {
                let root_inst = match plan.root {
                    PtrRoot::Param { inst, .. } => inst,
                    PtrRoot::Slot { .. } => unreachable!("slots always have static byte lengths"),
                };
                self.out.push_str(alloc, "(_bz_len_v");
                push_u32(self.out, alloc, root_inst);
                self.out.push_str(alloc, " >= ");
                push_u32(self.out, alloc, plan.access_bytes);
                self.out.push_str(alloc, "u) ? *reinterpret_cast<");
                self.out.push_str(alloc, space);
                self.out.push(alloc, ' ');
                self.write_ty(ty, alloc)?;
                self.out.push_str(alloc, "*>(v");
                push_u32(self.out, alloc, root_inst);
                self.out.push_str(alloc, " + min(");
                self.write_raw_byte_offset_u32(plan, bplan, alloc);
                self.out.push_str(alloc, ", _bz_len_v");
                push_u32(self.out, alloc, root_inst);
                self.out.push_str(alloc, " - ");
                push_u32(self.out, alloc, plan.access_bytes);
                self.out.push_str(alloc, "u)) : ");
                self.write_zero_init(ty, alloc)?;
                self.out.push_str(alloc, ";\n");
            }
        }
        Ok(())
    }

    fn emit_safe_store<A: Allocator>(
        &mut self,
        indent: u32,
        val: blaze_lir::Value,
        val_ty: Ty,
        plan: MemAccessPlan,
        bplan: &BoundsPlan<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), EmitError> {
        let space = match plan.root {
            PtrRoot::Slot { is_shared: true, .. } => "threadgroup",
            PtrRoot::Slot { is_shared: false, .. } => "thread",
            PtrRoot::Param { space, .. } => Self::write_ptr_elem_space(space),
        };
        let dyn_offs = bplan.dyn_offsets(plan.dyn_offsets);
        push_indent(self.out, alloc, indent);
        match plan.action {
            BoundsAction::ProvenInBounds => {
                self.out.push_str(alloc, "*reinterpret_cast<");
                self.out.push_str(alloc, space);
                self.out.push(alloc, ' ');
                self.write_ty(val_ty, alloc)?;
                self.out.push_str(alloc, "*>(");
                let _ = self.write_safe_root(plan.root, alloc);
                if !dyn_offs.is_empty() || plan.const_byte_offset != 0 {
                    self.out.push_str(alloc, " + ");
                    self.write_raw_byte_offset_u32(plan, bplan, alloc);
                }
                self.out.push_str(alloc, ") = v");
                push_u32(self.out, alloc, val.0);
                self.out.push_str(alloc, ";\n");
            }
            BoundsAction::ClampStatic { len_bytes } => {
                let max_off = len_bytes.saturating_sub(plan.access_bytes);
                self.out.push_str(alloc, "*reinterpret_cast<");
                self.out.push_str(alloc, space);
                self.out.push(alloc, ' ');
                self.write_ty(val_ty, alloc)?;
                self.out.push_str(alloc, "*>(");
                let _ = self.write_safe_root(plan.root, alloc);
                self.out.push_str(alloc, " + min(");
                self.write_raw_byte_offset_u32(plan, bplan, alloc);
                self.out.push_str(alloc, ", ");
                push_u32(self.out, alloc, max_off);
                self.out.push_str(alloc, "u)) = v");
                push_u32(self.out, alloc, val.0);
                self.out.push_str(alloc, ";\n");
            }
            BoundsAction::ClampDynamic => {
                let root_inst = match plan.root {
                    PtrRoot::Param { inst, .. } => inst,
                    PtrRoot::Slot { .. } => unreachable!("slots always have static byte lengths"),
                };
                self.out.push_str(alloc, "if (_bz_len_v");
                push_u32(self.out, alloc, root_inst);
                self.out.push_str(alloc, " >= ");
                push_u32(self.out, alloc, plan.access_bytes);
                self.out.push_str(alloc, "u) { *reinterpret_cast<");
                self.out.push_str(alloc, space);
                self.out.push(alloc, ' ');
                self.write_ty(val_ty, alloc)?;
                self.out.push_str(alloc, "*>(v");
                push_u32(self.out, alloc, root_inst);
                self.out.push_str(alloc, " + min(");
                self.write_raw_byte_offset_u32(plan, bplan, alloc);
                self.out.push_str(alloc, ", _bz_len_v");
                push_u32(self.out, alloc, root_inst);
                self.out.push_str(alloc, " - ");
                push_u32(self.out, alloc, plan.access_bytes);
                self.out.push_str(alloc, "u)) = v");
                push_u32(self.out, alloc, val.0);
                self.out.push_str(alloc, "; }\n");
            }
        }
        Ok(())
    }
}
