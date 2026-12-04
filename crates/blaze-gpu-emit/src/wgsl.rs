//! Direct **WebGPU Shading Language (WGSL)** emitter from structured [`blaze_lir::Verified`] LIR.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators:
//! writes directly into a branded [`UnmanagedString<'id>`] owned by the caller.

use core::alloc::Allocator;

use blaze_lir::{
    AddrSpace, Block, FloatCond, GpuBuiltinKind, GpuDerivKind, IntCond, Op, Scalar, SubgroupKind,
    TexSampleKind, Ty, Verified, View,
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
        SharedBufferSpec, SharedElemTy, UnsafeUncheckedGpuOptOut, VerifiedSafeGpuKernel,
        resolve_safe_shared_buffers,
    },
    structurize::{JumpKind, Stmt, StmtId, StructuredCfg, structurize},
};

const TARGET: &str = "WGSL";

/// Options controlling WGSL emission.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WgslOpts<'a> {
    /// Entry function name emitted in WGSL source (e.g. `"main"`).
    pub entry_name: &'a str,
    /// Workgroup size for `@compute` entry points (`@workgroup_size(x, y, z)`).
    pub workgroup_size: [u32; 3],
    /// Enables ray-tracing acceleration-structure binding emission (`false` by default).
    /// Note: standard WebGPU WGSL has no ray-query instruction; `Op::RayQuery` still fails loudly.
    pub has_raytracing: bool,
    /// Bitmask of entry parameter indices whose `Ty::TEX2D` handles emit as writable storage
    /// textures (`texture_storage_2d<rgba16float, write>`) rather than sampled `texture_2d<f32>`.
    pub writable_texture_mask: u64,
    /// Optional workgroup-shared memory buffers emitted as `var<workgroup> <name>: array<T, N>;`
    /// at module scope (defaults to `&[]`; when empty on [`emit_wgsl`], inherits any buffers
    /// verified on [`VerifiedSafeGpuKernel`]).
    pub shared_buffers: &'a [SharedBufferSpec],
}

impl<'a> WgslOpts<'a> {
    pub const fn new(entry_name: &'a str) -> Self {
        Self {
            entry_name,
            workgroup_size: [64, 1, 1],
            has_raytracing: false,
            writable_texture_mask: 0,
            shared_buffers: &[],
        }
    }

    /// Declares workgroup-shared memory buffers emitted at module scope (`var<workgroup>`).
    pub const fn with_shared_buffers(mut self, shared_buffers: &'a [SharedBufferSpec]) -> Self {
        self.shared_buffers = shared_buffers;
        self
    }

    pub const fn with_workgroup_size(mut self, x: u32, y: u32, z: u32) -> Self {
        self.workgroup_size = [x, y, z];
        self
    }

    /// Enables ray-tracing emission options (`false` by default).
    pub const fn with_raytracing(mut self, has_raytracing: bool) -> Self {
        self.has_raytracing = has_raytracing;
        self
    }

    /// Marks entry parameter index `param_index` (`Ty::TEX2D`) as a writable storage texture
    /// (`texture_storage_2d<rgba16float, write>`).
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

/// Appends a WGSL writable 2D storage texture binding declaration
/// (`@group(<group>) @binding(<binding>) var <name>: texture_storage_2d<rgba16float, write>;\n`)
/// into `out`.
pub fn emit_wgsl_texture2d_write_binding<'id, A: Allocator>(
    out: &mut UnmanagedString<'id>,
    group: u32,
    binding: u32,
    name: &str,
    alloc: &BrandedAlloc<'id, A>,
) {
    out.push_str(alloc, "@group(");
    push_u32(out, alloc, group);
    out.push_str(alloc, ") @binding(");
    push_u32(out, alloc, binding);
    out.push_str(alloc, ") var ");
    out.push_str(alloc, name);
    out.push_str(alloc, ": texture_storage_2d<rgba16float, write>;\n");
}

/// Emits a **verified safe** WGSL module from a Rule-74 [`VerifiedSafeGpuKernel`] proof token
/// (bounds clamping + loop fuel + uniformity verified once).
pub fn emit_wgsl<'id, A: Allocator>(
    kernel: &VerifiedSafeGpuKernel<'_, '_>,
    opts: WgslOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, EmitError> {
    let shared_buffers = resolve_safe_shared_buffers(kernel, opts.shared_buffers)?;
    emit_wgsl_inner(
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

/// Explicit alias for [`emit_wgsl`] emphasizing safe verified emission.
#[inline]
pub fn emit_wgsl_safe<'id, A: Allocator>(
    kernel: &VerifiedSafeGpuKernel<'_, '_>,
    opts: WgslOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, EmitError> {
    emit_wgsl(kernel, opts, alloc)
}

/// Emits an **unhardened** WGSL module without [`VerifiedSafeGpuKernel`] safety verification.
/// Requires an explicit [`UnsafeUncheckedGpuOptOut`] audit marker (Rule 73).
pub fn emit_wgsl_unchecked_opt_out<'id, A: Allocator>(
    func: Verified<'_>,
    opts: WgslOpts<'_>,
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
    emit_wgsl_inner(view, conv, &structured, None, None, opts.shared_buffers, opts, alloc)
}

fn emit_wgsl_inner<'id, 'c, A: Allocator>(
    view: View<'_>,
    conv: Conv,
    structured: &StructuredCfg<'c>,
    bounds: Option<&BoundsPlan<'c>>,
    fuel: Option<&LoopFuelPlan<'c>>,
    shared_buffers: &[SharedBufferSpec],
    opts: WgslOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<UnmanagedString<'id>, EmitError> {
    let sig = view.sig(SigId(view.head.sig));

    let mut used_builtins = [false; 9];
    let mut uses_subgroups = false;
    let mut uses_f16 = shared_buffers.iter().any(|s| s.elem_ty == SharedElemTy::F16);
    for i in 0..view.len() {
        let ty = Ty(view.tys[i]);
        if ty.elem() == Scalar::F16 {
            uses_f16 = true;
        }
        match view.op(i) {
            Op::GpuBuiltin => {
                let mut o = view.operands(i);
                let imm = o.imm() as usize;
                if imm < used_builtins.len() {
                    used_builtins[imm] = true;
                }
                if matches!(GpuBuiltinKind::from_word(imm as u32), Some(GpuBuiltinKind::SubgroupId | GpuBuiltinKind::SubgroupLane)) {
                    uses_subgroups = true;
                }
            }
            Op::SubgroupOp => uses_subgroups = true,
            Op::RayQuery => {
                return Err(EmitError::UnsupportedOp {
                    inst: i as u32,
                    op: Op::RayQuery,
                    target: "WGSL (no standard ray query)",
                });
            }
            _ => {}
        }
    }

    let ret_ty = match sig.rets.len() {
        0 => Ty::NONE,
        1 => Ty(sig.rets[0].ty),
        _ => return Err(EmitError::InvalidOperand { inst: 0, what: "multi-return GPU entry" }),
    };

    let mut out = LinearGuard::new(UnmanagedString::new(), |s: UnmanagedString<'id>| s.free(alloc));
    let mut scopes = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, WgslScope>| v.free(alloc));

    {
        let mut ctx = WgslCtx {
            view,
            cfg: structured,
            bounds,
            fuel,
            conv,
            ret_ty,
            out: &mut out,
            scopes: &mut scopes,
            next_scope_id: 1,
        };

        ctx.out.push_str(alloc, "// Generated by blaze-gpu-emit (WGSL)\n");
        if uses_f16 {
            ctx.out.push_str(alloc, "enable f16;\n");
        }
        if uses_subgroups {
            ctx.out.push_str(alloc, "enable subgroups;\n");
        }
        ctx.out.push(alloc, '\n');

        let entry_params = view.params(Block(0));
        let mut binding = 0u32;
        if conv != Conv::GpuDevice {
            for (p_idx, p_inst) in entry_params.clone().enumerate() {
                let p_ty = Ty(view.tys[p_inst]);
                if p_ty.is_ptr() {
                    match p_ty.addr_space() {
                        AddrSpace::Global | AddrSpace::Local | AddrSpace::Generic => {
                            ctx.out.push_str(alloc, "@group(0) @binding(");
                            push_u32(ctx.out, alloc, binding);
                            ctx.out.push_str(alloc, ") var<storage, read_write> v");
                            push_u32(ctx.out, alloc, p_inst as u32);
                            ctx.out.push_str(alloc, ": array<u32>;\n");
                            binding += 1;
                        }
                        AddrSpace::Constant | AddrSpace::Param => {
                            ctx.out.push_str(alloc, "@group(0) @binding(");
                            push_u32(ctx.out, alloc, binding);
                            ctx.out.push_str(alloc, ") var<uniform> v");
                            push_u32(ctx.out, alloc, p_inst as u32);
                            ctx.out.push_str(alloc, ": array<vec4<u32>, 16>;\n");
                            binding += 1;
                        }
                        AddrSpace::Shared => {
                            ctx.out.push_str(alloc, "var<workgroup> v");
                            push_u32(ctx.out, alloc, p_inst as u32);
                            ctx.out.push_str(alloc, ": array<u32, 256>;\n");
                        }
                    }
                } else if p_ty == Ty::TEX2D {
                    ctx.out.push_str(alloc, "@group(0) @binding(");
                    push_u32(ctx.out, alloc, binding);
                    ctx.out.push_str(alloc, ") var v");
                    push_u32(ctx.out, alloc, p_inst as u32);
                    if opts.is_writable_texture(p_idx as u32) {
                        ctx.out.push_str(alloc, ": texture_storage_2d<rgba16float, write>;\n");
                    } else {
                        ctx.out.push_str(alloc, ": texture_2d<f32>;\n");
                    }
                    binding += 1;
                } else if p_ty == Ty::SAMPLER {
                    ctx.out.push_str(alloc, "@group(0) @binding(");
                    push_u32(ctx.out, alloc, binding);
                    ctx.out.push_str(alloc, ") var v");
                    push_u32(ctx.out, alloc, p_inst as u32);
                    ctx.out.push_str(alloc, ": sampler;\n");
                    binding += 1;
                } else if p_ty == Ty::TLAS && opts.has_raytracing {
                    ctx.out.push_str(alloc, "@group(0) @binding(");
                    push_u32(ctx.out, alloc, binding);
                    ctx.out.push_str(alloc, ") var v");
                    push_u32(ctx.out, alloc, p_inst as u32);
                    ctx.out.push_str(alloc, ": acceleration_structure;\n");
                    binding += 1;
                }
            }
        }

        for (s_idx, slot) in view.slots.iter().enumerate() {
            if SlotKind::from_byte(slot.kind) == Some(SlotKind::WorkgroupShared) {
                let words = slot.size.div_ceil(4).max(1);
                ctx.out.push_str(alloc, "var<workgroup> ss");
                push_u32(ctx.out, alloc, s_idx as u32);
                ctx.out.push_str(alloc, ": array<u32, ");
                push_u32(ctx.out, alloc, words);
                ctx.out.push_str(alloc, ">;\n");
            }
        }
        for spec in shared_buffers {
            ctx.out.push_str(alloc, "var<workgroup> ");
            ctx.out.push_str(alloc, spec.name);
            ctx.out.push_str(alloc, ": array<");
            ctx.out.push_str(alloc, spec.elem_ty.wgsl_name());
            ctx.out.push_str(alloc, ", ");
            push_u32(ctx.out, alloc, spec.len);
            ctx.out.push_str(alloc, ">;\n");
        }
        ctx.out.push(alloc, '\n');

        match conv {
            Conv::GpuVertex => ctx.out.push_str(alloc, "@vertex\n"),
            Conv::GpuFragment => ctx.out.push_str(alloc, "@fragment\n"),
            Conv::GpuKernel => {
                ctx.out.push_str(alloc, "@compute @workgroup_size(");
                push_u32(ctx.out, alloc, opts.workgroup_size[0]);
                ctx.out.push_str(alloc, ", ");
                push_u32(ctx.out, alloc, opts.workgroup_size[1]);
                ctx.out.push_str(alloc, ", ");
                push_u32(ctx.out, alloc, opts.workgroup_size[2]);
                ctx.out.push_str(alloc, ")\n");
            }
            Conv::GpuDevice => {}
            _ => return Err(EmitError::UnsupportedConv(conv)),
        }

        ctx.out.push_str(alloc, "fn ");
        ctx.out.push_str(alloc, opts.entry_name);
        ctx.out.push(alloc, '(');
        let mut param_count = 0u32;
        let mut loc_idx = 0u32;
        for p_inst in entry_params.clone() {
            let p_ty = Ty(view.tys[p_inst]);
            if conv != Conv::GpuDevice && (p_ty.is_ptr() || p_ty.elem().is_handle()) {
                continue;
            }
            if param_count > 0 {
                ctx.out.push_str(alloc, ", ");
            }
            param_count += 1;
            if conv == Conv::GpuFragment || conv == Conv::GpuVertex {
                ctx.out.push_str(alloc, "@location(");
                push_u32(ctx.out, alloc, loc_idx);
                ctx.out.push_str(alloc, ") ");
                loc_idx += 1;
            }
            ctx.out.push(alloc, 'v');
            push_u32(ctx.out, alloc, p_inst as u32);
            ctx.out.push_str(alloc, ": ");
            ctx.write_ty(p_ty, alloc)?;
        }

        if conv != Conv::GpuDevice {
            const BUILTIN_PARAMS: [(usize, &str); 9] = [
                (GpuBuiltinKind::GlobalId as usize, "@builtin(global_invocation_id) _bz_gid: vec3<u32>"),
                (GpuBuiltinKind::LocalId as usize, "@builtin(local_invocation_id) _bz_lid: vec3<u32>"),
                (GpuBuiltinKind::WorkgroupId as usize, "@builtin(workgroup_id) _bz_wgid: vec3<u32>"),
                (GpuBuiltinKind::SubgroupId as usize, "@builtin(subgroup_invocation_id) _bz_sgid: u32"),
                (GpuBuiltinKind::SubgroupLane as usize, "@builtin(subgroup_invocation_id) _bz_sglane: u32"),
                (GpuBuiltinKind::VertexId as usize, "@builtin(vertex_index) _bz_vid: u32"),
                (GpuBuiltinKind::InstanceId as usize, "@builtin(instance_index) _bz_iid: u32"),
                (GpuBuiltinKind::FragCoord as usize, "@builtin(position) _bz_fragcoord: vec4<f32>"),
                (GpuBuiltinKind::FrontFacing as usize, "@builtin(front_facing) _bz_frontfacing: bool"),
            ];
            for (idx, decl) in BUILTIN_PARAMS {
                if used_builtins[idx] {
                    if param_count > 0 {
                        ctx.out.push_str(alloc, ", ");
                    }
                    param_count += 1;
                    ctx.out.push_str(alloc, decl);
                }
            }
        }
        ctx.out.push(alloc, ')');

        if ret_ty != Ty::NONE {
            ctx.out.push_str(alloc, " -> ");
            match conv {
                Conv::GpuVertex => {
                    if ret_ty == Ty::vector(Scalar::F32, 4).unwrap() {
                        ctx.out.push_str(alloc, "@builtin(position) ");
                    } else {
                        ctx.out.push_str(alloc, "@location(0) ");
                    }
                }
                Conv::GpuFragment => ctx.out.push_str(alloc, "@location(0) "),
                _ => {}
            }
            ctx.write_ty(ret_ty, alloc)?;
        }
        ctx.out.push_str(alloc, " {\n");

        for (s_idx, slot) in view.slots.iter().enumerate() {
            if SlotKind::from_byte(slot.kind) != Some(SlotKind::WorkgroupShared) {
                let words = slot.size.div_ceil(4).max(1);
                ctx.out.push_str(alloc, "  var ss");
                push_u32(ctx.out, alloc, s_idx as u32);
                ctx.out.push_str(alloc, ": array<u32, ");
                push_u32(ctx.out, alloc, words);
                ctx.out.push_str(alloc, ">;\n");
            }
        }

        if structured.uses_multilevel_dispatch {
            ctx.out.push_str(alloc, "  var _bz_br: u32 = 0u;\n");
        }

        // 1-register thread-local GPU loop fuel (emitted ONLY if at least one loop needs fuel!).
        if let Some(fplan) = fuel
            && fplan.needs_fuel_counter()
        {
            ctx.out.push_str(alloc, "  var _bz_gpu_fuel: u32 = ");
            push_u32(ctx.out, alloc, fplan.initial_fuel);
            ctx.out.push_str(alloc, "u;\n");
        }

        for inst in 0..view.len() {
            if entry_params.contains(&inst) {
                continue;
            }
            let ty = Ty(view.tys[inst]);
            if ty == Ty::NONE || ty.is_ptr() || ty.elem().is_handle() {
                continue;
            }
            ctx.out.push_str(alloc, "  var v");
            push_u32(ctx.out, alloc, inst as u32);
            ctx.out.push_str(alloc, ": ");
            ctx.write_ty(ty, alloc)?;
            ctx.out.push_str(alloc, ";\n");
        }

        ctx.emit_stmt(structured.root, 1, alloc)?;
        ctx.out.push_str(alloc, "}\n");
    }

    Ok(LinearGuard::dismiss(out))
}

#[derive(Clone, Copy, Debug)]
struct WgslScope {
    id: u32,
}

struct WgslCtx<'a, 'v, 'id, 'c> {
    view: View<'v>,
    cfg: &'a StructuredCfg<'c>,
    bounds: Option<&'a BoundsPlan<'c>>,
    fuel: Option<&'a LoopFuelPlan<'c>>,
    conv: Conv,
    ret_ty: Ty,
    out: &'a mut UnmanagedString<'id>,
    scopes: &'a mut UnmanagedVec<'id, WgslScope>,
    next_scope_id: u32,
}

impl<'a, 'v, 'id, 'c> WgslCtx<'a, 'v, 'id, 'c> {
    fn fresh_scope_id(&mut self) -> u32 {
        let id = self.next_scope_id;
        self.next_scope_id = id.wrapping_add(1);
        id
    }

    fn write_scalar<A: Allocator>(&mut self, s: Scalar, alloc: &BrandedAlloc<'id, A>) -> Result<(), EmitError> {
        let name = match s {
            Scalar::I1 => "bool",
            Scalar::I8 | Scalar::I16 | Scalar::I32 => "i32",
            Scalar::F16 => "f16",
            Scalar::F32 => "f32",
            Scalar::I64 => "u32",
            _ => return Err(EmitError::UnsupportedType { ty: Ty::scalar(s), target: TARGET }),
        };
        self.out.push_str(alloc, name);
        Ok(())
    }

    fn write_ty<A: Allocator>(&mut self, ty: Ty, alloc: &BrandedAlloc<'id, A>) -> Result<(), EmitError> {
        match ty.form() {
            Form::Scalar => self.write_scalar(ty.elem(), alloc),
            Form::Vector => {
                let lanes = ty.lanes();
                if lanes != 2 && lanes != 4 {
                    return Err(EmitError::UnsupportedType { ty, target: TARGET });
                }
                self.out.push_str(alloc, "vec");
                push_u32(self.out, alloc, lanes);
                self.out.push(alloc, '<');
                self.write_scalar(ty.elem(), alloc)?;
                self.out.push(alloc, '>');
                Ok(())
            }
            _ => Err(EmitError::UnsupportedType { ty, target: TARGET }),
        }
    }

    fn resolve_ptr_root(&self, mut val: blaze_lir::Value) -> Option<(bool, u32)> {
        for _ in 0..64 {
            let idx = val.index();
            if idx >= self.view.len() {
                return None;
            }
            match self.view.op(idx) {
                Op::SlotAddr => {
                    let mut o = self.view.operands(idx);
                    return Some((true, o.slot().0));
                }
                Op::Param => return Some((false, val.0)),
                Op::AddrSpaceCast | Op::PtrAdd | Op::Freeze => {
                    let mut o = self.view.operands(idx);
                    val = o.value();
                }
                _ => return None,
            }
        }
        None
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
            if !self.view.ty(m.param).is_ptr() {
                push_indent(self.out, alloc, indent);
                self.out.push(alloc, 'v');
                push_u32(self.out, alloc, m.param.0);
                self.out.push_str(alloc, " = v");
                push_u32(self.out, alloc, m.arg.0);
                self.out.push_str(alloc, ";\n");
            }
            return Ok(());
        }
        push_indent(self.out, alloc, indent);
        self.out.push_str(alloc, "{\n");
        for (idx, m) in moves.iter().enumerate() {
            if self.view.ty(m.param).is_ptr() {
                continue;
            }
            push_indent(self.out, alloc, indent + 1);
            self.out.push_str(alloc, "let _p");
            push_u32(self.out, alloc, idx as u32);
            self.out.push_str(alloc, " = v");
            push_u32(self.out, alloc, m.arg.0);
            self.out.push_str(alloc, ";\n");
        }
        for (idx, m) in moves.iter().enumerate() {
            if self.view.ty(m.param).is_ptr() {
                continue;
            }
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

    fn write_zero_init<A: Allocator>(&mut self, ty: Ty, alloc: &BrandedAlloc<'id, A>) -> Result<(), EmitError> {
        match ty.form() {
            Form::Scalar => match ty.elem() {
                Scalar::I1 => self.out.push_str(alloc, "false"),
                Scalar::I8 | Scalar::I16 | Scalar::I32 => self.out.push_str(alloc, "0i"),
                Scalar::I64 => self.out.push_str(alloc, "0u"),
                Scalar::F16 => self.out.push_str(alloc, "0.0h"),
                Scalar::F32 => self.out.push_str(alloc, "0.0f"),
                _ => return Err(EmitError::UnsupportedType { ty, target: TARGET }),
            },
            Form::Vector => {
                self.write_ty(ty, alloc)?;
                self.out.push_str(alloc, "()");
            }
            _ => return Err(EmitError::UnsupportedType { ty, target: TARGET }),
        }
        Ok(())
    }

    fn emit_early_return<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) -> Result<(), EmitError> {
        if self.ret_ty == Ty::NONE {
            self.out.push_str(alloc, "return;");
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
                self.scopes.push(alloc, WgslScope { id: scope_id });
                push_indent(self.out, alloc, indent);
                self.out.push_str(alloc, "loop {\n");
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
                self.scopes.push(alloc, WgslScope { id: scope_id });
                push_indent(self.out, alloc, indent);
                self.out.push_str(alloc, "loop {\n");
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
                    push_indent(self.out, alloc, indent);
                    self.out.push_str(alloc, "switch (u32(v");
                    push_u32(self.out, alloc, scrutinee.0);
                    self.out.push_str(alloc, ")) {\n");
                    for arm in arm_list {
                        push_indent(self.out, alloc, indent + 1);
                        self.out.push_str(alloc, "case ");
                        push_u32(self.out, alloc, arm.value as u32);
                        self.out.push_str(alloc, "u: {\n");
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
                } else {
                    self.out.push_str(alloc, "return v");
                    push_u32(self.out, alloc, rets[0].0);
                    self.out.push_str(alloc, ";\n");
                }
            }
            Stmt::Discard => {
                push_indent(self.out, alloc, indent);
                self.out.push_str(alloc, "discard;\n");
            }
            Stmt::Trap(_) | Stmt::Unreachable => {
                push_indent(self.out, alloc, indent);
                self.emit_early_return(alloc)?;
                self.out.push(alloc, '\n');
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
            Op::Param
            | Op::SlotLive
            | Op::SlotDead
            | Op::Assume
            | Op::SlotAddr
            | Op::AddrSpaceCast
            | Op::PtrAdd
            | Op::Null
            | Op::Uninit => {}
            Op::Iconst => {
                let raw = o.imm();
                self.emit_lhs(indent, id, alloc);
                match ty.elem() {
                    Scalar::I1 => self.out.push_str(alloc, if (raw & 1) != 0 { "true" } else { "false" }),
                    Scalar::I64 => {
                        push_u32(self.out, alloc, raw);
                        self.out.push(alloc, 'u');
                    }
                    _ => {
                        push_i64(self.out, alloc, i64::from(raw as i32));
                        self.out.push(alloc, 'i');
                    }
                }
                self.out.push_str(alloc, ";\n");
            }
            Op::Fconst => {
                let bits = o.imm();
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, "bitcast<f32>(");
                push_hex_u32(self.out, alloc, bits);
                self.out.push_str(alloc, "u);\n");
            }
            Op::Add | Op::Sub | Op::Mul | Op::Sdiv | Op::Srem | Op::And | Op::Or | Op::Xor
            | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv => {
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
                    _ => unreachable!(),
                };
                self.emit_lhs(indent, id, alloc);
                self.out.push(alloc, 'v');
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, sym);
                push_u32(self.out, alloc, b.0);
                self.out.push_str(alloc, ";\n");
            }
            Op::Udiv | Op::Urem => {
                let (a, b) = (o.value(), o.value());
                let sym = if op == Op::Udiv { " / " } else { " % " };
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, "bitcast<i32>(bitcast<u32>(v");
                push_u32(self.out, alloc, a.0);
                self.out.push(alloc, ')');
                self.out.push_str(alloc, sym);
                self.out.push_str(alloc, "bitcast<u32>(v");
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
            Op::Shl | Op::Ashr => {
                let (a, b) = (o.value(), o.value());
                self.emit_lhs(indent, id, alloc);
                self.out.push(alloc, 'v');
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, if op == Op::Shl { " << bitcast<u32>(v" } else { " >> bitcast<u32>(v" });
                push_u32(self.out, alloc, b.0);
                self.out.push_str(alloc, ");\n");
            }
            Op::Lshr => {
                let (a, b) = (o.value(), o.value());
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, "bitcast<i32>(bitcast<u32>(v");
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, ") >> bitcast<u32>(v");
                push_u32(self.out, alloc, b.0);
                self.out.push_str(alloc, "));\n");
            }
            Op::Smin | Op::Smax | Op::Umin | Op::Umax | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum => {
                let (a, b) = (o.value(), o.value());
                let fn_name = match op {
                    Op::Smin | Op::Umin | Op::FminNum | Op::Fminimum => "min(v",
                    _ => "max(v",
                };
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, fn_name);
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, ", v");
                push_u32(self.out, alloc, b.0);
                self.out.push_str(alloc, ");\n");
            }
            Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround => {
                let a = o.value();
                let fn_name = match op {
                    Op::Fabs => "abs(v",
                    Op::Sqrt => "sqrt(v",
                    Op::Floor => "floor(v",
                    Op::Ceil => "ceil(v",
                    Op::Ftrunc => "trunc(v",
                    Op::Nearest | Op::Fround => "round(v",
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
                if unsigned {
                    self.out.push_str(alloc, "(bitcast<u32>(v");
                    push_u32(self.out, alloc, a.0);
                    self.out.push(alloc, ')');
                    self.out.push_str(alloc, sym);
                    self.out.push_str(alloc, "bitcast<u32>(v");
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
                    _ => {
                        let sym = match cond {
                            FloatCond::Oeq | FloatCond::Ueq | FloatCond::Ord => " == v",
                            FloatCond::One | FloatCond::Une | FloatCond::Uno => " != v",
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
            Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::SitoFp | Op::UitoFp
            | Op::FptoSi | Op::FptoUi | Op::Splat => {
                let a = o.value();
                self.emit_lhs(indent, id, alloc);
                self.write_ty(ty, alloc)?;
                self.out.push_str(alloc, "(v");
                push_u32(self.out, alloc, a.0);
                self.out.push_str(alloc, ");\n");
            }
            Op::Bitcast => {
                let a = o.value();
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, "bitcast<");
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
            Op::Load => {
                let (ptr, offset) = (o.value(), o.offset());
                if let Some(bplan) = self.bounds
                    && let Some(plan) = bplan.access(inst)
                {
                    self.emit_safe_load(indent, id, ty, plan, bplan, alloc)?;
                } else {
                    let word_idx = (offset.max(0) as u32) / 4;
                    let (is_slot, root) = self.resolve_ptr_root(ptr).unwrap_or((false, ptr.0));
                    self.emit_lhs(indent, id, alloc);
                    self.out.push_str(alloc, "bitcast<");
                    self.write_ty(ty, alloc)?;
                    self.out.push_str(alloc, ">(");
                    self.out.push_str(alloc, if is_slot { "ss" } else { "v" });
                    push_u32(self.out, alloc, root);
                    self.out.push(alloc, '[');
                    push_u32(self.out, alloc, word_idx);
                    self.out.push_str(alloc, "]);\n");
                }
            }
            Op::Store => {
                let (val, ptr, offset) = (o.value(), o.value(), o.offset());
                if let Some(bplan) = self.bounds
                    && let Some(plan) = bplan.access(inst)
                {
                    self.emit_safe_store(indent, val, plan, bplan, alloc)?;
                } else {
                    let word_idx = (offset.max(0) as u32) / 4;
                    let (is_slot, root) = self.resolve_ptr_root(ptr).unwrap_or((false, ptr.0));
                    push_indent(self.out, alloc, indent);
                    self.out.push_str(alloc, if is_slot { "ss" } else { "v" });
                    push_u32(self.out, alloc, root);
                    self.out.push(alloc, '[');
                    push_u32(self.out, alloc, word_idx);
                    self.out.push_str(alloc, "] = bitcast<u32>(v");
                    push_u32(self.out, alloc, val.0);
                    self.out.push_str(alloc, ");\n");
                }
            }
            Op::Extract => {
                let (vec, lane) = (o.value(), o.imm());
                self.emit_lhs(indent, id, alloc);
                self.out.push(alloc, 'v');
                push_u32(self.out, alloc, vec.0);
                self.out.push(alloc, '[');
                push_u32(self.out, alloc, lane);
                self.out.push_str(alloc, "u];\n");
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
                self.out.push_str(alloc, "u] = v");
                push_u32(self.out, alloc, val.0);
                self.out.push_str(alloc, ";\n");
            }
            Op::GpuBarrier => {
                let bits = o.imm();
                push_indent(self.out, alloc, indent);
                if (bits & gpu_barrier::SCOPE_WORKGROUP) != 0 {
                    self.out.push_str(alloc, "workgroupBarrier();\n");
                    if (bits & gpu_barrier::MEM_GLOBAL) != 0 {
                        push_indent(self.out, alloc, indent);
                        self.out.push_str(alloc, "storageBarrier();\n");
                    }
                } else {
                    self.out.push_str(alloc, "subgroupBarrier();\n");
                }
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
                        self.out.push_str(alloc, "subgroupBallot(v");
                        push_u32(self.out, alloc, p.0);
                        self.out.push_str(alloc, ").x;\n");
                    }
                    SubgroupKind::Shuffle => {
                        let x = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "shuffle val" })?;
                        let lane = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "shuffle lane" })?;
                        self.out.push_str(alloc, "subgroupShuffle(v");
                        push_u32(self.out, alloc, x.0);
                        self.out.push_str(alloc, ", u32(v");
                        push_u32(self.out, alloc, lane.0);
                        self.out.push_str(alloc, "));\n");
                    }
                    SubgroupKind::ShuffleXor => {
                        let x = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "shuffle_xor val" })?;
                        let mask = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "shuffle_xor mask" })?;
                        self.out.push_str(alloc, "subgroupShuffleXor(v");
                        push_u32(self.out, alloc, x.0);
                        self.out.push_str(alloc, ", u32(v");
                        push_u32(self.out, alloc, mask.0);
                        self.out.push_str(alloc, "));\n");
                    }
                    SubgroupKind::ReduceAdd => {
                        let x = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "reduce_add val" })?;
                        self.out.push_str(alloc, "subgroupAdd(v");
                        push_u32(self.out, alloc, x.0);
                        self.out.push_str(alloc, ");\n");
                    }
                    SubgroupKind::ReduceMin => {
                        let x = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "reduce_min val" })?;
                        self.out.push_str(alloc, "subgroupMin(v");
                        push_u32(self.out, alloc, x.0);
                        self.out.push_str(alloc, ");\n");
                    }
                    SubgroupKind::ReduceMax => {
                        let x = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "reduce_max val" })?;
                        self.out.push_str(alloc, "subgroupMax(v");
                        push_u32(self.out, alloc, x.0);
                        self.out.push_str(alloc, ");\n");
                    }
                    SubgroupKind::PrefixAdd => {
                        let x = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "prefix_add val" })?;
                        self.out.push_str(alloc, "subgroupInclusiveAdd(v");
                        push_u32(self.out, alloc, x.0);
                        self.out.push_str(alloc, ");\n");
                    }
                    SubgroupKind::BroadcastFirst => {
                        let x = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "broadcast_first val" })?;
                        self.out.push_str(alloc, "subgroupBroadcastFirst(v");
                        push_u32(self.out, alloc, x.0);
                        self.out.push_str(alloc, ");\n");
                    }
                    SubgroupKind::Elect => self.out.push_str(alloc, "subgroupElect();\n"),
                }
            }
            Op::GpuBuiltin => {
                let raw = o.imm();
                let kind = GpuBuiltinKind::from_word(raw)
                    .ok_or(EmitError::InvalidOperand { inst: id, what: "unknown GpuBuiltinKind" })?;
                if self.conv == Conv::GpuDevice {
                    return Err(EmitError::UnsupportedOp { inst: id, op, target: "WGSL device helper" });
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
                            self.out.push_str(alloc, "vec4<i32>(i32(");
                            self.out.push_str(alloc, src);
                            self.out.push_str(alloc, ".x), i32(");
                            self.out.push_str(alloc, src);
                            self.out.push_str(alloc, ".y), i32(");
                            self.out.push_str(alloc, src);
                            self.out.push_str(alloc, ".z), 0i);\n");
                        } else if ty.form() == Form::Vector && ty.lanes() == 2 {
                            self.out.push_str(alloc, "vec2<i32>(i32(");
                            self.out.push_str(alloc, src);
                            self.out.push_str(alloc, ".x), i32(");
                            self.out.push_str(alloc, src);
                            self.out.push_str(alloc, ".y));\n");
                        } else {
                            self.out.push_str(alloc, "i32(");
                            self.out.push_str(alloc, src);
                            self.out.push_str(alloc, ".x);\n");
                        }
                    }
                    GpuBuiltinKind::SubgroupId => self.out.push_str(alloc, "i32(_bz_sgid);\n"),
                    GpuBuiltinKind::SubgroupLane => self.out.push_str(alloc, "i32(_bz_sglane);\n"),
                    GpuBuiltinKind::VertexId => self.out.push_str(alloc, "i32(_bz_vid);\n"),
                    GpuBuiltinKind::InstanceId => self.out.push_str(alloc, "i32(_bz_iid);\n"),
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
                    GpuDerivKind::Dpdx => "dpdx(v",
                    GpuDerivKind::Dpdy => "dpdy(v",
                    GpuDerivKind::Fwidth => "fwidth(v",
                    GpuDerivKind::DpdxFine => "dpdxFine(v",
                    GpuDerivKind::DpdyFine => "dpdyFine(v",
                    GpuDerivKind::FwidthFine => "fwidthFine(v",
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
                match kind {
                    TexSampleKind::Implicit => {
                        self.out.push_str(alloc, "textureSample(v");
                        push_u32(self.out, alloc, tex.0);
                        self.out.push_str(alloc, ", v");
                        push_u32(self.out, alloc, samp.0);
                        self.out.push_str(alloc, ", v");
                        push_u32(self.out, alloc, uv.0);
                        self.out.push_str(alloc, ");\n");
                    }
                    TexSampleKind::Lod => {
                        let lod = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "tex_sample lod" })?;
                        self.out.push_str(alloc, "textureSampleLevel(v");
                        push_u32(self.out, alloc, tex.0);
                        self.out.push_str(alloc, ", v");
                        push_u32(self.out, alloc, samp.0);
                        self.out.push_str(alloc, ", v");
                        push_u32(self.out, alloc, uv.0);
                        self.out.push_str(alloc, ", v");
                        push_u32(self.out, alloc, lod.0);
                        self.out.push_str(alloc, ");\n");
                    }
                    TexSampleKind::Grad => {
                        let dx = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "tex_sample ddx" })?;
                        let dy = it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "tex_sample ddy" })?;
                        self.out.push_str(alloc, "textureSampleGrad(v");
                        push_u32(self.out, alloc, tex.0);
                        self.out.push_str(alloc, ", v");
                        push_u32(self.out, alloc, samp.0);
                        self.out.push_str(alloc, ", v");
                        push_u32(self.out, alloc, uv.0);
                        self.out.push_str(alloc, ", v");
                        push_u32(self.out, alloc, dx.0);
                        self.out.push_str(alloc, ", v");
                        push_u32(self.out, alloc, dy.0);
                        self.out.push_str(alloc, ");\n");
                    }
                    TexSampleKind::Load => {
                        self.out.push_str(alloc, "textureLoad(v");
                        push_u32(self.out, alloc, tex.0);
                        self.out.push_str(alloc, ", v");
                        push_u32(self.out, alloc, uv.0);
                        self.out.push_str(alloc, ", 0i);\n");
                    }
                }
            }
            other => {
                return Err(EmitError::UnsupportedOp { inst: id, op: other, target: TARGET });
            }
        }
        Ok(())
    }

    fn write_wgsl_word_index<A: Allocator>(
        &mut self,
        plan: MemAccessPlan,
        bplan: &BoundsPlan<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) {
        let dyn_offs = bplan.dyn_offsets(plan.dyn_offsets);
        if dyn_offs.is_empty() {
            let word_idx = (plan.const_byte_offset.max(0) as u32) / 4;
            push_u32(self.out, alloc, word_idx);
            self.out.push(alloc, 'u');
            return;
        }
        self.out.push(alloc, '(');
        if dyn_offs.len() > 1 || plan.const_byte_offset != 0 {
            self.out.push(alloc, '(');
        }
        for (i, &dv) in dyn_offs.iter().enumerate() {
            if i > 0 {
                self.out.push_str(alloc, " + ");
            }
            if self.view.ty(dv).elem() == Scalar::I64 {
                self.out.push(alloc, 'v');
                push_u32(self.out, alloc, dv.0);
            } else {
                self.out.push_str(alloc, "bitcast<u32>(v");
                push_u32(self.out, alloc, dv.0);
                self.out.push(alloc, ')');
            }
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
        if dyn_offs.len() > 1 || plan.const_byte_offset != 0 {
            self.out.push(alloc, ')');
        }
        self.out.push_str(alloc, " >> 2u)");
    }

    fn wgsl_static_max_word(root: PtrRoot, len_bytes: Option<u32>) -> Option<u32> {
        match root {
            PtrRoot::Slot { size_bytes, .. } => Some(size_bytes.div_ceil(4).max(1) - 1),
            PtrRoot::Param { space: AddrSpace::Constant | AddrSpace::Param, .. } => Some(15),
            PtrRoot::Param { space: AddrSpace::Shared, .. } => Some(255),
            PtrRoot::Param { .. } => len_bytes.map(|b| (b / 4).max(1) - 1),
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
        let (is_slot, root_id) = match plan.root {
            PtrRoot::Slot { slot, .. } => (true, slot),
            PtrRoot::Param { inst, .. } => (false, inst),
        };
        match plan.action {
            BoundsAction::ProvenInBounds => {
                // 0% clamping overhead: statically proven in-bounds!
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, "bitcast<");
                self.write_ty(ty, alloc)?;
                self.out.push_str(alloc, ">(");
                self.out.push_str(alloc, if is_slot { "ss" } else { "v" });
                push_u32(self.out, alloc, root_id);
                self.out.push(alloc, '[');
                self.write_wgsl_word_index(plan, bplan, alloc);
                self.out.push_str(alloc, "]);\n");
            }
            BoundsAction::ClampStatic { len_bytes } => {
                let max_word = Self::wgsl_static_max_word(plan.root, Some(len_bytes)).unwrap_or(0);
                self.emit_lhs(indent, id, alloc);
                self.out.push_str(alloc, "bitcast<");
                self.write_ty(ty, alloc)?;
                self.out.push_str(alloc, ">(");
                self.out.push_str(alloc, if is_slot { "ss" } else { "v" });
                push_u32(self.out, alloc, root_id);
                self.out.push_str(alloc, "[min(");
                self.write_wgsl_word_index(plan, bplan, alloc);
                self.out.push_str(alloc, ", ");
                push_u32(self.out, alloc, max_word);
                self.out.push_str(alloc, "u)]);\n");
            }
            BoundsAction::ClampDynamic => {
                if let Some(max_word) = Self::wgsl_static_max_word(plan.root, None) {
                    // Fixed-length WGSL uniform / workgroup array: branchless static clamp!
                    self.emit_lhs(indent, id, alloc);
                    self.out.push_str(alloc, "bitcast<");
                    self.write_ty(ty, alloc)?;
                    self.out.push_str(alloc, ">(");
                    self.out.push_str(alloc, if is_slot { "ss" } else { "v" });
                    push_u32(self.out, alloc, root_id);
                    self.out.push_str(alloc, "[min(");
                    self.write_wgsl_word_index(plan, bplan, alloc);
                    self.out.push_str(alloc, ", ");
                    push_u32(self.out, alloc, max_word);
                    self.out.push_str(alloc, "u)]);\n");
                } else {
                    // Runtime-sized storage buffer: `arrayLength(&v{root})` + empty-buffer safe guard!
                    push_indent(self.out, alloc, indent);
                    self.out.push_str(alloc, "{\n");
                    push_indent(self.out, alloc, indent + 1);
                    self.out.push_str(alloc, "let _bz_len = arrayLength(&v");
                    push_u32(self.out, alloc, root_id);
                    self.out.push_str(alloc, ");\n");
                    push_indent(self.out, alloc, indent + 1);
                    self.out.push_str(alloc, "if (_bz_len > 0u) {\n");
                    self.emit_lhs(indent + 2, id, alloc);
                    self.out.push_str(alloc, "bitcast<");
                    self.write_ty(ty, alloc)?;
                    self.out.push_str(alloc, ">(v");
                    push_u32(self.out, alloc, root_id);
                    self.out.push_str(alloc, "[min(");
                    self.write_wgsl_word_index(plan, bplan, alloc);
                    self.out.push_str(alloc, ", max(_bz_len, 1u) - 1u)]);\n");
                    push_indent(self.out, alloc, indent + 1);
                    self.out.push_str(alloc, "} else {\n");
                    self.emit_lhs(indent + 2, id, alloc);
                    self.write_zero_init(ty, alloc)?;
                    self.out.push_str(alloc, ";\n");
                    push_indent(self.out, alloc, indent + 1);
                    self.out.push_str(alloc, "}\n");
                    push_indent(self.out, alloc, indent);
                    self.out.push_str(alloc, "}\n");
                }
            }
        }
        Ok(())
    }

    fn emit_safe_store<A: Allocator>(
        &mut self,
        indent: u32,
        val: blaze_lir::Value,
        plan: MemAccessPlan,
        bplan: &BoundsPlan<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), EmitError> {
        let (is_slot, root_id) = match plan.root {
            PtrRoot::Slot { slot, .. } => (true, slot),
            PtrRoot::Param { inst, .. } => (false, inst),
        };
        match plan.action {
            BoundsAction::ProvenInBounds => {
                push_indent(self.out, alloc, indent);
                self.out.push_str(alloc, if is_slot { "ss" } else { "v" });
                push_u32(self.out, alloc, root_id);
                self.out.push(alloc, '[');
                self.write_wgsl_word_index(plan, bplan, alloc);
                self.out.push_str(alloc, "] = bitcast<u32>(v");
                push_u32(self.out, alloc, val.0);
                self.out.push_str(alloc, ");\n");
            }
            BoundsAction::ClampStatic { len_bytes } => {
                let max_word = Self::wgsl_static_max_word(plan.root, Some(len_bytes)).unwrap_or(0);
                push_indent(self.out, alloc, indent);
                self.out.push_str(alloc, if is_slot { "ss" } else { "v" });
                push_u32(self.out, alloc, root_id);
                self.out.push_str(alloc, "[min(");
                self.write_wgsl_word_index(plan, bplan, alloc);
                self.out.push_str(alloc, ", ");
                push_u32(self.out, alloc, max_word);
                self.out.push_str(alloc, "u)] = bitcast<u32>(v");
                push_u32(self.out, alloc, val.0);
                self.out.push_str(alloc, ");\n");
            }
            BoundsAction::ClampDynamic => {
                if let Some(max_word) = Self::wgsl_static_max_word(plan.root, None) {
                    push_indent(self.out, alloc, indent);
                    self.out.push_str(alloc, if is_slot { "ss" } else { "v" });
                    push_u32(self.out, alloc, root_id);
                    self.out.push_str(alloc, "[min(");
                    self.write_wgsl_word_index(plan, bplan, alloc);
                    self.out.push_str(alloc, ", ");
                    push_u32(self.out, alloc, max_word);
                    self.out.push_str(alloc, "u)] = bitcast<u32>(v");
                    push_u32(self.out, alloc, val.0);
                    self.out.push_str(alloc, ");\n");
                } else {
                    push_indent(self.out, alloc, indent);
                    self.out.push_str(alloc, "{\n");
                    push_indent(self.out, alloc, indent + 1);
                    self.out.push_str(alloc, "let _bz_len = arrayLength(&v");
                    push_u32(self.out, alloc, root_id);
                    self.out.push_str(alloc, ");\n");
                    push_indent(self.out, alloc, indent + 1);
                    self.out.push_str(alloc, "if (_bz_len > 0u) {\n");
                    push_indent(self.out, alloc, indent + 2);
                    self.out.push(alloc, 'v');
                    push_u32(self.out, alloc, root_id);
                    self.out.push_str(alloc, "[min(");
                    self.write_wgsl_word_index(plan, bplan, alloc);
                    self.out.push_str(alloc, ", max(_bz_len, 1u) - 1u)] = bitcast<u32>(v");
                    push_u32(self.out, alloc, val.0);
                    self.out.push_str(alloc, ");\n");
                    push_indent(self.out, alloc, indent + 1);
                    self.out.push_str(alloc, "}\n");
                    push_indent(self.out, alloc, indent);
                    self.out.push_str(alloc, "}\n");
                }
            }
        }
        Ok(())
    }
}
