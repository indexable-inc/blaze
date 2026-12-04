//! Direct **SPIR-V 1.6 binary** emitter and built-in structural validator over
//! [`blaze_lir::Verified`] LIR.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, zero stored allocators:
//! emits 32-bit SPIR-V words directly into a branded [`UnmanagedVec<'id, u32>`] (wrapped in
//! [`SpirvModule<'id>`] with [`DropWith`]).
//!
//! Includes [`validate_spirv`], a self-contained structural SPIR-V 1.6 verifier checking:
//! - Header magic (`0x07230203`), version (`1.6`), reserved word, and ID bound.
//! - Instruction word framing (no truncated or zero-length instructions).
//! - Unique SSA result-ID definitions and strict `1 <= id < bound` bounds on all ID operands.
//! - Logical section ordering (capabilities -> memory model -> entry points -> execution modes ->
//!   decorations -> types/globals -> functions).
//! - Function block framing (`OpLabel` .. terminator), entry-block `OpVariable` placement, and
//!   structured merge annotations (`OpSelectionMerge` / `OpLoopMerge`) targeting valid labels.
//! - Full SSA dominance across each function's CFG.

use core::alloc::Allocator;
use core::fmt;

use blaze_lir::{
    AddrSpace, Block, FloatCond, GpuBuiltinKind, GpuDerivKind, IntCond, Op, RayQueryKind, Scalar,
    SubgroupKind, TexSampleKind, Ty, Verified, View,
    func::{Conv, SigId, SlotKind},
    gpu_barrier,
    ty::Form,
};
use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec};

use crate::{
    bounds::{BoundsAction, BoundsPlan, MemAccessPlan, PtrRoot},
    error::EmitError,
    gpu_fuel::LoopFuelPlan,
    safe_kernel::{
        SharedBufferSpec, SharedElemTy, UnsafeUncheckedGpuOptOut, VerifiedSafeGpuKernel,
        resolve_safe_shared_buffers,
    },
    structurize::{Stmt, StmtId, StructuredCfg, structurize},
};

const TARGET: &str = "SPIR-V 1.6";

/// SPIR-V binary magic number (`0x07230203`).
pub const SPIRV_MAGIC: u32 = 0x0723_0203;
/// SPIR-V 1.6 version word (`(1 << 16) | (6 << 8)`).
pub const SPIRV_VERSION_1_6: u32 = 0x0001_0600;
/// Blaze SPIR-V generator identifier.
pub const BLAZE_GENERATOR_ID: u32 = 0x0042_5A00;

// ---- SPIR-V 1.6 Opcode constants ----
const OP_EXT_INST_IMPORT: u16 = 11;
const OP_EXT_INST: u16 = 12;
const OP_MEMORY_MODEL: u16 = 14;
const OP_ENTRY_POINT: u16 = 15;
const OP_EXECUTION_MODE: u16 = 16;
const OP_CAPABILITY: u16 = 17;
const OP_EXTENSION: u16 = 10;
const OP_TYPE_VOID: u16 = 19;
const OP_TYPE_BOOL: u16 = 20;
const OP_TYPE_INT: u16 = 21;
const OP_TYPE_FLOAT: u16 = 22;
const OP_TYPE_VECTOR: u16 = 23;
const OP_TYPE_IMAGE: u16 = 25;
const OP_TYPE_SAMPLER: u16 = 26;
const OP_TYPE_SAMPLED_IMAGE: u16 = 27;
const OP_TYPE_ARRAY: u16 = 28;
const OP_TYPE_RUNTIME_ARRAY: u16 = 29;
const OP_TYPE_STRUCT: u16 = 30;
const OP_TYPE_POINTER: u16 = 32;
const OP_TYPE_FUNCTION: u16 = 33;
const OP_CONSTANT_TRUE: u16 = 41;
const OP_CONSTANT_FALSE: u16 = 42;
const OP_CONSTANT: u16 = 43;
const OP_CONSTANT_COMPOSITE: u16 = 44;
const OP_CONSTANT_NULL: u16 = 46;
const OP_FUNCTION: u16 = 54;
const OP_FUNCTION_PARAMETER: u16 = 55;
const OP_FUNCTION_END: u16 = 56;
const OP_VARIABLE: u16 = 59;
const OP_LOAD: u16 = 61;
const OP_STORE: u16 = 62;
const OP_ACCESS_CHAIN: u16 = 65;
const OP_DECORATE: u16 = 71;
const OP_MEMBER_DECORATE: u16 = 72;
const OP_COMPOSITE_CONSTRUCT: u16 = 80;
const OP_COMPOSITE_EXTRACT: u16 = 81;
const OP_COMPOSITE_INSERT: u16 = 82;
const OP_SAMPLED_IMAGE: u16 = 86;
const OP_IMAGE_SAMPLE_IMPLICIT_LOD: u16 = 87;
const OP_IMAGE_SAMPLE_EXPLICIT_LOD: u16 = 88;
const OP_IMAGE_FETCH: u16 = 95;
const OP_CONVERT_F_TO_U: u16 = 109;
const OP_CONVERT_F_TO_S: u16 = 110;
const OP_CONVERT_S_TO_F: u16 = 111;
const OP_CONVERT_U_TO_F: u16 = 112;
const OP_U_CONVERT: u16 = 113;
const OP_S_CONVERT: u16 = 114;
const OP_F_CONVERT: u16 = 115;
const OP_BITCAST: u16 = 124;
const OP_S_NEGATE: u16 = 126;
const OP_F_NEGATE: u16 = 127;
const OP_I_ADD: u16 = 128;
const OP_F_ADD: u16 = 129;
const OP_I_SUB: u16 = 130;
const OP_F_SUB: u16 = 131;
const OP_I_MUL: u16 = 132;
const OP_F_MUL: u16 = 133;
const OP_U_DIV: u16 = 134;
const OP_S_DIV: u16 = 135;
const OP_F_DIV: u16 = 136;
const OP_U_MOD: u16 = 137;
const OP_S_REM: u16 = 138;
const OP_SELECT: u16 = 169;
const OP_I_EQUAL: u16 = 170;
const OP_I_NOT_EQUAL: u16 = 171;
const OP_U_GREATER_THAN: u16 = 172;
const OP_S_GREATER_THAN: u16 = 173;
const OP_U_GREATER_THAN_EQUAL: u16 = 174;
const OP_S_GREATER_THAN_EQUAL: u16 = 175;
const OP_U_LESS_THAN: u16 = 176;
const OP_S_LESS_THAN: u16 = 177;
const OP_U_LESS_THAN_EQUAL: u16 = 178;
const OP_S_LESS_THAN_EQUAL: u16 = 179;
const OP_F_ORD_EQUAL: u16 = 180;
const OP_F_UNORD_EQUAL: u16 = 181;
const OP_F_ORD_NOT_EQUAL: u16 = 182;
const OP_F_UNORD_NOT_EQUAL: u16 = 183;
const OP_F_ORD_LESS_THAN: u16 = 184;
const OP_F_UNORD_LESS_THAN: u16 = 185;
const OP_F_ORD_GREATER_THAN: u16 = 186;
const OP_F_UNORD_GREATER_THAN: u16 = 187;
const OP_F_ORD_LESS_THAN_EQUAL: u16 = 188;
const OP_F_UNORD_LESS_THAN_EQUAL: u16 = 189;
const OP_F_ORD_GREATER_THAN_EQUAL: u16 = 190;
const OP_F_UNORD_GREATER_THAN_EQUAL: u16 = 191;
const OP_SHIFT_RIGHT_LOGICAL: u16 = 194;
const OP_SHIFT_RIGHT_ARITHMETIC: u16 = 195;
const OP_SHIFT_LEFT_LOGICAL: u16 = 196;
const OP_BITWISE_OR: u16 = 197;
const OP_BITWISE_XOR: u16 = 198;
const OP_BITWISE_AND: u16 = 199;
const OP_NOT: u16 = 200;
const OP_LOGICAL_NOT: u16 = 168;
const OP_DPDX: u16 = 207;
const OP_DPDY: u16 = 208;
const OP_FWIDTH: u16 = 209;
const OP_DPDX_FINE: u16 = 210;
const OP_DPDY_FINE: u16 = 211;
const OP_FWIDTH_FINE: u16 = 212;
const OP_CONTROL_BARRIER: u16 = 224;
const OP_LOOP_MERGE: u16 = 246;
const OP_SELECTION_MERGE: u16 = 247;
const OP_LABEL: u16 = 248;
const OP_BRANCH: u16 = 249;
const OP_BRANCH_CONDITIONAL: u16 = 250;
const OP_SWITCH: u16 = 251;
const OP_KILL: u16 = 252;
const OP_RETURN: u16 = 253;
const OP_RETURN_VALUE: u16 = 254;
const OP_UNREACHABLE: u16 = 255;
const OP_ARRAY_LENGTH: u16 = 268;
const OP_GROUP_NON_UNIFORM_ELECT: u16 = 333;
const OP_GROUP_NON_UNIFORM_BROADCAST_FIRST: u16 = 338;
const OP_GROUP_NON_UNIFORM_BALLOT: u16 = 339;
const OP_GROUP_NON_UNIFORM_SHUFFLE: u16 = 345;
const OP_GROUP_NON_UNIFORM_SHUFFLE_XOR: u16 = 347;
const OP_GROUP_NON_UNIFORM_I_ADD: u16 = 349;
const OP_GROUP_NON_UNIFORM_F_ADD: u16 = 350;
const OP_GROUP_NON_UNIFORM_S_MIN: u16 = 355;
const OP_GROUP_NON_UNIFORM_F_MIN: u16 = 357;
const OP_GROUP_NON_UNIFORM_S_MAX: u16 = 358;
const OP_GROUP_NON_UNIFORM_F_MAX: u16 = 360;
const OP_TERMINATE_INVOCATION: u16 = 4416;
const OP_TYPE_RAY_QUERY_KHR: u16 = 4472;
const OP_RAY_QUERY_INITIALIZE_KHR: u16 = 4473;
const OP_RAY_QUERY_PROCEED_KHR: u16 = 4474;
const OP_RAY_QUERY_GET_INTERSECTION_TYPE_KHR: u16 = 4479;
const OP_RAY_QUERY_GET_INTERSECTION_T_KHR: u16 = 4480;
const OP_TYPE_ACCELERATION_STRUCTURE_KHR: u16 = 5341;

// Capabilities
const CAP_SHADER: u32 = 1;
const CAP_FLOAT16: u32 = 9;
const CAP_INT64: u32 = 11;
const CAP_DERIVATIVE_CONTROL: u32 = 50;
const CAP_GROUP_NON_UNIFORM: u32 = 61;
const CAP_GROUP_NON_UNIFORM_ARITHMETIC: u32 = 63;
const CAP_GROUP_NON_UNIFORM_BALLOT: u32 = 64;
const CAP_GROUP_NON_UNIFORM_SHUFFLE: u32 = 65;
const CAP_RAY_QUERY_KHR: u32 = 4472;

// Execution Models
const EXEC_MODEL_VERTEX: u32 = 0;
const EXEC_MODEL_FRAGMENT: u32 = 4;
const EXEC_MODEL_GL_COMPUTE: u32 = 5;

// Execution Modes
const EXEC_MODE_ORIGIN_UPPER_LEFT: u32 = 7;
const EXEC_MODE_LOCAL_SIZE: u32 = 17;

// Storage Classes
pub const STORAGE_UNIFORM_CONSTANT: u32 = 0;
pub const STORAGE_INPUT: u32 = 1;
pub const STORAGE_UNIFORM: u32 = 2;
pub const STORAGE_OUTPUT: u32 = 3;
pub const STORAGE_WORKGROUP: u32 = 4;
pub const STORAGE_FUNCTION: u32 = 7;
pub const STORAGE_STORAGE_BUFFER: u32 = 12;

// Decorations
const DEC_BLOCK: u32 = 2;
const DEC_ARRAY_STRIDE: u32 = 6;
const DEC_BUILT_IN: u32 = 11;
const DEC_LOCATION: u32 = 30;
const DEC_BINDING: u32 = 33;
const DEC_DESCRIPTOR_SET: u32 = 34;
const DEC_OFFSET: u32 = 35;

// BuiltIns
const BUILTIN_POSITION: u32 = 0;
const BUILTIN_FRAG_COORD: u32 = 15;
const BUILTIN_FRONT_FACING: u32 = 17;
const BUILTIN_WORKGROUP_ID: u32 = 26;
const BUILTIN_LOCAL_INVOCATION_ID: u32 = 27;
const BUILTIN_GLOBAL_INVOCATION_ID: u32 = 28;
const BUILTIN_SUBGROUP_ID: u32 = 40;
const BUILTIN_SUBGROUP_LOCAL_INVOCATION_ID: u32 = 41;
const BUILTIN_VERTEX_INDEX: u32 = 42;
const BUILTIN_INSTANCE_INDEX: u32 = 43;

// GLSL.std.450 extended instruction opcodes
const GLSL_FABS: u32 = 4;
const GLSL_FLOOR: u32 = 8;
const GLSL_CEIL: u32 = 9;
const GLSL_TRUNC: u32 = 3;
const GLSL_ROUND: u32 = 1;
const GLSL_ROUND_EVEN: u32 = 2;
const GLSL_SQRT: u32 = 31;
const GLSL_FMIN: u32 = 37;
const GLSL_SMIN: u32 = 39;
const GLSL_UMIN: u32 = 38;
const GLSL_FMAX: u32 = 40;
const GLSL_SMAX: u32 = 42;
const GLSL_UMAX: u32 = 41;
const GLSL_FMA: u32 = 50;

/// Options controlling SPIR-V 1.6 emission.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SpirvOpts<'a> {
    /// Entry point name stored in `OpEntryPoint`.
    pub entry_name: &'a str,
    /// Local workgroup size for `GLCompute` (`OpExecutionMode LocalSize`).
    pub workgroup_size: [u32; 3],
    /// Optional workgroup-shared memory buffers emitted as `OpTypeArray` + `OpTypePointer Workgroup`
    /// + `OpVariable Workgroup` (defaults to `&[]`; when empty on [`emit_spirv`], inherits any
    /// buffers verified on [`VerifiedSafeGpuKernel`]).
    pub shared_buffers: &'a [SharedBufferSpec],
}

impl<'a> SpirvOpts<'a> {
    pub const fn new(entry_name: &'a str) -> Self {
        Self { entry_name, workgroup_size: [64, 1, 1], shared_buffers: &[] }
    }

    pub const fn with_workgroup_size(mut self, x: u32, y: u32, z: u32) -> Self {
        self.workgroup_size = [x, y, z];
        self
    }

    /// Declares workgroup-shared memory buffers emitted as `Workgroup` array variables.
    pub const fn with_shared_buffers(mut self, shared_buffers: &'a [SharedBufferSpec]) -> Self {
        self.shared_buffers = shared_buffers;
        self
    }
}

/// Zero-stored-allocator SPIR-V 1.6 binary module (`UnmanagedVec<'id, u32>`).
#[blaze::linear]
pub struct SpirvModule<'id> {
    pub words: UnmanagedVec<'id, u32>,
}

impl<'id> SpirvModule<'id> {
    #[inline]
    pub fn as_words(&self) -> &[u32] {
        self.words.as_slice()
    }

    #[inline]
    #[blaze::consumes]
    pub fn free<A: Allocator>(self, alloc: &BrandedAlloc<'id, A>) {
        self.words.free(alloc);
    }
}

impl<'a, 'id, A: Allocator> DropWith<&'a BrandedAlloc<'id, A>> for SpirvModule<'id> {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, cx: &'a BrandedAlloc<'id, A>) {
        self.free(cx);
    }
}

/// Emits a **verified safe** SPIR-V 1.6 binary module from a Rule-74 [`VerifiedSafeGpuKernel`]
/// proof token (bounds clamping + loop fuel + uniformity verified once).
pub fn emit_spirv<'id, A: Allocator>(
    kernel: &VerifiedSafeGpuKernel<'_, '_>,
    opts: SpirvOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<SpirvModule<'id>, EmitError> {
    let shared_buffers = resolve_safe_shared_buffers(kernel, opts.shared_buffers)?;
    emit_spirv_inner(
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

/// Explicit alias for [`emit_spirv`] emphasizing safe verified emission.
#[inline]
pub fn emit_spirv_safe<'id, A: Allocator>(
    kernel: &VerifiedSafeGpuKernel<'_, '_>,
    opts: SpirvOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<SpirvModule<'id>, EmitError> {
    emit_spirv(kernel, opts, alloc)
}

/// Emits an **unhardened** SPIR-V 1.6 binary module without [`VerifiedSafeGpuKernel`] safety
/// verification. Requires an explicit [`UnsafeUncheckedGpuOptOut`] audit marker (Rule 73).
pub fn emit_spirv_unchecked_opt_out<'id, A: Allocator>(
    func: Verified<'_>,
    opts: SpirvOpts<'_>,
    _opt_out: UnsafeUncheckedGpuOptOut,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<SpirvModule<'id>, EmitError> {
    let view = func.view();
    let sig = view.sig(SigId(view.head.sig));
    let conv = Conv::from_byte(sig.conv).ok_or(EmitError::UnsupportedConv(Conv::C))?;
    if !matches!(conv, Conv::GpuVertex | Conv::GpuFragment | Conv::GpuKernel | Conv::GpuDevice) {
        return Err(EmitError::UnsupportedConv(conv));
    }
    let structured = LinearGuard::new(structurize(func, alloc)?, |s: StructuredCfg<'id>| s.free(alloc));
    emit_spirv_inner(view, conv, &structured, None, None, opts.shared_buffers, opts, alloc)
}

fn emit_spirv_inner<'id, 'c, A: Allocator>(
    view: View<'_>,
    conv: Conv,
    structured: &StructuredCfg<'c>,
    bounds: Option<&BoundsPlan<'c>>,
    fuel: Option<&LoopFuelPlan<'c>>,
    shared_buffers: &[SharedBufferSpec],
    opts: SpirvOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<SpirvModule<'id>, EmitError> {
    let sig = view.sig(SigId(view.head.sig));

    let mut used_builtins = [false; 9];
    let mut uses_f16 = shared_buffers.iter().any(|s| s.elem_ty == SharedElemTy::F16);
    let mut uses_i64 = false;
    let mut uses_subgroups = false;
    let mut uses_deriv_fine = false;
    let mut uses_ray_query = false;

    for i in 0..view.len() {
        let ty = Ty(view.tys[i]);
        match ty.elem() {
            Scalar::F16 => uses_f16 = true,
            Scalar::I64 => uses_i64 = true,
            Scalar::Tlas => uses_ray_query = true,
            _ => {}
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
            Op::GpuDeriv => {
                let mut o = view.operands(i);
                if matches!(
                    GpuDerivKind::from_word(o.imm()),
                    Some(GpuDerivKind::DpdxFine | GpuDerivKind::DpdyFine | GpuDerivKind::FwidthFine)
                ) {
                    uses_deriv_fine = true;
                }
            }
            Op::RayQuery => uses_ray_query = true,
            _ => {}
        }
    }

    // Separate SPIR-V section buffers (zero stored allocators via LinearGuard).
    let mut sec_caps = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut sec_ext = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut sec_ext_import = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut sec_entry = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut sec_exec_mode = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut sec_decor = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut sec_types = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut sec_func_vars = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut sec_body = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));

    let mut type_cache = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, (SpvTyKey, u32)>| v.free(alloc));
    let mut const_cache = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, (SpvConstKey, u32)>| v.free(alloc));
    let mut val_vars = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut slot_vars = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut iface_vars = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut scopes = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, SpvScope>| v.free(alloc));

    val_vars.resize(alloc, view.len(), 0);
    slot_vars.resize(alloc, view.slots.len(), 0);

    let mut next_id = 1u32;
    let glsl_ext_id = {
        let id = next_id;
        next_id += 1;
        id
    };

    // Capabilities & Extensions.
    emit_inst_words(&mut sec_caps, alloc, OP_CAPABILITY, &[CAP_SHADER]);
    if uses_f16 {
        emit_inst_words(&mut sec_caps, alloc, OP_CAPABILITY, &[CAP_FLOAT16]);
    }
    if uses_i64 {
        emit_inst_words(&mut sec_caps, alloc, OP_CAPABILITY, &[CAP_INT64]);
    }
    if uses_deriv_fine {
        emit_inst_words(&mut sec_caps, alloc, OP_CAPABILITY, &[CAP_DERIVATIVE_CONTROL]);
    }
    if uses_subgroups {
        emit_inst_words(&mut sec_caps, alloc, OP_CAPABILITY, &[CAP_GROUP_NON_UNIFORM]);
        emit_inst_words(&mut sec_caps, alloc, OP_CAPABILITY, &[CAP_GROUP_NON_UNIFORM_ARITHMETIC]);
        emit_inst_words(&mut sec_caps, alloc, OP_CAPABILITY, &[CAP_GROUP_NON_UNIFORM_BALLOT]);
        emit_inst_words(&mut sec_caps, alloc, OP_CAPABILITY, &[CAP_GROUP_NON_UNIFORM_SHUFFLE]);
    }
    if uses_ray_query {
        emit_inst_words(&mut sec_caps, alloc, OP_CAPABILITY, &[CAP_RAY_QUERY_KHR]);
        emit_inst_str(&mut sec_ext, alloc, OP_EXTENSION, &[], "SPV_KHR_ray_query");
    }
    emit_inst_str(&mut sec_ext_import, alloc, OP_EXT_INST_IMPORT, &[glsl_ext_id], "GLSL.std.450");

    {
        let mut ctx = SpvCtx {
            view,
            cfg: structured,
            bounds,
            fuel,
            conv,
            next_id: &mut next_id,
            glsl_ext_id,
            sec_decor: &mut sec_decor,
            sec_types: &mut sec_types,
            sec_func_vars: &mut sec_func_vars,
            sec_body: &mut sec_body,
            type_cache: &mut type_cache,
            const_cache: &mut const_cache,
            val_vars: val_vars.as_mut_slice(),
            slot_vars: slot_vars.as_mut_slice(),
            iface_vars: &mut iface_vars,
            scopes: &mut scopes,
            builtin_vars: [0; 9],
            out_var: 0,
            out_ty: Ty::NONE,
            fuel_var: 0,
            fn_ret_ty_id: 0,
            void_ty_id: 0,
            cur_terminated: false,
        };

        // 1. Allocate interface variables for entry parameters & return value.
        let entry_params = view.params(Block(0));
        let mut binding = 0u32;
        let mut in_loc = 0u32;

        if conv != Conv::GpuDevice {
            for p_inst in entry_params.clone() {
                let p_ty = Ty(view.tys[p_inst]);
                if p_ty.is_ptr() {
                    let sc = addr_space_to_spv(p_ty.addr_space());
                    let u32_ty = ctx.intern_u32(alloc);
                    let var_id = if sc == STORAGE_WORKGROUP {
                        let c256 = ctx.intern_const_u32(256, alloc);
                        let arr_ty = ctx.intern_array(u32_ty, c256, alloc);
                        let ptr_ty = ctx.intern_ptr(STORAGE_WORKGROUP, arr_ty, alloc);
                        let vid = ctx.fresh_id();
                        emit_inst_words(ctx.sec_types, alloc, OP_VARIABLE, &[ptr_ty, vid, STORAGE_WORKGROUP]);
                        ctx.iface_vars.push(alloc, vid);
                        vid
                    } else {
                        let rarr_ty = ctx.intern_runtime_array(u32_ty, alloc);
                        emit_inst_words(ctx.sec_decor, alloc, OP_DECORATE, &[rarr_ty, DEC_ARRAY_STRIDE, 4]);
                        let st_ty = ctx.intern_struct_1(rarr_ty, alloc);
                        emit_inst_words(ctx.sec_decor, alloc, OP_DECORATE, &[st_ty, DEC_BLOCK]);
                        emit_inst_words(ctx.sec_decor, alloc, OP_MEMBER_DECORATE, &[st_ty, 0, DEC_OFFSET, 0]);
                        let ptr_ty = ctx.intern_ptr(sc, st_ty, alloc);
                        let vid = ctx.fresh_id();
                        emit_inst_words(ctx.sec_types, alloc, OP_VARIABLE, &[ptr_ty, vid, sc]);
                        emit_inst_words(ctx.sec_decor, alloc, OP_DECORATE, &[vid, DEC_DESCRIPTOR_SET, 0]);
                        emit_inst_words(ctx.sec_decor, alloc, OP_DECORATE, &[vid, DEC_BINDING, binding]);
                        binding += 1;
                        ctx.iface_vars.push(alloc, vid);
                        vid
                    };
                    ctx.val_vars[p_inst] = var_id;
                } else if p_ty == Ty::TEX2D {
                    let img_ty = ctx.intern_image_2d(alloc);
                    let ptr_ty = ctx.intern_ptr(STORAGE_UNIFORM_CONSTANT, img_ty, alloc);
                    let vid = ctx.fresh_id();
                    emit_inst_words(ctx.sec_types, alloc, OP_VARIABLE, &[ptr_ty, vid, STORAGE_UNIFORM_CONSTANT]);
                    emit_inst_words(ctx.sec_decor, alloc, OP_DECORATE, &[vid, DEC_DESCRIPTOR_SET, 0]);
                    emit_inst_words(ctx.sec_decor, alloc, OP_DECORATE, &[vid, DEC_BINDING, binding]);
                    binding += 1;
                    ctx.iface_vars.push(alloc, vid);
                    ctx.val_vars[p_inst] = vid;
                } else if p_ty == Ty::SAMPLER {
                    let samp_ty = ctx.intern_sampler(alloc);
                    let ptr_ty = ctx.intern_ptr(STORAGE_UNIFORM_CONSTANT, samp_ty, alloc);
                    let vid = ctx.fresh_id();
                    emit_inst_words(ctx.sec_types, alloc, OP_VARIABLE, &[ptr_ty, vid, STORAGE_UNIFORM_CONSTANT]);
                    emit_inst_words(ctx.sec_decor, alloc, OP_DECORATE, &[vid, DEC_DESCRIPTOR_SET, 0]);
                    emit_inst_words(ctx.sec_decor, alloc, OP_DECORATE, &[vid, DEC_BINDING, binding]);
                    binding += 1;
                    ctx.iface_vars.push(alloc, vid);
                    ctx.val_vars[p_inst] = vid;
                } else if p_ty == Ty::TLAS {
                    let tlas_ty = ctx.intern_tlas(alloc);
                    let ptr_ty = ctx.intern_ptr(STORAGE_UNIFORM_CONSTANT, tlas_ty, alloc);
                    let vid = ctx.fresh_id();
                    emit_inst_words(ctx.sec_types, alloc, OP_VARIABLE, &[ptr_ty, vid, STORAGE_UNIFORM_CONSTANT]);
                    emit_inst_words(ctx.sec_decor, alloc, OP_DECORATE, &[vid, DEC_DESCRIPTOR_SET, 0]);
                    emit_inst_words(ctx.sec_decor, alloc, OP_DECORATE, &[vid, DEC_BINDING, binding]);
                    binding += 1;
                    ctx.iface_vars.push(alloc, vid);
                    ctx.val_vars[p_inst] = vid;
                } else {
                    let spv_ty = ctx.intern_lir_ty(p_ty, alloc)?;
                    let ptr_ty = ctx.intern_ptr(STORAGE_INPUT, spv_ty, alloc);
                    let vid = ctx.fresh_id();
                    emit_inst_words(ctx.sec_types, alloc, OP_VARIABLE, &[ptr_ty, vid, STORAGE_INPUT]);
                    emit_inst_words(ctx.sec_decor, alloc, OP_DECORATE, &[vid, DEC_LOCATION, in_loc]);
                    in_loc += 1;
                    ctx.iface_vars.push(alloc, vid);
                    ctx.val_vars[p_inst] = vid;
                }
            }

            // Builtin `Input` variables.
            for (idx, &used) in used_builtins.iter().enumerate() {
                if !used {
                    continue;
                }
                let u32_ty = ctx.intern_u32(alloc);
                let f32_ty = ctx.intern_f32(alloc);
                let (builtin_ty, builtin_dec) = match GpuBuiltinKind::from_word(idx as u32) {
                    Some(GpuBuiltinKind::GlobalId) => (ctx.intern_vec(u32_ty, 3, alloc), BUILTIN_GLOBAL_INVOCATION_ID),
                    Some(GpuBuiltinKind::LocalId) => (ctx.intern_vec(u32_ty, 3, alloc), BUILTIN_LOCAL_INVOCATION_ID),
                    Some(GpuBuiltinKind::WorkgroupId) => (ctx.intern_vec(u32_ty, 3, alloc), BUILTIN_WORKGROUP_ID),
                    Some(GpuBuiltinKind::SubgroupId) => (u32_ty, BUILTIN_SUBGROUP_ID),
                    Some(GpuBuiltinKind::SubgroupLane) => (u32_ty, BUILTIN_SUBGROUP_LOCAL_INVOCATION_ID),
                    Some(GpuBuiltinKind::VertexId) => (u32_ty, BUILTIN_VERTEX_INDEX),
                    Some(GpuBuiltinKind::InstanceId) => (u32_ty, BUILTIN_INSTANCE_INDEX),
                    Some(GpuBuiltinKind::FragCoord) => (ctx.intern_vec(f32_ty, 4, alloc), BUILTIN_FRAG_COORD),
                    Some(GpuBuiltinKind::FrontFacing) => (ctx.intern_bool(alloc), BUILTIN_FRONT_FACING),
                    None => continue,
                };
                let ptr_ty = ctx.intern_ptr(STORAGE_INPUT, builtin_ty, alloc);
                let vid = ctx.fresh_id();
                emit_inst_words(ctx.sec_types, alloc, OP_VARIABLE, &[ptr_ty, vid, STORAGE_INPUT]);
                emit_inst_words(ctx.sec_decor, alloc, OP_DECORATE, &[vid, DEC_BUILT_IN, builtin_dec]);
                ctx.iface_vars.push(alloc, vid);
                ctx.builtin_vars[idx] = vid;
            }

            // Output variable if entry returns a value.
            if let Some(ret) = sig.rets.first() {
                let rty = Ty(ret.ty);
                let spv_rty = ctx.intern_lir_ty(rty, alloc)?;
                let ptr_ty = ctx.intern_ptr(STORAGE_OUTPUT, spv_rty, alloc);
                let vid = ctx.fresh_id();
                emit_inst_words(ctx.sec_types, alloc, OP_VARIABLE, &[ptr_ty, vid, STORAGE_OUTPUT]);
                if conv == Conv::GpuVertex && rty == Ty::vector(Scalar::F32, 4).unwrap() {
                    emit_inst_words(ctx.sec_decor, alloc, OP_DECORATE, &[vid, DEC_BUILT_IN, BUILTIN_POSITION]);
                } else {
                    emit_inst_words(ctx.sec_decor, alloc, OP_DECORATE, &[vid, DEC_LOCATION, 0]);
                }
                ctx.iface_vars.push(alloc, vid);
                ctx.out_var = vid;
                ctx.out_ty = rty;
            }
        }

        // 2. Workgroup & local memory slots.
        for (s_idx, slot) in view.slots.iter().enumerate() {
            let words = slot.size.div_ceil(4).max(1);
            let u32_ty = ctx.intern_u32(alloc);
            let c_len = ctx.intern_const_u32(words, alloc);
            let arr_ty = ctx.intern_array(u32_ty, c_len, alloc);
            if SlotKind::from_byte(slot.kind) == Some(SlotKind::WorkgroupShared) {
                let ptr_ty = ctx.intern_ptr(STORAGE_WORKGROUP, arr_ty, alloc);
                let vid = ctx.fresh_id();
                emit_inst_words(ctx.sec_types, alloc, OP_VARIABLE, &[ptr_ty, vid, STORAGE_WORKGROUP]);
                ctx.iface_vars.push(alloc, vid);
                ctx.slot_vars[s_idx] = vid;
            } else {
                let ptr_ty = ctx.intern_ptr(STORAGE_FUNCTION, arr_ty, alloc);
                let vid = ctx.fresh_id();
                emit_inst_words(ctx.sec_func_vars, alloc, OP_VARIABLE, &[ptr_ty, vid, STORAGE_FUNCTION]);
                ctx.slot_vars[s_idx] = vid;
            }
        }

        // 2b. Declared workgroup-shared memory buffers (`OpTypeArray` + `OpTypePointer Workgroup` +
        //     `OpVariable Workgroup`).
        for spec in shared_buffers {
            let elem_ty = match spec.elem_ty {
                SharedElemTy::F32 => ctx.intern_f32(alloc),
                SharedElemTy::F16 => ctx.intern_float(16, alloc),
                SharedElemTy::U32 => ctx.intern_u32(alloc),
                SharedElemTy::Vec2F32 => {
                    let f32_ty = ctx.intern_f32(alloc);
                    ctx.intern_vec(f32_ty, 2, alloc)
                }
                SharedElemTy::Vec4F32 => {
                    let f32_ty = ctx.intern_f32(alloc);
                    ctx.intern_vec(f32_ty, 4, alloc)
                }
            };
            let c_len = ctx.intern_const_u32(spec.len.max(1), alloc);
            let arr_ty = ctx.intern_array(elem_ty, c_len, alloc);
            let ptr_ty = ctx.intern_ptr(STORAGE_WORKGROUP, arr_ty, alloc);
            let vid = ctx.fresh_id();
            emit_inst_words(ctx.sec_types, alloc, OP_VARIABLE, &[ptr_ty, vid, STORAGE_WORKGROUP]);
            if conv != Conv::GpuDevice {
                ctx.iface_vars.push(alloc, vid);
            }
        }

        // 3. Allocate `Function`-storage variables for all non-entry SSA values & block params.
        for inst in 0..view.len() {
            if entry_params.contains(&inst) {
                continue;
            }
            let ty = Ty(view.tys[inst]);
            if ty == Ty::NONE || ty.is_ptr() || ty.elem().is_handle() {
                continue;
            }
            let spv_ty = ctx.intern_lir_ty(ty, alloc)?;
            let ptr_ty = ctx.intern_ptr(STORAGE_FUNCTION, spv_ty, alloc);
            let vid = ctx.fresh_id();
            emit_inst_words(ctx.sec_func_vars, alloc, OP_VARIABLE, &[ptr_ty, vid, STORAGE_FUNCTION]);
            ctx.val_vars[inst] = vid;
        }

        // 4. Function declaration, entry point, and execution modes.
        let void_ty = ctx.intern_void(alloc);
        let fn_ret_ty = if conv == Conv::GpuDevice {
            match sig.rets.first() {
                Some(r) => ctx.intern_lir_ty(Ty(r.ty), alloc)?,
                None => void_ty,
            }
        } else {
            void_ty
        };
        ctx.void_ty_id = void_ty;
        ctx.fn_ret_ty_id = fn_ret_ty;

        // Allocate 1-register thread-local GPU loop fuel variable ONLY if needed.
        if let Some(fplan) = fuel
            && fplan.needs_fuel_counter()
        {
            let u32_ty = ctx.intern_u32(alloc);
            let ptr_ty = ctx.intern_ptr(STORAGE_FUNCTION, u32_ty, alloc);
            let fvar = ctx.fresh_id();
            emit_inst_words(ctx.sec_func_vars, alloc, OP_VARIABLE, &[ptr_ty, fvar, STORAGE_FUNCTION]);
            let c_init = ctx.intern_const_u32(fplan.initial_fuel, alloc);
            emit_inst_words(ctx.sec_body, alloc, OP_STORE, &[fvar, c_init]);
            ctx.fuel_var = fvar;
        }

        let mut fn_param_tys = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
        if conv == Conv::GpuDevice {
            for p_inst in entry_params.clone() {
                let pt = ctx.intern_lir_ty(Ty(view.tys[p_inst]), alloc)?;
                fn_param_tys.push(alloc, pt);
            }
        }
        let fn_ty = ctx.intern_fn_ty(fn_ret_ty, fn_param_tys.as_slice(), alloc);
        let fn_id = ctx.fresh_id();

        if conv != Conv::GpuDevice {
            let exec_model = match conv {
                Conv::GpuVertex => EXEC_MODEL_VERTEX,
                Conv::GpuFragment => EXEC_MODEL_FRAGMENT,
                Conv::GpuKernel => EXEC_MODEL_GL_COMPUTE,
                _ => unreachable!(),
            };
            emit_entry_point(&mut sec_entry, alloc, exec_model, fn_id, opts.entry_name, ctx.iface_vars.as_slice());
            match conv {
                Conv::GpuFragment => {
                    emit_inst_words(&mut sec_exec_mode, alloc, OP_EXECUTION_MODE, &[fn_id, EXEC_MODE_ORIGIN_UPPER_LEFT]);
                }
                Conv::GpuKernel => {
                    emit_inst_words(
                        &mut sec_exec_mode,
                        alloc,
                        OP_EXECUTION_MODE,
                        &[fn_id, EXEC_MODE_LOCAL_SIZE, opts.workgroup_size[0], opts.workgroup_size[1], opts.workgroup_size[2]],
                    );
                }
                _ => {}
            }
        }

        // Emit OpFunction + OpFunctionParameter (for GpuDevice) + entry OpLabel.
        let mut fn_header = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
        emit_inst_words(&mut fn_header, alloc, OP_FUNCTION, &[fn_ret_ty, fn_id, 0, fn_ty]);
        if conv == Conv::GpuDevice {
            for (pi, p_inst) in entry_params.clone().enumerate() {
                let p_ty_id = fn_param_tys.as_slice()[pi];
                let pid = ctx.fresh_id();
                emit_inst_words(&mut fn_header, alloc, OP_FUNCTION_PARAMETER, &[p_ty_id, pid]);
                // Store parameter into a Function variable so reads are uniform with all other values.
                let ptr_ty = ctx.intern_ptr(STORAGE_FUNCTION, p_ty_id, alloc);
                let vid = ctx.fresh_id();
                emit_inst_words(ctx.sec_func_vars, alloc, OP_VARIABLE, &[ptr_ty, vid, STORAGE_FUNCTION]);
                emit_inst_words(ctx.sec_body, alloc, OP_STORE, &[vid, pid]);
                ctx.val_vars[p_inst] = vid;
            }
        }
        let entry_lbl = ctx.fresh_id();
        emit_inst_words(&mut fn_header, alloc, OP_LABEL, &[entry_lbl]);

        // 5. Emit structured body.
        ctx.emit_stmt(structured.root, alloc)?;
        if !ctx.cur_terminated {
            if conv == Conv::GpuDevice && fn_ret_ty != void_ty {
                let nv = ctx.intern_const_null(fn_ret_ty, alloc);
                emit_inst_words(ctx.sec_body, alloc, OP_RETURN_VALUE, &[nv]);
            } else {
                emit_inst_words(ctx.sec_body, alloc, OP_RETURN, &[]);
            }
        }
        emit_inst_words(ctx.sec_body, alloc, OP_FUNCTION_END, &[]);

        // Assemble final SPIR-V 1.6 word stream in exact spec section order!
        let bound = *ctx.next_id;
        let mut out = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
        // 5-word SPIR-V header
        out.push(alloc, SPIRV_MAGIC);
        out.push(alloc, SPIRV_VERSION_1_6);
        out.push(alloc, BLAZE_GENERATOR_ID);
        out.push(alloc, bound);
        out.push(alloc, 0);

        out.extend_from_slice(alloc, sec_caps.as_slice());
        out.extend_from_slice(alloc, sec_ext.as_slice());
        out.extend_from_slice(alloc, sec_ext_import.as_slice());
        emit_inst_words(&mut out, alloc, OP_MEMORY_MODEL, &[0 /* Logical */, 1 /* GLSL450 */]);
        out.extend_from_slice(alloc, sec_entry.as_slice());
        out.extend_from_slice(alloc, sec_exec_mode.as_slice());
        out.extend_from_slice(alloc, ctx.sec_decor.as_slice());
        out.extend_from_slice(alloc, ctx.sec_types.as_slice());
        out.extend_from_slice(alloc, fn_header.as_slice());
        out.extend_from_slice(alloc, ctx.sec_func_vars.as_slice());
        out.extend_from_slice(alloc, ctx.sec_body.as_slice());

        return Ok(SpirvModule { words: LinearGuard::dismiss(out) });
    }
}

fn addr_space_to_spv(space: AddrSpace) -> u32 {
    match space {
        AddrSpace::Global | AddrSpace::Generic => STORAGE_STORAGE_BUFFER,
        AddrSpace::Shared => STORAGE_WORKGROUP,
        AddrSpace::Constant | AddrSpace::Param => STORAGE_UNIFORM,
        AddrSpace::Local => STORAGE_FUNCTION,
    }
}

fn emit_inst_words<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u32>,
    alloc: &BrandedAlloc<'id, A>,
    opcode: u16,
    operands: &[u32],
) {
    let wc = (1 + operands.len()) as u32;
    out.push(alloc, (wc << 16) | u32::from(opcode));
    out.extend_from_slice(alloc, operands);
}

fn push_spv_str<'id, A: Allocator>(out: &mut UnmanagedVec<'id, u32>, alloc: &BrandedAlloc<'id, A>, text: &str) {
    let bytes = text.as_bytes();
    let total = bytes.len() + 1; // null terminator
    let words = total.div_ceil(4);
    for w_idx in 0..words {
        let mut word = 0u32;
        for b in 0..4 {
            let pos = w_idx * 4 + b;
            let byte = if pos < bytes.len() { bytes[pos] } else { 0 };
            word |= u32::from(byte) << (8 * b);
        }
        out.push(alloc, word);
    }
}

fn emit_inst_str<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u32>,
    alloc: &BrandedAlloc<'id, A>,
    opcode: u16,
    prefix: &[u32],
    text: &str,
) {
    let str_words = (text.len() + 1).div_ceil(4);
    let wc = (1 + prefix.len() + str_words) as u32;
    out.push(alloc, (wc << 16) | u32::from(opcode));
    out.extend_from_slice(alloc, prefix);
    push_spv_str(out, alloc, text);
}

fn emit_entry_point<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u32>,
    alloc: &BrandedAlloc<'id, A>,
    exec_model: u32,
    fn_id: u32,
    name: &str,
    interface: &[u32],
) {
    let str_words = (name.len() + 1).div_ceil(4);
    let wc = (1 + 2 + str_words + interface.len()) as u32;
    out.push(alloc, (wc << 16) | u32::from(OP_ENTRY_POINT));
    out.push(alloc, exec_model);
    out.push(alloc, fn_id);
    push_spv_str(out, alloc, name);
    out.extend_from_slice(alloc, interface);
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SpvTyKey {
    Void,
    Bool,
    Int(u32, u32), // (bits, signed)
    Float(u32),
    Vec(u32, u32), // (elem_id, lanes)
    Ptr(u32, u32), // (storage_class, pointee_id)
    Array(u32, u32),
    RuntimeArray(u32),
    Struct1(u32),
    Image2d,
    Sampler,
    SampledImage(u32),
    Tlas,
    RayQuery,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SpvConstKey {
    Bool(bool),
    U32(u32),
    I32(u32),
    U64(u64),
    F32(u32),
    Null(u32),
}

#[derive(Clone, Copy, Debug)]
struct SpvScope {
    target_label: u32,
}

struct SpvCtx<'a, 'v, 'id, 'c> {
    view: View<'v>,
    cfg: &'a StructuredCfg<'c>,
    bounds: Option<&'a BoundsPlan<'c>>,
    fuel: Option<&'a LoopFuelPlan<'c>>,
    conv: Conv,
    next_id: &'a mut u32,
    glsl_ext_id: u32,
    sec_decor: &'a mut UnmanagedVec<'id, u32>,
    sec_types: &'a mut UnmanagedVec<'id, u32>,
    sec_func_vars: &'a mut UnmanagedVec<'id, u32>,
    sec_body: &'a mut UnmanagedVec<'id, u32>,
    type_cache: &'a mut UnmanagedVec<'id, (SpvTyKey, u32)>,
    const_cache: &'a mut UnmanagedVec<'id, (SpvConstKey, u32)>,
    val_vars: &'a mut [u32],
    slot_vars: &'a mut [u32],
    iface_vars: &'a mut UnmanagedVec<'id, u32>,
    scopes: &'a mut UnmanagedVec<'id, SpvScope>,
    builtin_vars: [u32; 9],
    out_var: u32,
    out_ty: Ty,
    fuel_var: u32,
    fn_ret_ty_id: u32,
    void_ty_id: u32,
    cur_terminated: bool,
}

impl<'a, 'v, 'id, 'c> SpvCtx<'a, 'v, 'id, 'c> {
    fn fresh_id(&mut self) -> u32 {
        let id = *self.next_id;
        *self.next_id = id.wrapping_add(1);
        id
    }

    fn find_ty(&self, key: SpvTyKey) -> Option<u32> {
        self.type_cache.as_slice().iter().find(|(k, _)| *k == key).map(|(_, id)| *id)
    }

    fn intern_void<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) -> u32 {
        if let Some(id) = self.find_ty(SpvTyKey::Void) {
            return id;
        }
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_TYPE_VOID, &[id]);
        self.type_cache.push(alloc, (SpvTyKey::Void, id));
        id
    }

    fn intern_bool<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) -> u32 {
        if let Some(id) = self.find_ty(SpvTyKey::Bool) {
            return id;
        }
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_TYPE_BOOL, &[id]);
        self.type_cache.push(alloc, (SpvTyKey::Bool, id));
        id
    }

    fn intern_int<A: Allocator>(&mut self, bits: u32, signed: u32, alloc: &BrandedAlloc<'id, A>) -> u32 {
        let key = SpvTyKey::Int(bits, signed);
        if let Some(id) = self.find_ty(key) {
            return id;
        }
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_TYPE_INT, &[id, bits, signed]);
        self.type_cache.push(alloc, (key, id));
        id
    }

    fn intern_u32<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) -> u32 {
        self.intern_int(32, 0, alloc)
    }

    fn intern_i32<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) -> u32 {
        self.intern_int(32, 1, alloc)
    }

    fn intern_f32<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) -> u32 {
        self.intern_float(32, alloc)
    }

    fn intern_float<A: Allocator>(&mut self, bits: u32, alloc: &BrandedAlloc<'id, A>) -> u32 {
        let key = SpvTyKey::Float(bits);
        if let Some(id) = self.find_ty(key) {
            return id;
        }
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_TYPE_FLOAT, &[id, bits]);
        self.type_cache.push(alloc, (key, id));
        id
    }

    fn intern_vec<A: Allocator>(&mut self, elem_id: u32, lanes: u32, alloc: &BrandedAlloc<'id, A>) -> u32 {
        let key = SpvTyKey::Vec(elem_id, lanes);
        if let Some(id) = self.find_ty(key) {
            return id;
        }
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_TYPE_VECTOR, &[id, elem_id, lanes]);
        self.type_cache.push(alloc, (key, id));
        id
    }

    fn intern_ptr<A: Allocator>(&mut self, sc: u32, pointee: u32, alloc: &BrandedAlloc<'id, A>) -> u32 {
        let key = SpvTyKey::Ptr(sc, pointee);
        if let Some(id) = self.find_ty(key) {
            return id;
        }
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_TYPE_POINTER, &[id, sc, pointee]);
        self.type_cache.push(alloc, (key, id));
        id
    }

    fn intern_array<A: Allocator>(&mut self, elem: u32, len_const: u32, alloc: &BrandedAlloc<'id, A>) -> u32 {
        let key = SpvTyKey::Array(elem, len_const);
        if let Some(id) = self.find_ty(key) {
            return id;
        }
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_TYPE_ARRAY, &[id, elem, len_const]);
        self.type_cache.push(alloc, (key, id));
        id
    }

    fn intern_runtime_array<A: Allocator>(&mut self, elem: u32, alloc: &BrandedAlloc<'id, A>) -> u32 {
        let key = SpvTyKey::RuntimeArray(elem);
        if let Some(id) = self.find_ty(key) {
            return id;
        }
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_TYPE_RUNTIME_ARRAY, &[id, elem]);
        self.type_cache.push(alloc, (key, id));
        id
    }

    fn intern_struct_1<A: Allocator>(&mut self, field0: u32, alloc: &BrandedAlloc<'id, A>) -> u32 {
        let key = SpvTyKey::Struct1(field0);
        if let Some(id) = self.find_ty(key) {
            return id;
        }
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_TYPE_STRUCT, &[id, field0]);
        self.type_cache.push(alloc, (key, id));
        id
    }

    fn intern_image_2d<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) -> u32 {
        if let Some(id) = self.find_ty(SpvTyKey::Image2d) {
            return id;
        }
        let f32_ty = self.intern_f32(alloc);
        let id = self.fresh_id();
        // OpTypeImage %id %f32 2D(1) depth(0) arrayed(0) ms(0) sampled(1) Unknown(0)
        emit_inst_words(self.sec_types, alloc, OP_TYPE_IMAGE, &[id, f32_ty, 1, 0, 0, 0, 1, 0]);
        self.type_cache.push(alloc, (SpvTyKey::Image2d, id));
        id
    }

    fn intern_sampler<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) -> u32 {
        if let Some(id) = self.find_ty(SpvTyKey::Sampler) {
            return id;
        }
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_TYPE_SAMPLER, &[id]);
        self.type_cache.push(alloc, (SpvTyKey::Sampler, id));
        id
    }

    fn intern_sampled_image<A: Allocator>(&mut self, img_ty: u32, alloc: &BrandedAlloc<'id, A>) -> u32 {
        let key = SpvTyKey::SampledImage(img_ty);
        if let Some(id) = self.find_ty(key) {
            return id;
        }
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_TYPE_SAMPLED_IMAGE, &[id, img_ty]);
        self.type_cache.push(alloc, (key, id));
        id
    }

    fn intern_tlas<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) -> u32 {
        if let Some(id) = self.find_ty(SpvTyKey::Tlas) {
            return id;
        }
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_TYPE_ACCELERATION_STRUCTURE_KHR, &[id]);
        self.type_cache.push(alloc, (SpvTyKey::Tlas, id));
        id
    }

    fn intern_ray_query<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) -> u32 {
        if let Some(id) = self.find_ty(SpvTyKey::RayQuery) {
            return id;
        }
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_TYPE_RAY_QUERY_KHR, &[id]);
        self.type_cache.push(alloc, (SpvTyKey::RayQuery, id));
        id
    }

    fn intern_fn_ty<A: Allocator>(&mut self, ret: u32, params: &[u32], alloc: &BrandedAlloc<'id, A>) -> u32 {
        let id = self.fresh_id();
        let wc = (3 + params.len()) as u32;
        self.sec_types.push(alloc, (wc << 16) | u32::from(OP_TYPE_FUNCTION));
        self.sec_types.push(alloc, id);
        self.sec_types.push(alloc, ret);
        self.sec_types.extend_from_slice(alloc, params);
        id
    }

    fn intern_scalar<A: Allocator>(&mut self, s: Scalar, alloc: &BrandedAlloc<'id, A>) -> Result<u32, EmitError> {
        Ok(match s {
            Scalar::None => self.intern_void(alloc),
            Scalar::I1 => self.intern_bool(alloc),
            Scalar::I8 | Scalar::I16 | Scalar::I32 => self.intern_i32(alloc),
            Scalar::I64 => self.intern_int(64, 1, alloc),
            Scalar::F16 => self.intern_float(16, alloc),
            Scalar::F32 => self.intern_f32(alloc),
            Scalar::Tex2d => self.intern_image_2d(alloc),
            Scalar::Sampler => self.intern_sampler(alloc),
            Scalar::Tlas => self.intern_tlas(alloc),
            _ => return Err(EmitError::UnsupportedType { ty: Ty::scalar(s), target: TARGET }),
        })
    }

    fn intern_lir_ty<A: Allocator>(&mut self, ty: Ty, alloc: &BrandedAlloc<'id, A>) -> Result<u32, EmitError> {
        match ty.form() {
            Form::Scalar => self.intern_scalar(ty.elem(), alloc),
            Form::Vector => {
                let lanes = ty.lanes();
                if lanes != 2 && lanes != 4 {
                    return Err(EmitError::UnsupportedType { ty, target: TARGET });
                }
                let elem = self.intern_scalar(ty.elem(), alloc)?;
                Ok(self.intern_vec(elem, lanes, alloc))
            }
            _ => Err(EmitError::UnsupportedType { ty, target: TARGET }),
        }
    }

    fn find_const(&self, key: SpvConstKey) -> Option<u32> {
        self.const_cache.as_slice().iter().find(|(k, _)| *k == key).map(|(_, id)| *id)
    }

    fn intern_const_bool<A: Allocator>(&mut self, v: bool, alloc: &BrandedAlloc<'id, A>) -> u32 {
        let key = SpvConstKey::Bool(v);
        if let Some(id) = self.find_const(key) {
            return id;
        }
        let bty = self.intern_bool(alloc);
        let id = self.fresh_id();
        emit_inst_words(
            self.sec_types,
            alloc,
            if v { OP_CONSTANT_TRUE } else { OP_CONSTANT_FALSE },
            &[bty, id],
        );
        self.const_cache.push(alloc, (key, id));
        id
    }

    fn intern_const_u32<A: Allocator>(&mut self, v: u32, alloc: &BrandedAlloc<'id, A>) -> u32 {
        let key = SpvConstKey::U32(v);
        if let Some(id) = self.find_const(key) {
            return id;
        }
        let ty = self.intern_u32(alloc);
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_CONSTANT, &[ty, id, v]);
        self.const_cache.push(alloc, (key, id));
        id
    }

    fn intern_const_i32<A: Allocator>(&mut self, v: u32, alloc: &BrandedAlloc<'id, A>) -> u32 {
        let key = SpvConstKey::I32(v);
        if let Some(id) = self.find_const(key) {
            return id;
        }
        let ty = self.intern_i32(alloc);
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_CONSTANT, &[ty, id, v]);
        self.const_cache.push(alloc, (key, id));
        id
    }

    fn intern_const_u64<A: Allocator>(&mut self, v: u64, alloc: &BrandedAlloc<'id, A>) -> u32 {
        let key = SpvConstKey::U64(v);
        if let Some(id) = self.find_const(key) {
            return id;
        }
        let ty = self.intern_int(64, 1, alloc);
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_CONSTANT, &[ty, id, v as u32, (v >> 32) as u32]);
        self.const_cache.push(alloc, (key, id));
        id
    }

    fn intern_const_f32<A: Allocator>(&mut self, bits: u32, alloc: &BrandedAlloc<'id, A>) -> u32 {
        let key = SpvConstKey::F32(bits);
        if let Some(id) = self.find_const(key) {
            return id;
        }
        let ty = self.intern_f32(alloc);
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_CONSTANT, &[ty, id, bits]);
        self.const_cache.push(alloc, (key, id));
        id
    }

    fn intern_const_null<A: Allocator>(&mut self, ty_id: u32, alloc: &BrandedAlloc<'id, A>) -> u32 {
        let key = SpvConstKey::Null(ty_id);
        if let Some(id) = self.find_const(key) {
            return id;
        }
        let id = self.fresh_id();
        emit_inst_words(self.sec_types, alloc, OP_CONSTANT_NULL, &[ty_id, id]);
        self.const_cache.push(alloc, (key, id));
        id
    }

    fn load_val<A: Allocator>(&mut self, val: blaze_lir::Value, alloc: &BrandedAlloc<'id, A>) -> Result<u32, EmitError> {
        let ty = self.view.ty(val);
        let spv_ty = self.intern_lir_ty(ty, alloc)?;
        let var_id = self.val_vars[val.index()];
        if var_id == 0 {
            return Ok(self.intern_const_null(spv_ty, alloc));
        }
        let res = self.fresh_id();
        emit_inst_words(self.sec_body, alloc, OP_LOAD, &[spv_ty, res, var_id]);
        Ok(res)
    }

    fn store_val<A: Allocator>(&mut self, inst: u32, ssa_id: u32, alloc: &BrandedAlloc<'id, A>) {
        let var_id = self.val_vars[inst as usize];
        if var_id != 0 {
            emit_inst_words(self.sec_body, alloc, OP_STORE, &[var_id, ssa_id]);
        }
    }

    /// Resolves a pointer LIR value back to `(storage_class, root_var_id, is_struct_wrapped)`.
    fn resolve_ptr_var(&self, mut val: blaze_lir::Value) -> Option<(u32, u32, bool)> {
        for _ in 0..64 {
            let idx = val.index();
            if idx >= self.view.len() {
                return None;
            }
            match self.view.op(idx) {
                Op::SlotAddr => {
                    let mut o = self.view.operands(idx);
                    let slot = o.slot().index();
                    let sc = if SlotKind::from_byte(self.view.slots[slot].kind) == Some(SlotKind::WorkgroupShared) {
                        STORAGE_WORKGROUP
                    } else {
                        STORAGE_FUNCTION
                    };
                    return Some((sc, self.slot_vars[slot], false));
                }
                Op::Param => {
                    let sc = addr_space_to_spv(self.view.ty(val).addr_space());
                    let wrapped = sc != STORAGE_WORKGROUP;
                    return Some((sc, self.val_vars[idx], wrapped));
                }
                Op::AddrSpaceCast | Op::PtrAdd | Op::Freeze => {
                    let mut o = self.view.operands(idx);
                    val = o.value();
                }
                _ => return None,
            }
        }
        None
    }

    fn emit_moves<A: Allocator>(&mut self, range: crate::structurize::RangeU32, alloc: &BrandedAlloc<'id, A>) -> Result<(), EmitError> {
        let moves = self.cfg.edge_moves(range);
        if moves.is_empty() {
            return Ok(());
        }
        // Load all args before storing any param (exact parallel copy semantics!).
        let mut loaded = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, (u32, u32)>| {
            v.free(alloc);
        });
        for &m in moves {
            if self.view.ty(m.param).is_ptr() {
                continue;
            }
            let ssa = self.load_val(m.arg, alloc)?;
            loaded.push(alloc, (m.param.0, ssa));
        }
        for &(param, ssa) in loaded.as_slice() {
            self.store_val(param, ssa, alloc);
        }
        Ok(())
    }

    fn emit_stmt<A: Allocator>(&mut self, id: StmtId, alloc: &BrandedAlloc<'id, A>) -> Result<(), EmitError> {
        if self.cur_terminated {
            return Ok(());
        }
        match self.cfg.stmt(id) {
            Stmt::Nop => {}
            Stmt::Seq(range) => {
                for &child in self.cfg.seq(range) {
                    if self.cur_terminated {
                        break;
                    }
                    self.emit_stmt(child, alloc)?;
                }
            }
            Stmt::BasicBlock(block) => {
                let range = self.view.block(block);
                let params_end = self.view.params(block).end;
                let term = range.end.saturating_sub(1);
                for inst in params_end..term {
                    self.emit_inst(inst, alloc)?;
                }
            }
            Stmt::AssignParams(range) => {
                self.emit_moves(range, alloc)?;
            }
            Stmt::Block { target: _, body, after, has_multilevel_exit: _ } => {
                // Model structured `Block` via single-iteration selection/merge block:
                // `OpSelectionMerge %merge None` + `OpBranchConditional %true %body_lbl %merge`
                // so any `Break` targeting this scope branches directly to `%merge`!
                let body_lbl = self.fresh_id();
                let merge_lbl = self.fresh_id();
                let c_true = self.intern_const_bool(true, alloc);
                emit_inst_words(self.sec_body, alloc, OP_SELECTION_MERGE, &[merge_lbl, 0]);
                emit_inst_words(self.sec_body, alloc, OP_BRANCH_CONDITIONAL, &[c_true, body_lbl, merge_lbl]);

                emit_inst_words(self.sec_body, alloc, OP_LABEL, &[body_lbl]);
                self.cur_terminated = false;
                self.scopes.push(alloc, SpvScope { target_label: merge_lbl });
                self.emit_stmt(body, alloc)?;
                let _ = self.scopes.pop();
                if !self.cur_terminated {
                    emit_inst_words(self.sec_body, alloc, OP_BRANCH, &[merge_lbl]);
                }

                emit_inst_words(self.sec_body, alloc, OP_LABEL, &[merge_lbl]);
                self.cur_terminated = false;
                self.emit_stmt(after, alloc)?;
            }
            Stmt::Loop { header, body, has_multilevel_exit: _ } => {
                let hdr_lbl = self.fresh_id();
                let body_lbl = self.fresh_id();
                let cont_lbl = self.fresh_id();
                let merge_lbl = self.fresh_id();

                emit_inst_words(self.sec_body, alloc, OP_BRANCH, &[hdr_lbl]);
                emit_inst_words(self.sec_body, alloc, OP_LABEL, &[hdr_lbl]);
                emit_inst_words(self.sec_body, alloc, OP_LOOP_MERGE, &[merge_lbl, cont_lbl, 0]);
                emit_inst_words(self.sec_body, alloc, OP_BRANCH, &[body_lbl]);

                emit_inst_words(self.sec_body, alloc, OP_LABEL, &[body_lbl]);
                self.cur_terminated = false;
                self.scopes.push(alloc, SpvScope { target_label: cont_lbl });
                self.emit_stmt(body, alloc)?;
                let _ = self.scopes.pop();
                if !self.cur_terminated {
                    // Ramsey Loop semantics: fallthrough EXITS the loop (only Continue repeats!).
                    emit_inst_words(self.sec_body, alloc, OP_BRANCH, &[merge_lbl]);
                }

                emit_inst_words(self.sec_body, alloc, OP_LABEL, &[cont_lbl]);
                if self.fuel_var != 0 && self.fuel.is_some_and(|f| f.loop_needs_fuel(header)) {
                    let u32_ty = self.intern_u32(alloc);
                    let bool_ty = self.intern_bool(alloc);
                    let c0 = self.intern_const_u32(0, alloc);
                    let c1 = self.intern_const_u32(1, alloc);
                    let f0 = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_LOAD, &[u32_ty, f0, self.fuel_var]);
                    let f1 = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_I_SUB, &[u32_ty, f1, f0, c1]);
                    emit_inst_words(self.sec_body, alloc, OP_STORE, &[self.fuel_var, f1]);
                    let exhausted = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_I_EQUAL, &[bool_ty, exhausted, f1, c0]);
                    let exit_lbl = self.fresh_id();
                    let keep_lbl = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_SELECTION_MERGE, &[keep_lbl, 0]);
                    emit_inst_words(self.sec_body, alloc, OP_BRANCH_CONDITIONAL, &[exhausted, exit_lbl, keep_lbl]);

                    emit_inst_words(self.sec_body, alloc, OP_LABEL, &[exit_lbl]);
                    if self.conv == Conv::GpuDevice && self.fn_ret_ty_id != self.void_ty_id {
                        let nv = self.intern_const_null(self.fn_ret_ty_id, alloc);
                        emit_inst_words(self.sec_body, alloc, OP_RETURN_VALUE, &[nv]);
                    } else {
                        emit_inst_words(self.sec_body, alloc, OP_RETURN, &[]);
                    }

                    emit_inst_words(self.sec_body, alloc, OP_LABEL, &[keep_lbl]);
                    emit_inst_words(self.sec_body, alloc, OP_BRANCH, &[hdr_lbl]);
                } else {
                    emit_inst_words(self.sec_body, alloc, OP_BRANCH, &[hdr_lbl]);
                }

                emit_inst_words(self.sec_body, alloc, OP_LABEL, &[merge_lbl]);
                self.cur_terminated = false;
            }
            Stmt::If { cond, then_body, else_body } => {
                let cond_id = self.load_val(cond, alloc)?;
                let then_lbl = self.fresh_id();
                let else_lbl = self.fresh_id();
                let merge_lbl = self.fresh_id();

                emit_inst_words(self.sec_body, alloc, OP_SELECTION_MERGE, &[merge_lbl, 0]);
                emit_inst_words(self.sec_body, alloc, OP_BRANCH_CONDITIONAL, &[cond_id, then_lbl, else_lbl]);

                emit_inst_words(self.sec_body, alloc, OP_LABEL, &[then_lbl]);
                self.cur_terminated = false;
                self.emit_stmt(then_body, alloc)?;
                if !self.cur_terminated {
                    emit_inst_words(self.sec_body, alloc, OP_BRANCH, &[merge_lbl]);
                }

                emit_inst_words(self.sec_body, alloc, OP_LABEL, &[else_lbl]);
                self.cur_terminated = false;
                self.emit_stmt(else_body, alloc)?;
                if !self.cur_terminated {
                    emit_inst_words(self.sec_body, alloc, OP_BRANCH, &[merge_lbl]);
                }

                emit_inst_words(self.sec_body, alloc, OP_LABEL, &[merge_lbl]);
                self.cur_terminated = false;
            }
            Stmt::Switch { scrutinee, arms, default_body } => {
                let raw_scr_id = self.load_val(scrutinee, alloc)?;
                let scr_id = match self.view.ty(scrutinee).elem() {
                    Scalar::I1 => {
                        let i32_ty = self.intern_i32(alloc);
                        let c1 = self.intern_const_i32(1, alloc);
                        let c0 = self.intern_const_i32(0, alloc);
                        let sel = self.fresh_id();
                        emit_inst_words(self.sec_body, alloc, OP_SELECT, &[i32_ty, sel, raw_scr_id, c1, c0]);
                        sel
                    }
                    Scalar::I64 => {
                        let u32_ty = self.intern_u32(alloc);
                        let conv = self.fresh_id();
                        emit_inst_words(self.sec_body, alloc, OP_U_CONVERT, &[u32_ty, conv, raw_scr_id]);
                        conv
                    }
                    _ => raw_scr_id,
                };
                let arm_list = self.cfg.arms(arms);
                let merge_lbl = self.fresh_id();
                let def_lbl = self.fresh_id();

                let mut arm_lbls = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, (u32, StmtId)>| {
                    v.free(alloc);
                });
                let mut switch_ops = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| {
                    v.free(alloc);
                });
                switch_ops.push(alloc, scr_id);
                switch_ops.push(alloc, def_lbl);
                for arm in arm_list {
                    let lbl = self.fresh_id();
                    arm_lbls.push(alloc, (lbl, arm.body));
                    switch_ops.push(alloc, arm.value as u32);
                    switch_ops.push(alloc, lbl);
                }

                emit_inst_words(self.sec_body, alloc, OP_SELECTION_MERGE, &[merge_lbl, 0]);
                emit_inst_words(self.sec_body, alloc, OP_SWITCH, switch_ops.as_slice());

                for &(lbl, body) in arm_lbls.as_slice() {
                    emit_inst_words(self.sec_body, alloc, OP_LABEL, &[lbl]);
                    self.cur_terminated = false;
                    self.emit_stmt(body, alloc)?;
                    if !self.cur_terminated {
                        emit_inst_words(self.sec_body, alloc, OP_BRANCH, &[merge_lbl]);
                    }
                }

                emit_inst_words(self.sec_body, alloc, OP_LABEL, &[def_lbl]);
                self.cur_terminated = false;
                self.emit_stmt(default_body, alloc)?;
                if !self.cur_terminated {
                    emit_inst_words(self.sec_body, alloc, OP_BRANCH, &[merge_lbl]);
                }

                emit_inst_words(self.sec_body, alloc, OP_LABEL, &[merge_lbl]);
                self.cur_terminated = false;
            }
            Stmt::Jump { kind: _, depth, target: _, moves } => {
                self.emit_moves(moves, alloc)?;
                let idx = self.scopes.len().saturating_sub(1 + depth as usize);
                let dst_lbl = self.scopes.as_slice()[idx].target_label;
                emit_inst_words(self.sec_body, alloc, OP_BRANCH, &[dst_lbl]);
                self.cur_terminated = true;
            }
            Stmt::Return(range) => {
                let rets = self.cfg.returns(range);
                if self.conv == Conv::GpuDevice && !rets.is_empty() {
                    let v = self.load_val(rets[0], alloc)?;
                    emit_inst_words(self.sec_body, alloc, OP_RETURN_VALUE, &[v]);
                } else {
                    if !rets.is_empty() && self.out_var != 0 {
                        let v = self.load_val(rets[0], alloc)?;
                        emit_inst_words(self.sec_body, alloc, OP_STORE, &[self.out_var, v]);
                    }
                    emit_inst_words(self.sec_body, alloc, OP_RETURN, &[]);
                }
                self.cur_terminated = true;
            }
            Stmt::Discard => {
                emit_inst_words(self.sec_body, alloc, OP_TERMINATE_INVOCATION, &[]);
                self.cur_terminated = true;
            }
            Stmt::Trap(_) | Stmt::Unreachable => {
                emit_inst_words(self.sec_body, alloc, OP_UNREACHABLE, &[]);
                self.cur_terminated = true;
            }
        }
        Ok(())
    }

    fn emit_inst<A: Allocator>(&mut self, inst: usize, alloc: &BrandedAlloc<'id, A>) -> Result<(), EmitError> {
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
            | Op::Null => {}
            Op::Iconst => {
                let raw = o.imm();
                let cid = match ty.elem() {
                    Scalar::I1 => self.intern_const_bool((raw & 1) != 0, alloc),
                    Scalar::I64 => self.intern_const_u64(i64::from(raw as i32) as u64, alloc),
                    _ => self.intern_const_i32(raw, alloc),
                };
                self.store_val(id, cid, alloc);
            }
            Op::Fconst => {
                let bits = o.imm();
                let cid = self.intern_const_f32(bits, alloc);
                self.store_val(id, cid, alloc);
            }
            Op::Uninit => {}
            Op::Add | Op::Sub | Op::Mul | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::And
            | Op::Or | Op::Xor | Op::Shl | Op::Lshr | Op::Ashr | Op::Fadd | Op::Fsub | Op::Fmul
            | Op::Fdiv => {
                let (a, b) = (self.load_val(o.value(), alloc)?, self.load_val(o.value(), alloc)?);
                let spv_ty = self.intern_lir_ty(ty, alloc)?;
                let spv_op = match op {
                    Op::Add => OP_I_ADD,
                    Op::Sub => OP_I_SUB,
                    Op::Mul => OP_I_MUL,
                    Op::Udiv => OP_U_DIV,
                    Op::Sdiv => OP_S_DIV,
                    Op::Urem => OP_U_MOD,
                    Op::Srem => OP_S_REM,
                    Op::And => OP_BITWISE_AND,
                    Op::Or => OP_BITWISE_OR,
                    Op::Xor => OP_BITWISE_XOR,
                    Op::Shl => OP_SHIFT_LEFT_LOGICAL,
                    Op::Lshr => OP_SHIFT_RIGHT_LOGICAL,
                    Op::Ashr => OP_SHIFT_RIGHT_ARITHMETIC,
                    Op::Fadd => OP_F_ADD,
                    Op::Fsub => OP_F_SUB,
                    Op::Fmul => OP_F_MUL,
                    Op::Fdiv => OP_F_DIV,
                    _ => unreachable!(),
                };
                let res = self.fresh_id();
                emit_inst_words(self.sec_body, alloc, spv_op, &[spv_ty, res, a, b]);
                self.store_val(id, res, alloc);
            }
            Op::Neg | Op::Fneg | Op::Not => {
                let a = self.load_val(o.value(), alloc)?;
                let spv_ty = self.intern_lir_ty(ty, alloc)?;
                let spv_op = match op {
                    Op::Neg => OP_S_NEGATE,
                    Op::Fneg => OP_F_NEGATE,
                    Op::Not => {
                        if ty.elem() == Scalar::I1 { OP_LOGICAL_NOT } else { OP_NOT }
                    }
                    _ => unreachable!(),
                };
                let res = self.fresh_id();
                emit_inst_words(self.sec_body, alloc, spv_op, &[spv_ty, res, a]);
                self.store_val(id, res, alloc);
            }
            Op::Smin | Op::Smax | Op::Umin | Op::Umax | Op::FminNum | Op::FmaxNum | Op::Fminimum | Op::Fmaximum => {
                let (a, b) = (self.load_val(o.value(), alloc)?, self.load_val(o.value(), alloc)?);
                let spv_ty = self.intern_lir_ty(ty, alloc)?;
                let glsl_op = match op {
                    Op::Smin => GLSL_SMIN,
                    Op::Smax => GLSL_SMAX,
                    Op::Umin => GLSL_UMIN,
                    Op::Umax => GLSL_UMAX,
                    Op::FminNum | Op::Fminimum => GLSL_FMIN,
                    _ => GLSL_FMAX,
                };
                let res = self.fresh_id();
                emit_inst_words(self.sec_body, alloc, OP_EXT_INST, &[spv_ty, res, self.glsl_ext_id, glsl_op, a, b]);
                self.store_val(id, res, alloc);
            }
            Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil | Op::Ftrunc | Op::Nearest | Op::Fround => {
                let a = self.load_val(o.value(), alloc)?;
                let spv_ty = self.intern_lir_ty(ty, alloc)?;
                let glsl_op = match op {
                    Op::Fabs => GLSL_FABS,
                    Op::Sqrt => GLSL_SQRT,
                    Op::Floor => GLSL_FLOOR,
                    Op::Ceil => GLSL_CEIL,
                    Op::Ftrunc => GLSL_TRUNC,
                    Op::Nearest => GLSL_ROUND_EVEN,
                    Op::Fround => GLSL_ROUND,
                    _ => unreachable!(),
                };
                let res = self.fresh_id();
                emit_inst_words(self.sec_body, alloc, OP_EXT_INST, &[spv_ty, res, self.glsl_ext_id, glsl_op, a]);
                self.store_val(id, res, alloc);
            }
            Op::Fma | Op::Fmuladd => {
                let (a, b, c) = (
                    self.load_val(o.value(), alloc)?,
                    self.load_val(o.value(), alloc)?,
                    self.load_val(o.value(), alloc)?,
                );
                let spv_ty = self.intern_lir_ty(ty, alloc)?;
                let res = self.fresh_id();
                emit_inst_words(self.sec_body, alloc, OP_EXT_INST, &[spv_ty, res, self.glsl_ext_id, GLSL_FMA, a, b, c]);
                self.store_val(id, res, alloc);
            }
            Op::Icmp => {
                let cond = o.int_cond();
                let (a, b) = (self.load_val(o.value(), alloc)?, self.load_val(o.value(), alloc)?);
                let spv_ty = self.intern_lir_ty(ty, alloc)?;
                let spv_op = match cond {
                    IntCond::Eq => OP_I_EQUAL,
                    IntCond::Ne => OP_I_NOT_EQUAL,
                    IntCond::Slt => OP_S_LESS_THAN,
                    IntCond::Sle => OP_S_LESS_THAN_EQUAL,
                    IntCond::Sgt => OP_S_GREATER_THAN,
                    IntCond::Sge => OP_S_GREATER_THAN_EQUAL,
                    IntCond::Ult => OP_U_LESS_THAN,
                    IntCond::Ule => OP_U_LESS_THAN_EQUAL,
                    IntCond::Ugt => OP_U_GREATER_THAN,
                    IntCond::Uge => OP_U_GREATER_THAN_EQUAL,
                };
                let res = self.fresh_id();
                emit_inst_words(self.sec_body, alloc, spv_op, &[spv_ty, res, a, b]);
                self.store_val(id, res, alloc);
            }
            Op::Fcmp => {
                let cond = o.float_cond();
                let (a, b) = (self.load_val(o.value(), alloc)?, self.load_val(o.value(), alloc)?);
                let spv_ty = self.intern_lir_ty(ty, alloc)?;
                match cond {
                    FloatCond::False => {
                        let c = self.intern_const_bool(false, alloc);
                        self.store_val(id, c, alloc);
                    }
                    FloatCond::True => {
                        let c = self.intern_const_bool(true, alloc);
                        self.store_val(id, c, alloc);
                    }
                    _ => {
                        let spv_op = match cond {
                            FloatCond::Oeq | FloatCond::Ord => OP_F_ORD_EQUAL,
                            FloatCond::Ueq => OP_F_UNORD_EQUAL,
                            FloatCond::One => OP_F_ORD_NOT_EQUAL,
                            FloatCond::Une | FloatCond::Uno => OP_F_UNORD_NOT_EQUAL,
                            FloatCond::Olt => OP_F_ORD_LESS_THAN,
                            FloatCond::Ult => OP_F_UNORD_LESS_THAN,
                            FloatCond::Ole => OP_F_ORD_LESS_THAN_EQUAL,
                            FloatCond::Ule => OP_F_UNORD_LESS_THAN_EQUAL,
                            FloatCond::Ogt => OP_F_ORD_GREATER_THAN,
                            FloatCond::Ugt => OP_F_UNORD_GREATER_THAN,
                            FloatCond::Oge => OP_F_ORD_GREATER_THAN_EQUAL,
                            FloatCond::Uge => OP_F_UNORD_GREATER_THAN_EQUAL,
                            _ => unreachable!(),
                        };
                        let res = self.fresh_id();
                        emit_inst_words(self.sec_body, alloc, spv_op, &[spv_ty, res, a, b]);
                        self.store_val(id, res, alloc);
                    }
                }
            }
            Op::Select => {
                let (c, a, b) = (
                    self.load_val(o.value(), alloc)?,
                    self.load_val(o.value(), alloc)?,
                    self.load_val(o.value(), alloc)?,
                );
                let spv_ty = self.intern_lir_ty(ty, alloc)?;
                let res = self.fresh_id();
                emit_inst_words(self.sec_body, alloc, OP_SELECT, &[spv_ty, res, c, a, b]);
                self.store_val(id, res, alloc);
            }
            Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::SitoFp | Op::UitoFp
            | Op::FptoSi | Op::FptoUi | Op::Bitcast => {
                let src_val = o.value();
                let src_ty = self.view.ty(src_val);
                let a = self.load_val(src_val, alloc)?;
                let spv_ty = self.intern_lir_ty(ty, alloc)?;
                let src_spv_ty = self.intern_lir_ty(src_ty, alloc)?;
                if spv_ty == src_spv_ty {
                    self.store_val(id, a, alloc);
                } else {
                    let spv_op = match op {
                        Op::Zext => OP_U_CONVERT,
                        Op::Sext | Op::Trunc => OP_S_CONVERT,
                        Op::Fpext | Op::Fptrunc => OP_F_CONVERT,
                        Op::SitoFp => OP_CONVERT_S_TO_F,
                        Op::UitoFp => OP_CONVERT_U_TO_F,
                        Op::FptoSi => OP_CONVERT_F_TO_S,
                        Op::FptoUi => OP_CONVERT_F_TO_U,
                        Op::Bitcast => OP_BITCAST,
                        _ => unreachable!(),
                    };
                    let res = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, spv_op, &[spv_ty, res, a]);
                    self.store_val(id, res, alloc);
                }
            }
            Op::Freeze => {
                let a = self.load_val(o.value(), alloc)?;
                self.store_val(id, a, alloc);
            }
            Op::Load => {
                let (ptr, offset) = (o.value(), o.offset());
                if let Some(bplan) = self.bounds
                    && let Some(plan) = bplan.access(inst)
                {
                    self.emit_safe_load(id, ty, plan, bplan, alloc)?;
                } else {
                    let word_idx = (offset.max(0) as u32) / 4;
                    if let Some((sc, root_var, wrapped)) = self.resolve_ptr_var(ptr) {
                        let u32_ty = self.intern_u32(alloc);
                        let elem_ptr_ty = self.intern_ptr(sc, u32_ty, alloc);
                        let idx_c = self.intern_const_u32(word_idx, alloc);
                        let gep = self.fresh_id();
                        if wrapped {
                            let zero_c = self.intern_const_u32(0, alloc);
                            emit_inst_words(self.sec_body, alloc, OP_ACCESS_CHAIN, &[elem_ptr_ty, gep, root_var, zero_c, idx_c]);
                        } else {
                            emit_inst_words(self.sec_body, alloc, OP_ACCESS_CHAIN, &[elem_ptr_ty, gep, root_var, idx_c]);
                        }
                        let raw = self.fresh_id();
                        emit_inst_words(self.sec_body, alloc, OP_LOAD, &[u32_ty, raw, gep]);
                        let spv_ty = self.intern_lir_ty(ty, alloc)?;
                        let val_id = if spv_ty == u32_ty {
                            raw
                        } else {
                            let bc = self.fresh_id();
                            emit_inst_words(self.sec_body, alloc, OP_BITCAST, &[spv_ty, bc, raw]);
                            bc
                        };
                        self.store_val(id, val_id, alloc);
                    }
                }
            }
            Op::Store => {
                let (val, ptr, offset) = (o.value(), o.value(), o.offset());
                if let Some(bplan) = self.bounds
                    && let Some(plan) = bplan.access(inst)
                {
                    self.emit_safe_store(val, plan, bplan, alloc)?;
                } else {
                    let word_idx = (offset.max(0) as u32) / 4;
                    if let Some((sc, root_var, wrapped)) = self.resolve_ptr_var(ptr) {
                        let u32_ty = self.intern_u32(alloc);
                        let elem_ptr_ty = self.intern_ptr(sc, u32_ty, alloc);
                        let idx_c = self.intern_const_u32(word_idx, alloc);
                        let gep = self.fresh_id();
                        if wrapped {
                            let zero_c = self.intern_const_u32(0, alloc);
                            emit_inst_words(self.sec_body, alloc, OP_ACCESS_CHAIN, &[elem_ptr_ty, gep, root_var, zero_c, idx_c]);
                        } else {
                            emit_inst_words(self.sec_body, alloc, OP_ACCESS_CHAIN, &[elem_ptr_ty, gep, root_var, idx_c]);
                        }
                        let ssa = self.load_val(val, alloc)?;
                        let val_spv_ty = self.intern_lir_ty(self.view.ty(val), alloc)?;
                        let raw = if val_spv_ty == u32_ty {
                            ssa
                        } else {
                            let bc = self.fresh_id();
                            emit_inst_words(self.sec_body, alloc, OP_BITCAST, &[u32_ty, bc, ssa]);
                            bc
                        };
                        emit_inst_words(self.sec_body, alloc, OP_STORE, &[gep, raw]);
                    }
                }
            }
            Op::Splat => {
                let s = self.load_val(o.value(), alloc)?;
                let spv_ty = self.intern_lir_ty(ty, alloc)?;
                let lanes = ty.lanes();
                let res = self.fresh_id();
                let mut ops = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
                ops.push(alloc, spv_ty);
                ops.push(alloc, res);
                for _ in 0..lanes {
                    ops.push(alloc, s);
                }
                emit_inst_words(self.sec_body, alloc, OP_COMPOSITE_CONSTRUCT, ops.as_slice());
                self.store_val(id, res, alloc);
            }
            Op::Extract => {
                let vec = self.load_val(o.value(), alloc)?;
                let lane = o.imm();
                let spv_ty = self.intern_lir_ty(ty, alloc)?;
                let res = self.fresh_id();
                emit_inst_words(self.sec_body, alloc, OP_COMPOSITE_EXTRACT, &[spv_ty, res, vec, lane]);
                self.store_val(id, res, alloc);
            }
            Op::Insert => {
                let vec = self.load_val(o.value(), alloc)?;
                let val = self.load_val(o.value(), alloc)?;
                let lane = o.imm();
                let spv_ty = self.intern_lir_ty(ty, alloc)?;
                let res = self.fresh_id();
                emit_inst_words(self.sec_body, alloc, OP_COMPOSITE_INSERT, &[spv_ty, res, val, vec, lane]);
                self.store_val(id, res, alloc);
            }

            // ---- GPU Ops (`148..=155`) ----
            Op::GpuBarrier => {
                let bits = o.imm();
                let exec_scope = if (bits & gpu_barrier::SCOPE_WORKGROUP) != 0 { 2u32 } else { 3u32 };
                let mut sem = 0x8u32; // AcquireRelease
                if (bits & gpu_barrier::MEM_SHARED) != 0 {
                    sem |= 0x100; // WorkgroupMemory
                }
                if (bits & gpu_barrier::MEM_GLOBAL) != 0 {
                    sem |= 0x40; // UniformMemory
                }
                let c_exec = self.intern_const_u32(exec_scope, alloc);
                let c_mem = self.intern_const_u32(exec_scope, alloc);
                let c_sem = self.intern_const_u32(sem, alloc);
                emit_inst_words(self.sec_body, alloc, OP_CONTROL_BARRIER, &[c_exec, c_mem, c_sem]);
            }
            Op::SubgroupOp => {
                let raw = o.imm();
                let vals = o.values();
                let kind = SubgroupKind::from_word(raw)
                    .ok_or(EmitError::InvalidOperand { inst: id, what: "unknown SubgroupKind" })?;
                let mut it = vals.iter();
                let spv_ty = self.intern_lir_ty(ty, alloc)?;
                let c_scope = self.intern_const_u32(3, alloc); // Scope::Subgroup = 3
                let res = self.fresh_id();
                match kind {
                    SubgroupKind::Ballot => {
                        let pred = self.load_val(it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "ballot pred" })?, alloc)?;
                        let u32_ty = self.intern_u32(alloc);
                        let uvec4_ty = self.intern_vec(u32_ty, 4, alloc);
                        let raw_bal = self.fresh_id();
                        emit_inst_words(self.sec_body, alloc, OP_GROUP_NON_UNIFORM_BALLOT, &[uvec4_ty, raw_bal, c_scope, pred]);
                        let lo = self.fresh_id();
                        emit_inst_words(self.sec_body, alloc, OP_COMPOSITE_EXTRACT, &[u32_ty, lo, raw_bal, 0]);
                        if ty == Ty::I64 {
                            emit_inst_words(self.sec_body, alloc, OP_U_CONVERT, &[spv_ty, res, lo]);
                        } else {
                            emit_inst_words(self.sec_body, alloc, OP_BITCAST, &[spv_ty, res, lo]);
                        }
                    }
                    SubgroupKind::Shuffle => {
                        let x = self.load_val(it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "shuffle val" })?, alloc)?;
                        let lane = self.load_val(it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "shuffle lane" })?, alloc)?;
                        emit_inst_words(self.sec_body, alloc, OP_GROUP_NON_UNIFORM_SHUFFLE, &[spv_ty, res, c_scope, x, lane]);
                    }
                    SubgroupKind::ShuffleXor => {
                        let x = self.load_val(it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "shuffle_xor val" })?, alloc)?;
                        let mask = self.load_val(it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "shuffle_xor mask" })?, alloc)?;
                        emit_inst_words(self.sec_body, alloc, OP_GROUP_NON_UNIFORM_SHUFFLE_XOR, &[spv_ty, res, c_scope, x, mask]);
                    }
                    SubgroupKind::ReduceAdd | SubgroupKind::PrefixAdd => {
                        let x = self.load_val(it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "reduce val" })?, alloc)?;
                        let group_op = if kind == SubgroupKind::ReduceAdd { 0u32 /* Reduce */ } else { 1u32 /* InclusiveScan */ };
                        let spv_op = if ty.elem().is_float() { OP_GROUP_NON_UNIFORM_F_ADD } else { OP_GROUP_NON_UNIFORM_I_ADD };
                        emit_inst_words(self.sec_body, alloc, spv_op, &[spv_ty, res, c_scope, group_op, x]);
                    }
                    SubgroupKind::ReduceMin => {
                        let x = self.load_val(it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "reduce_min val" })?, alloc)?;
                        let spv_op = if ty.elem().is_float() { OP_GROUP_NON_UNIFORM_F_MIN } else { OP_GROUP_NON_UNIFORM_S_MIN };
                        emit_inst_words(self.sec_body, alloc, spv_op, &[spv_ty, res, c_scope, 0, x]);
                    }
                    SubgroupKind::ReduceMax => {
                        let x = self.load_val(it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "reduce_max val" })?, alloc)?;
                        let spv_op = if ty.elem().is_float() { OP_GROUP_NON_UNIFORM_F_MAX } else { OP_GROUP_NON_UNIFORM_S_MAX };
                        emit_inst_words(self.sec_body, alloc, spv_op, &[spv_ty, res, c_scope, 0, x]);
                    }
                    SubgroupKind::BroadcastFirst => {
                        let x = self.load_val(it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "broadcast_first val" })?, alloc)?;
                        emit_inst_words(self.sec_body, alloc, OP_GROUP_NON_UNIFORM_BROADCAST_FIRST, &[spv_ty, res, c_scope, x]);
                    }
                    SubgroupKind::Elect => {
                        emit_inst_words(self.sec_body, alloc, OP_GROUP_NON_UNIFORM_ELECT, &[spv_ty, res, c_scope]);
                    }
                }
                self.store_val(id, res, alloc);
            }
            Op::GpuBuiltin => {
                let raw = o.imm();
                let kind = GpuBuiltinKind::from_word(raw)
                    .ok_or(EmitError::InvalidOperand { inst: id, what: "unknown GpuBuiltinKind" })?;
                let bvar = self.builtin_vars[kind as usize];
                if bvar == 0 {
                    return Err(EmitError::UnsupportedOp { inst: id, op, target: TARGET });
                }
                let spv_ty = self.intern_lir_ty(ty, alloc)?;
                match kind {
                    GpuBuiltinKind::GlobalId | GpuBuiltinKind::LocalId | GpuBuiltinKind::WorkgroupId => {
                        let u32_ty = self.intern_u32(alloc);
                        let uvec3_ty = self.intern_vec(u32_ty, 3, alloc);
                        let raw_v = self.fresh_id();
                        emit_inst_words(self.sec_body, alloc, OP_LOAD, &[uvec3_ty, raw_v, bvar]);
                        let i32_ty = self.intern_i32(alloc);
                        if ty.form() == Form::Vector && ty.lanes() == 4 {
                            let x = self.fresh_id();
                            let y = self.fresh_id();
                            let z = self.fresh_id();
                            emit_inst_words(self.sec_body, alloc, OP_COMPOSITE_EXTRACT, &[u32_ty, x, raw_v, 0]);
                            emit_inst_words(self.sec_body, alloc, OP_COMPOSITE_EXTRACT, &[u32_ty, y, raw_v, 1]);
                            emit_inst_words(self.sec_body, alloc, OP_COMPOSITE_EXTRACT, &[u32_ty, z, raw_v, 2]);
                            let ix = self.fresh_id();
                            let iy = self.fresh_id();
                            let iz = self.fresh_id();
                            emit_inst_words(self.sec_body, alloc, OP_BITCAST, &[i32_ty, ix, x]);
                            emit_inst_words(self.sec_body, alloc, OP_BITCAST, &[i32_ty, iy, y]);
                            emit_inst_words(self.sec_body, alloc, OP_BITCAST, &[i32_ty, iz, z]);
                            let zero = self.intern_const_i32(0, alloc);
                            let res = self.fresh_id();
                            emit_inst_words(self.sec_body, alloc, OP_COMPOSITE_CONSTRUCT, &[spv_ty, res, ix, iy, iz, zero]);
                            self.store_val(id, res, alloc);
                        } else {
                            let x = self.fresh_id();
                            emit_inst_words(self.sec_body, alloc, OP_COMPOSITE_EXTRACT, &[u32_ty, x, raw_v, 0]);
                            let res = self.fresh_id();
                            emit_inst_words(self.sec_body, alloc, OP_BITCAST, &[spv_ty, res, x]);
                            self.store_val(id, res, alloc);
                        }
                    }
                    GpuBuiltinKind::SubgroupId
                    | GpuBuiltinKind::SubgroupLane
                    | GpuBuiltinKind::VertexId
                    | GpuBuiltinKind::InstanceId => {
                        let u32_ty = self.intern_u32(alloc);
                        let raw_v = self.fresh_id();
                        emit_inst_words(self.sec_body, alloc, OP_LOAD, &[u32_ty, raw_v, bvar]);
                        let res = self.fresh_id();
                        emit_inst_words(self.sec_body, alloc, OP_BITCAST, &[spv_ty, res, raw_v]);
                        self.store_val(id, res, alloc);
                    }
                    GpuBuiltinKind::FragCoord | GpuBuiltinKind::FrontFacing => {
                        let res = self.fresh_id();
                        emit_inst_words(self.sec_body, alloc, OP_LOAD, &[spv_ty, res, bvar]);
                        self.store_val(id, res, alloc);
                    }
                }
            }
            Op::GpuDeriv => {
                let raw = o.imm();
                let val = self.load_val(o.value(), alloc)?;
                let kind = GpuDerivKind::from_word(raw)
                    .ok_or(EmitError::InvalidOperand { inst: id, what: "unknown GpuDerivKind" })?;
                let spv_ty = self.intern_lir_ty(ty, alloc)?;
                let spv_op = match kind {
                    GpuDerivKind::Dpdx => OP_DPDX,
                    GpuDerivKind::Dpdy => OP_DPDY,
                    GpuDerivKind::Fwidth => OP_FWIDTH,
                    GpuDerivKind::DpdxFine => OP_DPDX_FINE,
                    GpuDerivKind::DpdyFine => OP_DPDY_FINE,
                    GpuDerivKind::FwidthFine => OP_FWIDTH_FINE,
                };
                let res = self.fresh_id();
                emit_inst_words(self.sec_body, alloc, spv_op, &[spv_ty, res, val]);
                self.store_val(id, res, alloc);
            }
            Op::TexSample => {
                let raw = o.imm();
                let tex = o.value();
                let samp = o.value();
                let coords = o.values();
                let kind = TexSampleKind::from_word(raw)
                    .ok_or(EmitError::InvalidOperand { inst: id, what: "unknown TexSampleKind" })?;
                let mut it = coords.iter();
                let uv = self.load_val(it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "tex coord" })?, alloc)?;
                let spv_ty = self.intern_lir_ty(ty, alloc)?;
                let img_ty = self.intern_image_2d(alloc);
                let img_val = self.fresh_id();
                emit_inst_words(self.sec_body, alloc, OP_LOAD, &[img_ty, img_val, self.val_vars[tex.index()]]);
                let res = self.fresh_id();
                if kind == TexSampleKind::Load {
                    let c0 = self.intern_const_i32(0, alloc);
                    // OpImageFetch %v4f32 %res %img %coord Lod(0x2) %0
                    emit_inst_words(self.sec_body, alloc, OP_IMAGE_FETCH, &[spv_ty, res, img_val, uv, 0x2, c0]);
                } else {
                    let samp_ty = self.intern_sampler(alloc);
                    let samp_val = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_LOAD, &[samp_ty, samp_val, self.val_vars[samp.index()]]);
                    let si_ty = self.intern_sampled_image(img_ty, alloc);
                    let si_val = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_SAMPLED_IMAGE, &[si_ty, si_val, img_val, samp_val]);
                    match kind {
                        TexSampleKind::Implicit => {
                            emit_inst_words(self.sec_body, alloc, OP_IMAGE_SAMPLE_IMPLICIT_LOD, &[spv_ty, res, si_val, uv]);
                        }
                        TexSampleKind::Lod => {
                            let lod = self.load_val(it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "tex lod" })?, alloc)?;
                            emit_inst_words(self.sec_body, alloc, OP_IMAGE_SAMPLE_EXPLICIT_LOD, &[spv_ty, res, si_val, uv, 0x2, lod]);
                        }
                        TexSampleKind::Grad => {
                            let dx = self.load_val(it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "tex ddx" })?, alloc)?;
                            let dy = self.load_val(it.next().ok_or(EmitError::InvalidOperand { inst: id, what: "tex ddy" })?, alloc)?;
                            emit_inst_words(self.sec_body, alloc, OP_IMAGE_SAMPLE_EXPLICIT_LOD, &[spv_ty, res, si_val, uv, 0x4, dx, dy]);
                        }
                        TexSampleKind::Load => unreachable!(),
                    }
                }
                self.store_val(id, res, alloc);
            }
            Op::RayQuery => {
                let raw = o.imm();
                let args = o.values();
                let kind = RayQueryKind::from_word(raw)
                    .ok_or(EmitError::InvalidOperand { inst: id, what: "unknown RayQueryKind" })?;
                let tlas = args.iter().next().ok_or(EmitError::InvalidOperand { inst: id, what: "ray_query tlas" })?;
                let rq_ty = self.intern_ray_query(alloc);
                let rq_ptr_ty = self.intern_ptr(STORAGE_FUNCTION, rq_ty, alloc);
                let rq_var = self.fresh_id();
                emit_inst_words(self.sec_func_vars, alloc, OP_VARIABLE, &[rq_ptr_ty, rq_var, STORAGE_FUNCTION]);

                let tlas_ty = self.intern_tlas(alloc);
                let tlas_val = self.fresh_id();
                emit_inst_words(self.sec_body, alloc, OP_LOAD, &[tlas_ty, tlas_val, self.val_vars[tlas.index()]]);

                let u32_ty = self.intern_u32(alloc);
                let f32_ty = self.intern_f32(alloc);
                let fvec3_ty = self.intern_vec(f32_ty, 3, alloc);
                let c_flags = self.intern_const_u32(if kind == RayQueryKind::Occluded { 4 } else { 0 }, alloc);
                let c_mask = self.intern_const_u32(0xff, alloc);
                let c_origin = self.intern_const_null(fvec3_ty, alloc);
                let c_tmin = self.intern_const_f32(0.001f32.to_bits(), alloc);
                let c_dir = {
                    let f0 = self.intern_const_f32(0.0f32.to_bits(), alloc);
                    let f1 = self.intern_const_f32(1.0f32.to_bits(), alloc);
                    let id_d = self.fresh_id();
                    emit_inst_words(self.sec_types, alloc, OP_CONSTANT_COMPOSITE, &[fvec3_ty, id_d, f0, f0, f1]);
                    id_d
                };
                let c_tmax = self.intern_const_f32(1.0e6f32.to_bits(), alloc);
                emit_inst_words(
                    self.sec_body,
                    alloc,
                    OP_RAY_QUERY_INITIALIZE_KHR,
                    &[rq_var, tlas_val, c_flags, c_mask, c_origin, c_tmin, c_dir, c_tmax],
                );
                let bool_ty = self.intern_bool(alloc);
                let _proceed = {
                    let pid = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_RAY_QUERY_PROCEED_KHR, &[bool_ty, pid, rq_var]);
                    pid
                };
                let c_committed = self.intern_const_u32(1, alloc); // RayQueryCommittedIntersectionKHR
                let res = self.fresh_id();
                match kind {
                    RayQueryKind::Occluded => {
                        let itype = self.fresh_id();
                        emit_inst_words(
                            self.sec_body,
                            alloc,
                            OP_RAY_QUERY_GET_INTERSECTION_TYPE_KHR,
                            &[u32_ty, itype, rq_var, c_committed],
                        );
                        let c0 = self.intern_const_u32(0, alloc);
                        emit_inst_words(self.sec_body, alloc, OP_I_NOT_EQUAL, &[bool_ty, res, itype, c0]);
                    }
                    RayQueryKind::Trace => {
                        emit_inst_words(
                            self.sec_body,
                            alloc,
                            OP_RAY_QUERY_GET_INTERSECTION_T_KHR,
                            &[f32_ty, res, rq_var, c_committed],
                        );
                    }
                }
                self.store_val(id, res, alloc);
            }
            other => {
                return Err(EmitError::UnsupportedOp { inst: id, op: other, target: TARGET });
            }
        }
        Ok(())
    }

    fn resolve_plan_root(&self, root: PtrRoot) -> Option<(u32, u32, bool)> {
        match root {
            PtrRoot::Slot { slot, is_shared, .. } => {
                let sc = if is_shared { STORAGE_WORKGROUP } else { STORAGE_FUNCTION };
                Some((sc, self.slot_vars[slot as usize], false))
            }
            PtrRoot::Param { inst, space, .. } => {
                let sc = addr_space_to_spv(space);
                let wrapped = sc != STORAGE_WORKGROUP;
                let var = self.val_vars[inst as usize];
                (var != 0).then_some((sc, var, wrapped))
            }
        }
    }

    fn emit_spv_raw_word_index<A: Allocator>(
        &mut self,
        plan: MemAccessPlan,
        bplan: &BoundsPlan<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<u32, EmitError> {
        let u32_ty = self.intern_u32(alloc);
        let dyn_offs = bplan.dyn_offsets(plan.dyn_offsets);
        if dyn_offs.is_empty() {
            let word_idx = (plan.const_byte_offset.max(0) as u32) / 4;
            return Ok(self.intern_const_u32(word_idx, alloc));
        }

        let mut acc: Option<u32> = None;
        for &dv in dyn_offs {
            let raw_v = self.load_val(dv, alloc)?;
            let dv_ty = self.view.ty(dv);
            let as_u32 = if dv_ty.elem() == Scalar::I64 {
                let cvt = self.fresh_id();
                emit_inst_words(self.sec_body, alloc, OP_U_CONVERT, &[u32_ty, cvt, raw_v]);
                cvt
            } else {
                let bc = self.fresh_id();
                emit_inst_words(self.sec_body, alloc, OP_BITCAST, &[u32_ty, bc, raw_v]);
                bc
            };
            acc = Some(match acc {
                None => as_u32,
                Some(prev) => {
                    let sum = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_I_ADD, &[u32_ty, sum, prev, as_u32]);
                    sum
                }
            });
        }
        let mut byte_off = acc.unwrap_or_else(|| self.intern_const_u32(0, alloc));
        if plan.const_byte_offset != 0 {
            let c_off = self.intern_const_u32(plan.const_byte_offset as u32, alloc);
            let sum = self.fresh_id();
            emit_inst_words(self.sec_body, alloc, OP_I_ADD, &[u32_ty, sum, byte_off, c_off]);
            byte_off = sum;
        }
        let c2 = self.intern_const_u32(2, alloc);
        let word_idx = self.fresh_id();
        emit_inst_words(self.sec_body, alloc, OP_SHIFT_RIGHT_LOGICAL, &[u32_ty, word_idx, byte_off, c2]);
        Ok(word_idx)
    }

    fn emit_safe_load<A: Allocator>(
        &mut self,
        id: u32,
        ty: Ty,
        plan: MemAccessPlan,
        bplan: &BoundsPlan<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), EmitError> {
        let Some((sc, root_var, wrapped)) = self.resolve_plan_root(plan.root) else {
            return Ok(());
        };
        let u32_ty = self.intern_u32(alloc);
        let elem_ptr_ty = self.intern_ptr(sc, u32_ty, alloc);
        let spv_ty = self.intern_lir_ty(ty, alloc)?;
        let raw_idx = self.emit_spv_raw_word_index(plan, bplan, alloc)?;

        match plan.action {
            BoundsAction::ProvenInBounds => {
                let gep = self.fresh_id();
                if wrapped {
                    let zero_c = self.intern_const_u32(0, alloc);
                    emit_inst_words(self.sec_body, alloc, OP_ACCESS_CHAIN, &[elem_ptr_ty, gep, root_var, zero_c, raw_idx]);
                } else {
                    emit_inst_words(self.sec_body, alloc, OP_ACCESS_CHAIN, &[elem_ptr_ty, gep, root_var, raw_idx]);
                }
                let raw = self.fresh_id();
                emit_inst_words(self.sec_body, alloc, OP_LOAD, &[u32_ty, raw, gep]);
                let val_id = if spv_ty == u32_ty {
                    raw
                } else {
                    let bc = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_BITCAST, &[spv_ty, bc, raw]);
                    bc
                };
                self.store_val(id, val_id, alloc);
            }
            BoundsAction::ClampStatic { len_bytes } => {
                let max_word = match plan.root {
                    PtrRoot::Slot { size_bytes, .. } => size_bytes.div_ceil(4).max(1) - 1,
                    PtrRoot::Param { space: AddrSpace::Shared, .. } => ((len_bytes / 4).max(1) - 1).min(255),
                    PtrRoot::Param { .. } => (len_bytes / 4).max(1) - 1,
                };
                let c_max = self.intern_const_u32(max_word, alloc);
                let safe_idx = self.fresh_id();
                emit_inst_words(
                    self.sec_body,
                    alloc,
                    OP_EXT_INST,
                    &[u32_ty, safe_idx, self.glsl_ext_id, GLSL_UMIN, raw_idx, c_max],
                );
                let gep = self.fresh_id();
                if wrapped {
                    let zero_c = self.intern_const_u32(0, alloc);
                    emit_inst_words(self.sec_body, alloc, OP_ACCESS_CHAIN, &[elem_ptr_ty, gep, root_var, zero_c, safe_idx]);
                } else {
                    emit_inst_words(self.sec_body, alloc, OP_ACCESS_CHAIN, &[elem_ptr_ty, gep, root_var, safe_idx]);
                }
                let raw = self.fresh_id();
                emit_inst_words(self.sec_body, alloc, OP_LOAD, &[u32_ty, raw, gep]);
                let val_id = if spv_ty == u32_ty {
                    raw
                } else {
                    let bc = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_BITCAST, &[spv_ty, bc, raw]);
                    bc
                };
                self.store_val(id, val_id, alloc);
            }
            BoundsAction::ClampDynamic => {
                if wrapped {
                    // Initialize output to zero first so empty buffers deterministically yield 0.
                    let zero_val = self.intern_const_null(spv_ty, alloc);
                    self.store_val(id, zero_val, alloc);

                    let bool_ty = self.intern_bool(alloc);
                    let c0 = self.intern_const_u32(0, alloc);
                    let c1 = self.intern_const_u32(1, alloc);
                    let arr_len = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_ARRAY_LENGTH, &[u32_ty, arr_len, root_var, 0]);
                    let max1 = self.fresh_id();
                    emit_inst_words(
                        self.sec_body,
                        alloc,
                        OP_EXT_INST,
                        &[u32_ty, max1, self.glsl_ext_id, GLSL_UMAX, arr_len, c1],
                    );
                    let last = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_I_SUB, &[u32_ty, last, max1, c1]);
                    let safe_idx = self.fresh_id();
                    emit_inst_words(
                        self.sec_body,
                        alloc,
                        OP_EXT_INST,
                        &[u32_ty, safe_idx, self.glsl_ext_id, GLSL_UMIN, raw_idx, last],
                    );
                    let non_empty = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_U_GREATER_THAN, &[bool_ty, non_empty, arr_len, c0]);

                    let ok_lbl = self.fresh_id();
                    let merge_lbl = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_SELECTION_MERGE, &[merge_lbl, 0]);
                    emit_inst_words(self.sec_body, alloc, OP_BRANCH_CONDITIONAL, &[non_empty, ok_lbl, merge_lbl]);

                    emit_inst_words(self.sec_body, alloc, OP_LABEL, &[ok_lbl]);
                    let gep = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_ACCESS_CHAIN, &[elem_ptr_ty, gep, root_var, c0, safe_idx]);
                    let raw = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_LOAD, &[u32_ty, raw, gep]);
                    let val_id = if spv_ty == u32_ty {
                        raw
                    } else {
                        let bc = self.fresh_id();
                        emit_inst_words(self.sec_body, alloc, OP_BITCAST, &[spv_ty, bc, raw]);
                        bc
                    };
                    self.store_val(id, val_id, alloc);
                    emit_inst_words(self.sec_body, alloc, OP_BRANCH, &[merge_lbl]);

                    emit_inst_words(self.sec_body, alloc, OP_LABEL, &[merge_lbl]);
                    self.cur_terminated = false;
                } else {
                    let c_max = self.intern_const_u32(255, alloc);
                    let safe_idx = self.fresh_id();
                    emit_inst_words(
                        self.sec_body,
                        alloc,
                        OP_EXT_INST,
                        &[u32_ty, safe_idx, self.glsl_ext_id, GLSL_UMIN, raw_idx, c_max],
                    );
                    let gep = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_ACCESS_CHAIN, &[elem_ptr_ty, gep, root_var, safe_idx]);
                    let raw = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_LOAD, &[u32_ty, raw, gep]);
                    let val_id = if spv_ty == u32_ty {
                        raw
                    } else {
                        let bc = self.fresh_id();
                        emit_inst_words(self.sec_body, alloc, OP_BITCAST, &[spv_ty, bc, raw]);
                        bc
                    };
                    self.store_val(id, val_id, alloc);
                }
            }
        }
        Ok(())
    }

    fn emit_safe_store<A: Allocator>(
        &mut self,
        val: blaze_lir::Value,
        plan: MemAccessPlan,
        bplan: &BoundsPlan<'_>,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), EmitError> {
        let Some((sc, root_var, wrapped)) = self.resolve_plan_root(plan.root) else {
            return Ok(());
        };
        let u32_ty = self.intern_u32(alloc);
        let elem_ptr_ty = self.intern_ptr(sc, u32_ty, alloc);
        let raw_idx = self.emit_spv_raw_word_index(plan, bplan, alloc)?;
        let ssa = self.load_val(val, alloc)?;
        let val_spv_ty = self.intern_lir_ty(self.view.ty(val), alloc)?;
        let raw_val = if val_spv_ty == u32_ty {
            ssa
        } else {
            let bc = self.fresh_id();
            emit_inst_words(self.sec_body, alloc, OP_BITCAST, &[u32_ty, bc, ssa]);
            bc
        };

        match plan.action {
            BoundsAction::ProvenInBounds => {
                let gep = self.fresh_id();
                if wrapped {
                    let zero_c = self.intern_const_u32(0, alloc);
                    emit_inst_words(self.sec_body, alloc, OP_ACCESS_CHAIN, &[elem_ptr_ty, gep, root_var, zero_c, raw_idx]);
                } else {
                    emit_inst_words(self.sec_body, alloc, OP_ACCESS_CHAIN, &[elem_ptr_ty, gep, root_var, raw_idx]);
                }
                emit_inst_words(self.sec_body, alloc, OP_STORE, &[gep, raw_val]);
            }
            BoundsAction::ClampStatic { len_bytes } => {
                let max_word = match plan.root {
                    PtrRoot::Slot { size_bytes, .. } => size_bytes.div_ceil(4).max(1) - 1,
                    PtrRoot::Param { space: AddrSpace::Shared, .. } => ((len_bytes / 4).max(1) - 1).min(255),
                    PtrRoot::Param { .. } => (len_bytes / 4).max(1) - 1,
                };
                let c_max = self.intern_const_u32(max_word, alloc);
                let safe_idx = self.fresh_id();
                emit_inst_words(
                    self.sec_body,
                    alloc,
                    OP_EXT_INST,
                    &[u32_ty, safe_idx, self.glsl_ext_id, GLSL_UMIN, raw_idx, c_max],
                );
                let gep = self.fresh_id();
                if wrapped {
                    let zero_c = self.intern_const_u32(0, alloc);
                    emit_inst_words(self.sec_body, alloc, OP_ACCESS_CHAIN, &[elem_ptr_ty, gep, root_var, zero_c, safe_idx]);
                } else {
                    emit_inst_words(self.sec_body, alloc, OP_ACCESS_CHAIN, &[elem_ptr_ty, gep, root_var, safe_idx]);
                }
                emit_inst_words(self.sec_body, alloc, OP_STORE, &[gep, raw_val]);
            }
            BoundsAction::ClampDynamic => {
                if wrapped {
                    let bool_ty = self.intern_bool(alloc);
                    let c0 = self.intern_const_u32(0, alloc);
                    let c1 = self.intern_const_u32(1, alloc);
                    let arr_len = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_ARRAY_LENGTH, &[u32_ty, arr_len, root_var, 0]);
                    let max1 = self.fresh_id();
                    emit_inst_words(
                        self.sec_body,
                        alloc,
                        OP_EXT_INST,
                        &[u32_ty, max1, self.glsl_ext_id, GLSL_UMAX, arr_len, c1],
                    );
                    let last = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_I_SUB, &[u32_ty, last, max1, c1]);
                    let safe_idx = self.fresh_id();
                    emit_inst_words(
                        self.sec_body,
                        alloc,
                        OP_EXT_INST,
                        &[u32_ty, safe_idx, self.glsl_ext_id, GLSL_UMIN, raw_idx, last],
                    );
                    let non_empty = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_U_GREATER_THAN, &[bool_ty, non_empty, arr_len, c0]);

                    let ok_lbl = self.fresh_id();
                    let merge_lbl = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_SELECTION_MERGE, &[merge_lbl, 0]);
                    emit_inst_words(self.sec_body, alloc, OP_BRANCH_CONDITIONAL, &[non_empty, ok_lbl, merge_lbl]);

                    emit_inst_words(self.sec_body, alloc, OP_LABEL, &[ok_lbl]);
                    let gep = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_ACCESS_CHAIN, &[elem_ptr_ty, gep, root_var, c0, safe_idx]);
                    emit_inst_words(self.sec_body, alloc, OP_STORE, &[gep, raw_val]);
                    emit_inst_words(self.sec_body, alloc, OP_BRANCH, &[merge_lbl]);

                    emit_inst_words(self.sec_body, alloc, OP_LABEL, &[merge_lbl]);
                    self.cur_terminated = false;
                } else {
                    let c_max = self.intern_const_u32(255, alloc);
                    let safe_idx = self.fresh_id();
                    emit_inst_words(
                        self.sec_body,
                        alloc,
                        OP_EXT_INST,
                        &[u32_ty, safe_idx, self.glsl_ext_id, GLSL_UMIN, raw_idx, c_max],
                    );
                    let gep = self.fresh_id();
                    emit_inst_words(self.sec_body, alloc, OP_ACCESS_CHAIN, &[elem_ptr_ty, gep, root_var, safe_idx]);
                    emit_inst_words(self.sec_body, alloc, OP_STORE, &[gep, raw_val]);
                }
            }
        }
        Ok(())
    }
}

// =================================================================================================
// Built-in Structural SPIR-V 1.6 Validator (zero external deps, zero stored allocators).
// =================================================================================================

/// Summary statistics returned by [`validate_spirv`] on a valid SPIR-V binary.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SpirvStats {
    pub version: u32,
    pub bound: u32,
    pub instruction_count: u32,
    pub function_count: u32,
    pub block_count: u32,
    pub selection_merges: u32,
    pub loop_merges: u32,
}

/// Typed validation error reported by [`validate_spirv`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SpirvValidationError {
    TooShort { words: usize },
    BadMagic { got: u32 },
    BadVersion { got: u32 },
    NonZeroReserved { got: u32 },
    ZeroBound,
    TruncatedInstruction { word_offset: usize, word_count: u32 },
    IdOutOfBounds { word_offset: usize, opcode: u16, id: u32, bound: u32 },
    DuplicateResultId { word_offset: usize, id: u32 },
    SectionOutOfOrder { word_offset: usize, opcode: u16, prev_section: u8, got_section: u8 },
    UnclosedFunction,
    UnexpectedOpOutsideFunction { word_offset: usize, opcode: u16 },
    MissingBlockLabel { word_offset: usize, opcode: u16 },
    UnterminatedBlock { word_offset: usize },
    FunctionVarNotInEntryBlock { word_offset: usize, id: u32 },
    MissingStructuredMerge { word_offset: usize, opcode: u16 },
    InvalidMergeTarget { word_offset: usize, target_id: u32 },
    DominanceViolation { word_offset: usize, opcode: u16, use_id: u32, use_block: u32, def_block: u32 },
}

impl fmt::Display for SpirvValidationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "SPIR-V validation failed: {self:?}")
    }
}

/// Returns `(has_result_id, result_id_operand_index)` (0-based in instruction words: word 0 is
/// header; result ID is word 1 for `OpType*`/`OpLabel`/`OpExtInstImport` or word 2 for typed ops).
fn result_id_slot(opcode: u16) -> Option<usize> {
    match opcode {
        // Word 1 is result ID (no result type word).
        OP_EXT_INST_IMPORT
        | OP_TYPE_VOID
        | OP_TYPE_BOOL
        | OP_TYPE_INT
        | OP_TYPE_FLOAT
        | OP_TYPE_VECTOR
        | OP_TYPE_IMAGE
        | OP_TYPE_SAMPLER
        | OP_TYPE_SAMPLED_IMAGE
        | OP_TYPE_ARRAY
        | OP_TYPE_RUNTIME_ARRAY
        | OP_TYPE_STRUCT
        | OP_TYPE_POINTER
        | OP_TYPE_FUNCTION
        | OP_TYPE_RAY_QUERY_KHR
        | OP_TYPE_ACCELERATION_STRUCTURE_KHR
        | OP_LABEL => Some(1),
        // Word 2 is result ID (word 1 is result type ID).
        OP_EXT_INST
        | OP_CONSTANT_TRUE
        | OP_CONSTANT_FALSE
        | OP_CONSTANT
        | OP_CONSTANT_COMPOSITE
        | OP_CONSTANT_NULL
        | OP_FUNCTION
        | OP_FUNCTION_PARAMETER
        | OP_VARIABLE
        | OP_LOAD
        | OP_ACCESS_CHAIN
        | OP_ARRAY_LENGTH
        | OP_COMPOSITE_CONSTRUCT
        | OP_COMPOSITE_EXTRACT
        | OP_COMPOSITE_INSERT
        | OP_SAMPLED_IMAGE
        | OP_IMAGE_SAMPLE_IMPLICIT_LOD
        | OP_IMAGE_SAMPLE_EXPLICIT_LOD
        | OP_IMAGE_FETCH
        | OP_CONVERT_F_TO_U
        | OP_CONVERT_F_TO_S
        | OP_CONVERT_S_TO_F
        | OP_CONVERT_U_TO_F
        | OP_U_CONVERT
        | OP_S_CONVERT
        | OP_F_CONVERT
        | OP_BITCAST
        | OP_S_NEGATE
        | OP_F_NEGATE
        | OP_I_ADD
        | OP_F_ADD
        | OP_I_SUB
        | OP_F_SUB
        | OP_I_MUL
        | OP_F_MUL
        | OP_U_DIV
        | OP_S_DIV
        | OP_F_DIV
        | OP_U_MOD
        | OP_S_REM
        | OP_LOGICAL_NOT
        | OP_SELECT
        | OP_I_EQUAL
        | OP_I_NOT_EQUAL
        | OP_U_GREATER_THAN
        | OP_S_GREATER_THAN
        | OP_U_GREATER_THAN_EQUAL
        | OP_S_GREATER_THAN_EQUAL
        | OP_U_LESS_THAN
        | OP_S_LESS_THAN
        | OP_U_LESS_THAN_EQUAL
        | OP_S_LESS_THAN_EQUAL
        | OP_F_ORD_EQUAL
        | OP_F_UNORD_EQUAL
        | OP_F_ORD_NOT_EQUAL
        | OP_F_UNORD_NOT_EQUAL
        | OP_F_ORD_LESS_THAN
        | OP_F_UNORD_LESS_THAN
        | OP_F_ORD_GREATER_THAN
        | OP_F_UNORD_GREATER_THAN
        | OP_F_ORD_LESS_THAN_EQUAL
        | OP_F_UNORD_LESS_THAN_EQUAL
        | OP_F_ORD_GREATER_THAN_EQUAL
        | OP_F_UNORD_GREATER_THAN_EQUAL
        | OP_SHIFT_RIGHT_LOGICAL
        | OP_SHIFT_RIGHT_ARITHMETIC
        | OP_SHIFT_LEFT_LOGICAL
        | OP_BITWISE_OR
        | OP_BITWISE_XOR
        | OP_BITWISE_AND
        | OP_NOT
        | OP_DPDX
        | OP_DPDY
        | OP_FWIDTH
        | OP_DPDX_FINE
        | OP_DPDY_FINE
        | OP_FWIDTH_FINE
        | OP_GROUP_NON_UNIFORM_ELECT
        | OP_GROUP_NON_UNIFORM_BROADCAST_FIRST
        | OP_GROUP_NON_UNIFORM_BALLOT
        | OP_GROUP_NON_UNIFORM_SHUFFLE
        | OP_GROUP_NON_UNIFORM_SHUFFLE_XOR
        | OP_GROUP_NON_UNIFORM_I_ADD
        | OP_GROUP_NON_UNIFORM_F_ADD
        | OP_GROUP_NON_UNIFORM_S_MIN
        | OP_GROUP_NON_UNIFORM_F_MIN
        | OP_GROUP_NON_UNIFORM_S_MAX
        | OP_GROUP_NON_UNIFORM_F_MAX
        | OP_RAY_QUERY_PROCEED_KHR
        | OP_RAY_QUERY_GET_INTERSECTION_TYPE_KHR
        | OP_RAY_QUERY_GET_INTERSECTION_T_KHR => Some(2),
        _ => None,
    }
}

fn is_spv_terminator(opcode: u16) -> bool {
    matches!(
        opcode,
        OP_BRANCH
            | OP_BRANCH_CONDITIONAL
            | OP_SWITCH
            | OP_KILL
            | OP_RETURN
            | OP_RETURN_VALUE
            | OP_UNREACHABLE
            | OP_TERMINATE_INVOCATION
    )
}

fn section_rank(opcode: u16, in_function: bool) -> Option<u8> {
    if in_function {
        return Some(8);
    }
    Some(match opcode {
        OP_CAPABILITY => 0,
        OP_EXTENSION => 1,
        OP_EXT_INST_IMPORT => 2,
        OP_MEMORY_MODEL => 3,
        OP_ENTRY_POINT => 4,
        OP_EXECUTION_MODE => 5,
        OP_DECORATE | OP_MEMBER_DECORATE => 6,
        OP_TYPE_VOID
        | OP_TYPE_BOOL
        | OP_TYPE_INT
        | OP_TYPE_FLOAT
        | OP_TYPE_VECTOR
        | OP_TYPE_IMAGE
        | OP_TYPE_SAMPLER
        | OP_TYPE_SAMPLED_IMAGE
        | OP_TYPE_ARRAY
        | OP_TYPE_RUNTIME_ARRAY
        | OP_TYPE_STRUCT
        | OP_TYPE_POINTER
        | OP_TYPE_FUNCTION
        | OP_TYPE_RAY_QUERY_KHR
        | OP_TYPE_ACCELERATION_STRUCTURE_KHR
        | OP_CONSTANT_TRUE
        | OP_CONSTANT_FALSE
        | OP_CONSTANT
        | OP_CONSTANT_COMPOSITE
        | OP_CONSTANT_NULL
        | OP_VARIABLE => 7,
        OP_FUNCTION => 8,
        _ => return None,
    })
}

/// Validates a SPIR-V 1.6 binary word stream for structural, ID-bound, section-order,
/// structured-merge, and SSA dominance soundness (zero stored allocators).
pub fn validate_spirv<'id, A: Allocator>(
    words: &[u32],
    alloc: &BrandedAlloc<'id, A>,
) -> Result<SpirvStats, SpirvValidationError> {
    if words.len() < 5 {
        return Err(SpirvValidationError::TooShort { words: words.len() });
    }
    if words[0] != SPIRV_MAGIC {
        return Err(SpirvValidationError::BadMagic { got: words[0] });
    }
    let version = words[1];
    let major = (version >> 16) & 0xff;
    let minor = (version >> 8) & 0xff;
    if major != 1 || minor > 6 || (version & 0xff00_00ff) != 0 {
        return Err(SpirvValidationError::BadVersion { got: version });
    }
    let bound = words[3];
    if bound == 0 {
        return Err(SpirvValidationError::ZeroBound);
    }
    if words[4] != 0 {
        return Err(SpirvValidationError::NonZeroReserved { got: words[4] });
    }

    const DEF_NONE: u32 = u32::MAX;
    const DEF_GLOBAL: u32 = u32::MAX - 1;

    // `def_block[id]` = DEF_NONE if undefined, DEF_GLOBAL if module/param-level, or block index.
    let mut def_block = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    def_block.resize(alloc, bound as usize, DEF_NONE);
    let mut def_order = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    def_order.resize(alloc, bound as usize, 0);
    let mut label_to_block = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    label_to_block.resize(alloc, bound as usize, DEF_NONE);

    // Track per-function edges, merge targets, and SSA uses for dominance verification.
    let mut fn_edges = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, (u32, u32)>| v.free(alloc));
    let mut fn_merges = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, (usize, u32)>| v.free(alloc));
    let mut fn_uses = LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, (usize, u16, u32, u32, u32)>| {
        v.free(alloc);
    });

    let mut at = 5usize;
    let mut prev_section = 0u8;
    let mut in_function = false;
    let mut in_block = false;
    let mut cur_block = 0u32;
    let mut fn_block_count = 0u32;
    let mut prev_was_merge = false;
    let mut seen_non_var_in_entry = false;

    let mut instruction_count = 0u32;
    let mut function_count = 0u32;
    let mut total_blocks = 0u32;
    let mut selection_merges = 0u32;
    let mut loop_merges = 0u32;

    while at < words.len() {
        let header = words[at];
        let wc = (header >> 16) as usize;
        let opcode = (header & 0xffff) as u16;
        if wc == 0 || at + wc > words.len() {
            return Err(SpirvValidationError::TruncatedInstruction {
                word_offset: at,
                word_count: wc as u32,
            });
        }
        let inst = &words[at..at + wc];
        instruction_count += 1;

        if !in_function {
            let Some(rank) = section_rank(opcode, false) else {
                return Err(SpirvValidationError::UnexpectedOpOutsideFunction { word_offset: at, opcode });
            };
            if rank < prev_section {
                return Err(SpirvValidationError::SectionOutOfOrder {
                    word_offset: at,
                    opcode,
                    prev_section,
                    got_section: rank,
                });
            }
            prev_section = rank;
        }

        // Check result ID uniqueness and bounds.
        if let Some(slot) = result_id_slot(opcode) {
            if slot >= wc {
                return Err(SpirvValidationError::TruncatedInstruction {
                    word_offset: at,
                    word_count: wc as u32,
                });
            }
            let rid = inst[slot];
            if rid == 0 || rid >= bound {
                return Err(SpirvValidationError::IdOutOfBounds { word_offset: at, opcode, id: rid, bound });
            }
            if def_block.as_slice()[rid as usize] != DEF_NONE {
                return Err(SpirvValidationError::DuplicateResultId { word_offset: at, id: rid });
            }
            // Check result type ID if slot == 2.
            if slot == 2 {
                let rty = inst[1];
                if rty == 0 || rty >= bound {
                    return Err(SpirvValidationError::IdOutOfBounds { word_offset: at, opcode, id: rty, bound });
                }
            }
            if opcode == OP_LABEL {
                if !in_function {
                    return Err(SpirvValidationError::UnexpectedOpOutsideFunction { word_offset: at, opcode });
                }
                if in_block {
                    return Err(SpirvValidationError::UnterminatedBlock { word_offset: at });
                }
                cur_block = fn_block_count;
                fn_block_count += 1;
                total_blocks += 1;
                in_block = true;
                prev_was_merge = false;
                label_to_block.as_mut_slice()[rid as usize] = cur_block;
                def_block.as_mut_slice()[rid as usize] = DEF_GLOBAL;
            } else if in_function && opcode != OP_FUNCTION && opcode != OP_FUNCTION_PARAMETER {
                if !in_block {
                    return Err(SpirvValidationError::MissingBlockLabel { word_offset: at, opcode });
                }
                if opcode == OP_VARIABLE {
                    if cur_block != 0 || seen_non_var_in_entry {
                        return Err(SpirvValidationError::FunctionVarNotInEntryBlock { word_offset: at, id: rid });
                    }
                } else if cur_block == 0 {
                    seen_non_var_in_entry = true;
                }
                def_block.as_mut_slice()[rid as usize] = cur_block;
                def_order.as_mut_slice()[rid as usize] = instruction_count;
            } else {
                def_block.as_mut_slice()[rid as usize] = DEF_GLOBAL;
                def_order.as_mut_slice()[rid as usize] = instruction_count;
            }
        } else if in_function && opcode != OP_FUNCTION_END {
            if !in_block {
                return Err(SpirvValidationError::MissingBlockLabel { word_offset: at, opcode });
            }
            if cur_block == 0 {
                seen_non_var_in_entry = true;
            }
        }

        // Track function lifecycle, structured merges, CFG edges, and SSA ID uses.
        match opcode {
            OP_FUNCTION => {
                in_function = true;
                in_block = false;
                fn_block_count = 0;
                seen_non_var_in_entry = false;
                function_count += 1;
                fn_edges.clear();
                fn_merges.clear();
                fn_uses.clear();
            }
            OP_FUNCTION_END => {
                if !in_function {
                    return Err(SpirvValidationError::UnexpectedOpOutsideFunction { word_offset: at, opcode });
                }
                if in_block {
                    return Err(SpirvValidationError::UnterminatedBlock { word_offset: at });
                }
                // Verify all merge/continue targets are valid labels in this function.
                for &(off, tid) in fn_merges.as_slice() {
                    if tid == 0 || tid >= bound || label_to_block.as_slice()[tid as usize] == DEF_NONE {
                        return Err(SpirvValidationError::InvalidMergeTarget { word_offset: off, target_id: tid });
                    }
                }
                // Build dominator tree for this function and check SSA dominance of all recorded uses!
                if fn_block_count > 0 {
                    let raw_alloc = alloc.alloc();
                    let edges_slice = fn_edges.as_slice();
                    let l2b = label_to_block.as_slice();
                    let cfg = blaze_lir::cfg::CfgAnalysis::build_from_edges(
                        fn_block_count as usize,
                        0,
                        |b, emit| {
                            for &(src, dst_lbl) in edges_slice {
                                if src == b && (dst_lbl as usize) < l2b.len() {
                                    let dst = l2b[dst_lbl as usize];
                                    if dst != DEF_NONE {
                                        emit(dst);
                                    }
                                }
                            }
                        },
                        raw_alloc,
                    );
                    for &(off, u_op, use_id, use_blk, use_ord) in fn_uses.as_slice() {
                        if use_id == 0 || use_id >= bound {
                            return Err(SpirvValidationError::IdOutOfBounds {
                                word_offset: off,
                                opcode: u_op,
                                id: use_id,
                                bound,
                            });
                        }
                        let db = def_block.as_slice()[use_id as usize];
                        if db == DEF_NONE {
                            return Err(SpirvValidationError::DominanceViolation {
                                word_offset: off,
                                opcode: u_op,
                                use_id,
                                use_block: use_blk,
                                def_block: DEF_NONE,
                            });
                        }
                        if db != DEF_GLOBAL {
                            let ok = if db == use_blk {
                                def_order.as_slice()[use_id as usize] < use_ord
                            } else {
                                cfg.dominates(db, use_blk)
                            };
                            if !ok {
                                return Err(SpirvValidationError::DominanceViolation {
                                    word_offset: off,
                                    opcode: u_op,
                                    use_id,
                                    use_block: use_blk,
                                    def_block: db,
                                });
                            }
                        }
                    }
                }
                in_function = false;
            }
            OP_SELECTION_MERGE => {
                if wc < 3 {
                    return Err(SpirvValidationError::TruncatedInstruction { word_offset: at, word_count: wc as u32 });
                }
                selection_merges += 1;
                prev_was_merge = true;
                fn_merges.push(alloc, (at, inst[1]));
            }
            OP_LOOP_MERGE => {
                if wc < 4 {
                    return Err(SpirvValidationError::TruncatedInstruction { word_offset: at, word_count: wc as u32 });
                }
                loop_merges += 1;
                prev_was_merge = true;
                fn_merges.push(alloc, (at, inst[1]));
                fn_merges.push(alloc, (at, inst[2]));
            }
            OP_BRANCH => {
                if wc < 2 {
                    return Err(SpirvValidationError::TruncatedInstruction { word_offset: at, word_count: wc as u32 });
                }
                fn_edges.push(alloc, (cur_block, inst[1]));
                in_block = false;
                prev_was_merge = false;
            }
            OP_BRANCH_CONDITIONAL => {
                if wc < 4 {
                    return Err(SpirvValidationError::TruncatedInstruction { word_offset: at, word_count: wc as u32 });
                }
                if !prev_was_merge {
                    return Err(SpirvValidationError::MissingStructuredMerge { word_offset: at, opcode });
                }
                fn_uses.push(alloc, (at, opcode, inst[1], cur_block, instruction_count));
                fn_edges.push(alloc, (cur_block, inst[2]));
                fn_edges.push(alloc, (cur_block, inst[3]));
                in_block = false;
                prev_was_merge = false;
            }
            OP_SWITCH => {
                if wc < 3 {
                    return Err(SpirvValidationError::TruncatedInstruction { word_offset: at, word_count: wc as u32 });
                }
                if !prev_was_merge {
                    return Err(SpirvValidationError::MissingStructuredMerge { word_offset: at, opcode });
                }
                fn_uses.push(alloc, (at, opcode, inst[1], cur_block, instruction_count));
                fn_edges.push(alloc, (cur_block, inst[2]));
                let mut i = 3;
                while i + 1 < wc {
                    fn_edges.push(alloc, (cur_block, inst[i + 1]));
                    i += 2;
                }
                in_block = false;
                prev_was_merge = false;
            }
            _ if is_spv_terminator(opcode) => {
                if opcode == OP_RETURN_VALUE && wc >= 2 {
                    fn_uses.push(alloc, (at, opcode, inst[1], cur_block, instruction_count));
                }
                in_block = false;
                prev_was_merge = false;
            }
            _ => {
                // Record SSA ID uses for core value instructions inside blocks.
                if in_block {
                    match opcode {
                        OP_LOAD | OP_ARRAY_LENGTH => {
                            if wc >= 4 {
                                fn_uses.push(alloc, (at, opcode, inst[3], cur_block, instruction_count));
                            }
                        }
                        OP_STORE => {
                            if wc >= 3 {
                                fn_uses.push(alloc, (at, opcode, inst[1], cur_block, instruction_count));
                                fn_uses.push(alloc, (at, opcode, inst[2], cur_block, instruction_count));
                            }
                        }
                        OP_I_ADD | OP_F_ADD | OP_I_SUB | OP_F_SUB | OP_I_MUL | OP_F_MUL
                        | OP_U_DIV | OP_S_DIV | OP_F_DIV | OP_U_MOD | OP_S_REM | OP_BITWISE_AND
                        | OP_BITWISE_OR | OP_BITWISE_XOR | OP_SHIFT_LEFT_LOGICAL
                        | OP_SHIFT_RIGHT_LOGICAL | OP_SHIFT_RIGHT_ARITHMETIC | OP_I_EQUAL
                        | OP_I_NOT_EQUAL | OP_S_LESS_THAN | OP_S_LESS_THAN_EQUAL
                        | OP_S_GREATER_THAN | OP_S_GREATER_THAN_EQUAL | OP_U_LESS_THAN
                        | OP_U_LESS_THAN_EQUAL | OP_U_GREATER_THAN | OP_U_GREATER_THAN_EQUAL
                        | OP_F_ORD_EQUAL | OP_F_ORD_NOT_EQUAL | OP_F_ORD_LESS_THAN
                        | OP_F_ORD_LESS_THAN_EQUAL | OP_F_ORD_GREATER_THAN
                        | OP_F_ORD_GREATER_THAN_EQUAL | OP_SAMPLED_IMAGE
                        | OP_IMAGE_SAMPLE_IMPLICIT_LOD => {
                            if wc >= 5 {
                                fn_uses.push(alloc, (at, opcode, inst[3], cur_block, instruction_count));
                                fn_uses.push(alloc, (at, opcode, inst[4], cur_block, instruction_count));
                            }
                        }
                        OP_SELECT => {
                            if wc >= 6 {
                                fn_uses.push(alloc, (at, opcode, inst[3], cur_block, instruction_count));
                                fn_uses.push(alloc, (at, opcode, inst[4], cur_block, instruction_count));
                                fn_uses.push(alloc, (at, opcode, inst[5], cur_block, instruction_count));
                            }
                        }
                        OP_DPDX | OP_DPDY | OP_FWIDTH | OP_DPDX_FINE | OP_DPDY_FINE | OP_FWIDTH_FINE
                        | OP_S_NEGATE | OP_F_NEGATE | OP_NOT | OP_LOGICAL_NOT | OP_BITCAST
                        | OP_U_CONVERT | OP_S_CONVERT | OP_F_CONVERT | OP_CONVERT_F_TO_S
                        | OP_CONVERT_F_TO_U | OP_CONVERT_S_TO_F | OP_CONVERT_U_TO_F => {
                            if wc >= 4 {
                                fn_uses.push(alloc, (at, opcode, inst[3], cur_block, instruction_count));
                            }
                        }
                        _ => {}
                    }
                    prev_was_merge = false;
                }
            }
        }

        at += wc;
    }

    if in_function {
        return Err(SpirvValidationError::UnclosedFunction);
    }

    Ok(SpirvStats {
        version,
        bound,
        instruction_count,
        function_count,
        block_count: total_blocks,
        selection_merges,
        loop_merges,
    })
}
