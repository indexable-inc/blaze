//! Direct **SPIR-V 1.6 binary** emitter and structural validator over verified RVSDG
//! [`AirGpuModule`] — **ZERO Relooper**.
//!
//! Walks RVSDG regions iteratively (no recursion, no stored allocators, `#![no_std]`,
//! `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`):
//! - [`NodeKind::If`] -> `OpSelectionMerge %merge` + `OpBranchConditional`
//! - [`NodeKind::Switch`] -> `OpSelectionMerge %merge` + `OpSwitch`
//! - [`NodeKind::For`] / [`NodeKind::While`] / [`NodeKind::FusedPipeline`] -> `OpLoopMerge %merge %cont`
//! - [`NodeKind::Barrier`] -> `OpControlBarrier`
//! - [`NodeKind::GpuThreadId`] / [`NodeKind::GpuBuiltin`] -> `GlobalInvocationId` /
//!   `LocalInvocationId` / `WorkgroupId` / `NumWorkgroups`
//! - Math ops (`Abs`, `Sqrt`, `Exp`, `Sin`, `Cos`, `Floor`, `Fract`, `Rsqrt`, `Min`, `Max`,
//!   `Pow`, `Atan2`) -> `GLSL.std.450` extended instructions
//!
//! Includes [`validate_spirv`], a self-contained structural SPIR-V 1.6 validator verifying header
//! magic/version/bound, section order, `OpFunction`/`OpFunctionEnd` balance, entry-block
//! `OpVariable` placement, structured merge-before-branch/switch discipline, and full CFG SSA
//! dominance via [`blaze_lir::cfg::CfgAnalysis`].

use core::alloc::Allocator;

use blaze_own::{BrandedAlloc, DropWith, LinearGuard, UnmanagedVec};

use crate::lower_gpu::{GpuEmitOpts, LowerGpuError};
use crate::numeric::{u32_low_u16, u32_to_usize, u64_high_u32, u64_low_u32, usize_to_u32_sat};
use crate::verify::{MAX_REGION_DEPTH, VerifiedGpuAir};
use blaze_air::gpu::{
    AddrSpace, AirGpuModule, AirGpuTy, BarrierScope, BinaryOp, FusedSink, FusedStage,
    GpuBuiltinKind, MonoidOp, NodeKind, RangeU32, RegionId, ScalarTy, UnaryOp, ValId,
};

#[inline]
const fn gpu_builtin_slot(kind: GpuBuiltinKind) -> usize {
    match kind {
        GpuBuiltinKind::GlobalId => 0,
        GpuBuiltinKind::LocalId => 1,
        GpuBuiltinKind::WorkgroupId => 2,
        GpuBuiltinKind::NumWorkgroups => 3,
    }
}

/// SPIR-V binary magic number (`0x07230203`).
pub const SPIRV_MAGIC: u32 = 0x0723_0203;
/// SPIR-V 1.6 version word (`(1 << 16) | (6 << 8)`).
pub const SPIRV_VERSION_1_6: u32 = 0x0001_0600;
/// Blaze SPIR-V generator identifier.
pub const BLAZE_GENERATOR_ID: u32 = 0x0042_5A00;

// ---- SPIR-V 1.6 Opcodes ----
const OP_EXTENSION: u16 = 10;
const OP_EXT_INST_IMPORT: u16 = 11;
const OP_EXT_INST: u16 = 12;
const OP_MEMORY_MODEL: u16 = 14;
const OP_ENTRY_POINT: u16 = 15;
const OP_EXECUTION_MODE: u16 = 16;
const OP_CAPABILITY: u16 = 17;
const OP_TYPE_VOID: u16 = 19;
const OP_TYPE_BOOL: u16 = 20;
const OP_TYPE_INT: u16 = 21;
const OP_TYPE_FLOAT: u16 = 22;
const OP_TYPE_VECTOR: u16 = 23;
const OP_TYPE_ARRAY: u16 = 28;
const OP_TYPE_RUNTIME_ARRAY: u16 = 29;
const OP_TYPE_STRUCT: u16 = 30;
const OP_TYPE_POINTER: u16 = 32;
const OP_TYPE_FUNCTION: u16 = 33;
const OP_CONSTANT_TRUE: u16 = 41;
const OP_CONSTANT_FALSE: u16 = 42;
const OP_CONSTANT: u16 = 43;
const OP_FUNCTION: u16 = 54;
const OP_FUNCTION_PARAMETER: u16 = 55;
const OP_FUNCTION_END: u16 = 56;
const OP_VARIABLE: u16 = 59;
const OP_LOAD: u16 = 61;
const OP_STORE: u16 = 62;
const OP_ACCESS_CHAIN: u16 = 65;
const OP_DECORATE: u16 = 71;
const OP_MEMBER_DECORATE: u16 = 72;
const OP_COMPOSITE_EXTRACT: u16 = 81;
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
const OP_F_REM: u16 = 140;
const OP_LOGICAL_EQUAL: u16 = 164;
const OP_LOGICAL_NOT_EQUAL: u16 = 165;
const OP_LOGICAL_OR: u16 = 166;
const OP_LOGICAL_AND: u16 = 167;
const OP_LOGICAL_NOT: u16 = 168;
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
const OP_F_ORD_NOT_EQUAL: u16 = 182;
const OP_F_UNORD_NOT_EQUAL: u16 = 183;
const OP_F_ORD_LESS_THAN: u16 = 184;
const OP_F_ORD_GREATER_THAN: u16 = 186;
const OP_F_ORD_LESS_THAN_EQUAL: u16 = 188;
const OP_F_ORD_GREATER_THAN_EQUAL: u16 = 190;
const OP_SHIFT_RIGHT_LOGICAL: u16 = 194;
const OP_SHIFT_RIGHT_ARITHMETIC: u16 = 195;
const OP_SHIFT_LEFT_LOGICAL: u16 = 196;
const OP_BITWISE_OR: u16 = 197;
const OP_BITWISE_XOR: u16 = 198;
const OP_BITWISE_AND: u16 = 199;
const OP_NOT: u16 = 200;
const OP_CONTROL_BARRIER: u16 = 224;
/// SPIR-V `OpAtomicCompareExchange` (230).
pub const OP_ATOMIC_COMPARE_EXCHANGE: u16 = 230;
/// SPIR-V `OpAtomicIAdd` (234).
pub const OP_ATOMIC_I_ADD: u16 = 234;
/// SPIR-V `OpAtomicUMin` (237).
pub const OP_ATOMIC_U_MIN: u16 = 237;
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

// ---- Capabilities, Execution Model/Mode, Storage Classes, Decorations, BuiltIns ----
const CAP_SHADER: u32 = 1;
const CAP_FLOAT64: u32 = 10;
const CAP_INT64: u32 = 11;
const CAP_INT64_ATOMICS: u32 = 12;

const EXEC_MODEL_GL_COMPUTE: u32 = 5;
const EXEC_MODE_LOCAL_SIZE: u32 = 17;

const STORAGE_INPUT: u32 = 1;
const STORAGE_UNIFORM: u32 = 2;
const STORAGE_WORKGROUP: u32 = 4;
const STORAGE_FUNCTION: u32 = 7;
const STORAGE_STORAGE_BUFFER: u32 = 12;

const DEC_BLOCK: u32 = 2;
const DEC_ARRAY_STRIDE: u32 = 6;
const DEC_BUILT_IN: u32 = 11;
const DEC_BINDING: u32 = 33;
const DEC_DESCRIPTOR_SET: u32 = 34;
const DEC_OFFSET: u32 = 35;

const BUILTIN_NUM_WORKGROUPS: u32 = 24;
const BUILTIN_WORKGROUP_ID: u32 = 26;
const BUILTIN_LOCAL_INVOCATION_ID: u32 = 27;
const BUILTIN_GLOBAL_INVOCATION_ID: u32 = 28;

// Device (1), Workgroup (2), Subgroup (3) scopes & memory semantics.
const SCOPE_DEVICE: u32 = 1;
const SCOPE_WORKGROUP: u32 = 2;
const SCOPE_SUBGROUP: u32 = 3;
const SEMANTICS_NONE: u32 = 0;
const SEMANTICS_WORKGROUP_ACQ_REL: u32 = 0x108;

fn check_spirv_type(ty: AirGpuTy) -> Result<(), LowerGpuError> {
    let check_scalar = |elem| match elem {
        ScalarTy::Bool
        | ScalarTy::I32
        | ScalarTy::U32
        | ScalarTy::I64
        | ScalarTy::U64
        | ScalarTy::F32
        | ScalarTy::F64 => Ok(()),
        ScalarTy::I8
        | ScalarTy::I16
        | ScalarTy::U8
        | ScalarTy::U16
        | ScalarTy::Fp8
        | ScalarTy::F16
        | ScalarTy::Bf16 => Err(LowerGpuError::UnsupportedType { ty: elem, target: "SPIR-V" }),
    };
    match ty {
        AirGpuTy::Unit | AirGpuTy::State => Ok(()),
        AirGpuTy::Ptr { space: AddrSpace::Private, .. } => {
            Err(LowerGpuError::UnsupportedOperation {
                what: "SPIR-V: private pointer parameters are unsupported",
            })
        }
        AirGpuTy::Scalar(elem)
        | AirGpuTy::Ptr { elem, .. }
        | AirGpuTy::Stream { elem, .. }
        | AirGpuTy::Tile { elem, .. } => check_scalar(elem),
        AirGpuTy::ZippedStream { lhs, rhs, .. } => {
            check_scalar(lhs)?;
            check_scalar(rhs)
        }
        AirGpuTy::VecN { .. } | AirGpuTy::Tensor { .. } | AirGpuTy::Tuple { .. } => {
            Err(LowerGpuError::UnsupportedOperation {
                what: "SPIR-V: vector, tensor, and tuple values require target-specific lowering",
            })
        }
    }
}

fn check_spirv_store(module: &AirGpuModule<'_>, buf: ValId) -> Result<(), LowerGpuError> {
    if matches!(
        module.val_ty(buf),
        Some(AirGpuTy::Ptr { space: AddrSpace::Constant | AddrSpace::Uniform, .. })
    ) {
        return Err(LowerGpuError::UnsupportedOperation {
            what: "SPIR-V: stores to constant or uniform memory are unsupported",
        });
    }
    Ok(())
}

fn check_spirv_atomic_scope(module: &AirGpuModule<'_>, buf: ValId) -> Result<u32, LowerGpuError> {
    match module.val_ty(buf) {
        Some(AirGpuTy::Ptr { space: AddrSpace::Global, .. }) => Ok(SCOPE_DEVICE),
        Some(AirGpuTy::Ptr { space: AddrSpace::Shared, .. }) => Ok(SCOPE_WORKGROUP),
        Some(
            AirGpuTy::Ptr { space: AddrSpace::Private | AddrSpace::Constant | AddrSpace::Uniform, .. }
            | AirGpuTy::Unit
            | AirGpuTy::Scalar(_)
            | AirGpuTy::VecN { .. }
            | AirGpuTy::Tensor { .. }
            | AirGpuTy::State
            | AirGpuTy::Tuple { .. }
            | AirGpuTy::Stream { .. }
            | AirGpuTy::ZippedStream { .. }
            | AirGpuTy::Tile { .. },
        )
        | None => Err(LowerGpuError::UnsupportedOperation {
            what: "SPIR-V: atomic operations require global or shared address space",
        }),
    }
}

// ---- GLSL.std.450 Extended Instruction Opcodes ----
const GLSL_FABS: u32 = 4;
const GLSL_SABS: u32 = 5;
const GLSL_FLOOR: u32 = 8;
const GLSL_FRACT: u32 = 10;
const GLSL_SIN: u32 = 13;
const GLSL_COS: u32 = 14;
const GLSL_ATAN2: u32 = 25;
const GLSL_POW: u32 = 26;
const GLSL_EXP: u32 = 27;
const GLSL_SQRT: u32 = 31;
const GLSL_INVERSE_SQRT: u32 = 32;
const GLSL_FMIN: u32 = 37;
const GLSL_UMIN: u32 = 38;
const GLSL_SMIN: u32 = 39;
const GLSL_FMAX: u32 = 40;
const GLSL_UMAX: u32 = 41;
const GLSL_SMAX: u32 = 42;

/// Zero-stored-allocator SPIR-V 1.6 binary module (`UnmanagedVec<'id, u32>`).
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
    fn drop_with(self, alloc: &'a BrandedAlloc<'id, A>) {
        self.free(alloc);
    }
}

/// Summary statistics returned by [`validate_spirv`] on a valid SPIR-V 1.6 binary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpirvStats {
    pub word_count: usize,
    pub function_count: usize,
    pub block_count: usize,
    pub selection_merges: usize,
    pub loop_merges: usize,
}

/// Typed validation error reported by [`validate_spirv`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpirvValidationError {
    TooShort {
        words: usize,
    },
    BadMagic {
        got: u32,
    },
    BadVersion {
        got: u32,
    },
    NonZeroReserved {
        got: u32,
    },
    ZeroBound,
    TruncatedInstruction {
        word_offset: usize,
        word_count: u32,
    },
    IdOutOfBounds {
        word_offset: usize,
        opcode: u16,
        id: u32,
        bound: u32,
    },
    DuplicateResultId {
        word_offset: usize,
        id: u32,
    },
    SectionOutOfOrder {
        word_offset: usize,
        opcode: u16,
        prev_section: u8,
        got_section: u8,
    },
    UnclosedFunction,
    UnexpectedOpOutsideFunction {
        word_offset: usize,
        opcode: u16,
    },
    MissingBlockLabel {
        word_offset: usize,
        opcode: u16,
    },
    UnterminatedBlock {
        word_offset: usize,
    },
    FunctionVarNotInEntryBlock {
        word_offset: usize,
        id: u32,
    },
    MissingStructuredMerge {
        word_offset: usize,
        opcode: u16,
    },
    InvalidMergeTarget {
        word_offset: usize,
        target_id: u32,
    },
    DominanceViolation {
        word_offset: usize,
        opcode: u16,
        use_id: u32,
        use_block: u32,
        def_block: u32,
    },
}

impl SpirvValidationError {
    /// Static human-readable description without `core::fmt`.
    #[inline]
    pub const fn describe(&self) -> &'static str {
        match *self {
            Self::TooShort { .. } => "SPIR-V 1.6 validation failed: module too short",
            Self::BadMagic { .. } => "SPIR-V 1.6 validation failed: invalid magic word",
            Self::BadVersion { .. } => "SPIR-V 1.6 validation failed: unsupported version",
            Self::NonZeroReserved { .. } => "SPIR-V 1.6 validation failed: non-zero reserved word",
            Self::ZeroBound => "SPIR-V 1.6 validation failed: zero ID bound",
            Self::TruncatedInstruction { .. } => {
                "SPIR-V 1.6 validation failed: truncated instruction"
            }
            Self::IdOutOfBounds { .. } => "SPIR-V 1.6 validation failed: ID out of bounds",
            Self::DuplicateResultId { .. } => "SPIR-V 1.6 validation failed: duplicate result ID",
            Self::SectionOutOfOrder { .. } => "SPIR-V 1.6 validation failed: section out of order",
            Self::UnclosedFunction => "SPIR-V 1.6 validation failed: unclosed function",
            Self::UnexpectedOpOutsideFunction { .. } => {
                "SPIR-V 1.6 validation failed: unexpected op outside function"
            }
            Self::MissingBlockLabel { .. } => "SPIR-V 1.6 validation failed: missing block label",
            Self::UnterminatedBlock { .. } => "SPIR-V 1.6 validation failed: unterminated block",
            Self::FunctionVarNotInEntryBlock { .. } => {
                "SPIR-V 1.6 validation failed: function variable not in entry block"
            }
            Self::MissingStructuredMerge { .. } => {
                "SPIR-V 1.6 validation failed: missing structured merge"
            }
            Self::InvalidMergeTarget { .. } => "SPIR-V 1.6 validation failed: invalid merge target",
            Self::DominanceViolation { .. } => "SPIR-V 1.6 validation failed: dominance violation",
        }
    }
}

impl core::fmt::Display for SpirvValidationError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(self.describe())
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SpvTyKey {
    Void,
    Bool,
    Int { width: u32, signed: u32 },
    Float { width: u32 },
    Vec { elem: u32, count: u32 },
    Array { elem: u32, len_const: u32 },
    RuntimeArray { elem: u32, stride: u32 },
    Struct1 { field: u32 },
    Ptr { storage: u32, pointee: u32 },
    FuncVoid { ret: u32 },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SpvConstKey {
    Bool(bool),
    U32(u32),
    I32(i32),
    U64(u64),
    I64(i64),
    F32(u32),
    F64(u64),
}

#[derive(Clone, Copy)]
struct BufInfo {
    var_id: u32,
    elem: ScalarTy,
    storage: u32,
    wrapped_in_struct: bool,
}

impl BufInfo {
    const EMPTY: Self = Self {
        var_id: 0,
        elem: ScalarTy::U32,
        storage: STORAGE_STORAGE_BUFFER,
        wrapped_in_struct: false,
    };
}

const MAX_SWITCH_ARMS: usize = 32;

#[derive(Clone, Copy)]
enum SpvFinish {
    FuncRoot,
    IfThen {
        else_region: RegionId,
        else_lbl: u32,
        merge_lbl: u32,
        inputs: RangeU32,
        node_outputs: RangeU32,
    },
    IfElse {
        merge_lbl: u32,
        node_outputs: RangeU32,
    },
    SwitchArm {
        arms: RangeU32,
        next_arm: usize,
        arm_lbls: [u32; MAX_SWITCH_ARMS],
        default_region: RegionId,
        default_lbl: u32,
        merge_lbl: u32,
        inputs: RangeU32,
        node_outputs: RangeU32,
    },
    SwitchDefault {
        merge_lbl: u32,
        node_outputs: RangeU32,
    },
    ForBody {
        hdr_lbl: u32,
        cont_lbl: u32,
        merge_lbl: u32,
        iv_val: ValId,
        iv_scalar: ScalarTy,
        step_val: ValId,
        node_outputs: RangeU32,
    },
    WhileCond {
        body_region: RegionId,
        hdr_lbl: u32,
        body_lbl: u32,
        cont_lbl: u32,
        merge_lbl: u32,
        node_outputs: RangeU32,
    },
    WhileBody {
        hdr_lbl: u32,
        cont_lbl: u32,
        merge_lbl: u32,
        node_outputs: RangeU32,
    },
    TileBody,
}

#[derive(Clone, Copy)]
struct SpvFrame {
    region: RegionId,
    next_node: usize,
    finish: SpvFinish,
}

struct SpvCtx<'a, 'id> {
    module: &'a AirGpuModule<'id>,
    next_id: u32,
    glsl_ext_id: u32,
    sec_decor: &'a mut UnmanagedVec<'id, u32>,
    sec_types: &'a mut UnmanagedVec<'id, u32>,
    sec_func_vars: &'a mut UnmanagedVec<'id, u32>,
    sec_body: &'a mut UnmanagedVec<'id, u32>,
    type_cache: &'a mut UnmanagedVec<'id, (SpvTyKey, u32)>,
    const_cache: &'a mut UnmanagedVec<'id, (SpvConstKey, u32)>,
    val_vars: &'a mut [u32],
    buf_infos: &'a mut [BufInfo],
    builtin_vars: [u32; 4],
    fuel_var: u32,
}

impl<'a, 'id> SpvCtx<'a, 'id> {
    #[inline]
    fn fresh_id(&mut self) -> u32 {
        let id = self.next_id;
        self.next_id += 1;
        id
    }

    fn intern_type<A: Allocator>(&mut self, key: SpvTyKey, alloc: &BrandedAlloc<'id, A>) -> u32 {
        for &(k, id) in self.type_cache.as_slice() {
            if k == key {
                return id;
            }
        }
        let id = self.fresh_id();
        match key {
            SpvTyKey::Void => emit_inst(self.sec_types, alloc, OP_TYPE_VOID, &[id]),
            SpvTyKey::Bool => emit_inst(self.sec_types, alloc, OP_TYPE_BOOL, &[id]),
            SpvTyKey::Int { width, signed } => {
                emit_inst(self.sec_types, alloc, OP_TYPE_INT, &[id, width, signed]);
            }
            SpvTyKey::Float { width } => {
                emit_inst(self.sec_types, alloc, OP_TYPE_FLOAT, &[id, width]);
            }
            SpvTyKey::Vec { elem, count } => {
                emit_inst(self.sec_types, alloc, OP_TYPE_VECTOR, &[id, elem, count]);
            }
            SpvTyKey::Array { elem, len_const } => {
                emit_inst(self.sec_types, alloc, OP_TYPE_ARRAY, &[id, elem, len_const]);
            }
            SpvTyKey::RuntimeArray { elem, stride } => {
                emit_inst(self.sec_types, alloc, OP_TYPE_RUNTIME_ARRAY, &[id, elem]);
                emit_inst(self.sec_decor, alloc, OP_DECORATE, &[id, DEC_ARRAY_STRIDE, stride]);
            }
            SpvTyKey::Struct1 { field } => {
                emit_inst(self.sec_types, alloc, OP_TYPE_STRUCT, &[id, field]);
                emit_inst(self.sec_decor, alloc, OP_DECORATE, &[id, DEC_BLOCK]);
                emit_inst(self.sec_decor, alloc, OP_MEMBER_DECORATE, &[id, 0, DEC_OFFSET, 0]);
            }
            SpvTyKey::Ptr { storage, pointee } => {
                emit_inst(self.sec_types, alloc, OP_TYPE_POINTER, &[id, storage, pointee]);
            }
            SpvTyKey::FuncVoid { ret } => {
                emit_inst(self.sec_types, alloc, OP_TYPE_FUNCTION, &[id, ret]);
            }
        }
        self.type_cache.push(alloc, (key, id));
        id
    }

    #[inline]
    fn ty_void<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) -> u32 {
        self.intern_type(SpvTyKey::Void, alloc)
    }

    #[inline]
    fn ty_bool<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) -> u32 {
        self.intern_type(SpvTyKey::Bool, alloc)
    }

    #[inline]
    fn ty_u32<A: Allocator>(&mut self, alloc: &BrandedAlloc<'id, A>) -> u32 {
        self.intern_type(SpvTyKey::Int { width: 32, signed: 0 }, alloc)
    }

    #[inline]
    fn ty_scalar<A: Allocator>(
        &mut self,
        s: ScalarTy,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<u32, LowerGpuError> {
        Ok(match s {
            ScalarTy::Bool => self.ty_bool(alloc),
            ScalarTy::I32 => self.intern_type(SpvTyKey::Int { width: 32, signed: 1 }, alloc),
            ScalarTy::U32 => self.intern_type(SpvTyKey::Int { width: 32, signed: 0 }, alloc),
            ScalarTy::I64 => self.intern_type(SpvTyKey::Int { width: 64, signed: 1 }, alloc),
            ScalarTy::U64 => self.intern_type(SpvTyKey::Int { width: 64, signed: 0 }, alloc),
            ScalarTy::F32 => self.intern_type(SpvTyKey::Float { width: 32 }, alloc),
            ScalarTy::F64 => self.intern_type(SpvTyKey::Float { width: 64 }, alloc),
            ScalarTy::I8
            | ScalarTy::I16
            | ScalarTy::U8
            | ScalarTy::U16
            | ScalarTy::Fp8
            | ScalarTy::F16
            | ScalarTy::Bf16 => {
                return Err(LowerGpuError::UnsupportedType { ty: s, target: "SPIR-V" });
            }
        })
    }

    #[inline]
    fn ty_ptr<A: Allocator>(
        &mut self,
        storage: u32,
        pointee: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> u32 {
        self.intern_type(SpvTyKey::Ptr { storage, pointee }, alloc)
    }

    fn intern_const<A: Allocator>(
        &mut self,
        key: SpvConstKey,
        alloc: &BrandedAlloc<'id, A>,
    ) -> u32 {
        for &(k, id) in self.const_cache.as_slice() {
            if k == key {
                return id;
            }
        }
        let id = match key {
            SpvConstKey::Bool(b) => {
                let ty = self.ty_bool(alloc);
                let cid = self.fresh_id();
                emit_inst(
                    self.sec_types,
                    alloc,
                    if b { OP_CONSTANT_TRUE } else { OP_CONSTANT_FALSE },
                    &[ty, cid],
                );
                cid
            }
            SpvConstKey::U32(v) => {
                let ty = self.intern_type(SpvTyKey::Int { width: 32, signed: 0 }, alloc);
                let cid = self.fresh_id();
                emit_inst(self.sec_types, alloc, OP_CONSTANT, &[ty, cid, v]);
                cid
            }
            SpvConstKey::I32(v) => {
                let ty = self.intern_type(SpvTyKey::Int { width: 32, signed: 1 }, alloc);
                let cid = self.fresh_id();
                emit_inst(self.sec_types, alloc, OP_CONSTANT, &[ty, cid, v.cast_unsigned()]);
                cid
            }
            SpvConstKey::U64(v) => {
                let ty = self.intern_type(SpvTyKey::Int { width: 64, signed: 0 }, alloc);
                let cid = self.fresh_id();
                emit_inst(
                    self.sec_types,
                    alloc,
                    OP_CONSTANT,
                    &[ty, cid, u64_low_u32(v), u64_high_u32(v)],
                );
                cid
            }
            SpvConstKey::I64(v) => {
                let ty = self.intern_type(SpvTyKey::Int { width: 64, signed: 1 }, alloc);
                let cid = self.fresh_id();
                let u = v.cast_unsigned();
                emit_inst(
                    self.sec_types,
                    alloc,
                    OP_CONSTANT,
                    &[ty, cid, u64_low_u32(u), u64_high_u32(u)],
                );
                cid
            }
            SpvConstKey::F32(bits) => {
                let ty = self.intern_type(SpvTyKey::Float { width: 32 }, alloc);
                let cid = self.fresh_id();
                emit_inst(self.sec_types, alloc, OP_CONSTANT, &[ty, cid, bits]);
                cid
            }
            SpvConstKey::F64(bits) => {
                let ty = self.intern_type(SpvTyKey::Float { width: 64 }, alloc);
                let cid = self.fresh_id();
                emit_inst(
                    self.sec_types,
                    alloc,
                    OP_CONSTANT,
                    &[ty, cid, u64_low_u32(bits), u64_high_u32(bits)],
                );
                cid
            }
        };
        self.const_cache.push(alloc, (key, id));
        id
    }

    fn alloc_fn_var<A: Allocator>(&mut self, ty_id: u32, alloc: &BrandedAlloc<'id, A>) -> u32 {
        let ptr_ty = self.ty_ptr(STORAGE_FUNCTION, ty_id, alloc);
        let vid = self.fresh_id();
        emit_inst(self.sec_func_vars, alloc, OP_VARIABLE, &[ptr_ty, vid, STORAGE_FUNCTION]);
        vid
    }

    fn load_val<A: Allocator>(
        &mut self,
        v: ValId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<u32, LowerGpuError> {
        let scalar = self.module.val_ty(v).and_then(AirGpuTy::scalar).unwrap_or(ScalarTy::U32);
        let ty_id = self.ty_scalar(scalar, alloc)?;
        let var = self.val_vars.get(v.index()).copied().unwrap_or(0);
        let tmp = self.fresh_id();
        emit_inst(self.sec_body, alloc, OP_LOAD, &[ty_id, tmp, var]);
        Ok(tmp)
    }

    fn store_val<A: Allocator>(&mut self, v: ValId, ssa: u32, alloc: &BrandedAlloc<'id, A>) {
        let var = self.val_vars.get(v.index()).copied().unwrap_or(0);
        if var != 0 {
            emit_inst(self.sec_body, alloc, OP_STORE, &[var, ssa]);
        }
    }

    fn copy_vals<A: Allocator>(
        &mut self,
        dsts: &[ValId],
        srcs: &[ValId],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), LowerGpuError> {
        for (&d, &s) in dsts.iter().zip(srcs.iter()) {
            if self.module.val_ty(d).and_then(AirGpuTy::scalar).is_some() {
                let val = self.load_val(s, alloc)?;
                self.store_val(d, val, alloc);
            }
        }
        Ok(())
    }

    fn emit_fuel_guard<A: Allocator>(&mut self, merge_lbl: u32, alloc: &BrandedAlloc<'id, A>) {
        if self.fuel_var == 0 {
            return;
        }
        let u32_ty = self.ty_u32(alloc);
        let bool_ty = self.ty_bool(alloc);
        let c0 = self.intern_const(SpvConstKey::U32(0), alloc);
        let c1 = self.intern_const(SpvConstKey::U32(1), alloc);
        let cur = self.fresh_id();
        emit_inst(self.sec_body, alloc, OP_LOAD, &[u32_ty, cur, self.fuel_var]);
        let is_zero = self.fresh_id();
        emit_inst(self.sec_body, alloc, OP_I_EQUAL, &[bool_ty, is_zero, cur, c0]);
        let ok_lbl = self.fresh_id();
        emit_inst(self.sec_body, alloc, OP_SELECTION_MERGE, &[ok_lbl, 0]);
        emit_inst(self.sec_body, alloc, OP_BRANCH_CONDITIONAL, &[is_zero, merge_lbl, ok_lbl]);
        emit_inst(self.sec_body, alloc, OP_LABEL, &[ok_lbl]);
        let dec = self.fresh_id();
        emit_inst(self.sec_body, alloc, OP_I_SUB, &[u32_ty, dec, cur, c1]);
        emit_inst(self.sec_body, alloc, OP_STORE, &[self.fuel_var, dec]);
    }

    fn emit_buf_gep<A: Allocator>(
        &mut self,
        buf: ValId,
        idx_ssa: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(u32, u32), LowerGpuError> {
        let info = self.buf_infos.get(buf.index()).copied().unwrap_or(BufInfo::EMPTY);
        let elem_ty = self.ty_scalar(info.elem, alloc)?;
        let elem_ptr_ty = self.ty_ptr(info.storage, elem_ty, alloc);
        let gep = self.fresh_id();
        if info.wrapped_in_struct {
            let c0 = self.intern_const(SpvConstKey::U32(0), alloc);
            emit_inst(
                self.sec_body,
                alloc,
                OP_ACCESS_CHAIN,
                &[elem_ptr_ty, gep, info.var_id, c0, idx_ssa],
            );
        } else {
            emit_inst(
                self.sec_body,
                alloc,
                OP_ACCESS_CHAIN,
                &[elem_ptr_ty, gep, info.var_id, idx_ssa],
            );
        }
        Ok((elem_ty, gep))
    }

    fn emit_simple_node<A: Allocator>(
        &mut self,
        kind: NodeKind,
        outs: &[ValId],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), LowerGpuError> {
        match kind {
            NodeKind::ConstI32(v) => {
                let c = self.intern_const(SpvConstKey::I32(v), alloc);
                self.store_val(outs[0], c, alloc);
            }
            NodeKind::ConstU32(v) => {
                let c = self.intern_const(SpvConstKey::U32(v), alloc);
                self.store_val(outs[0], c, alloc);
            }
            NodeKind::ConstI64(v) => {
                let c = self.intern_const(SpvConstKey::I64(v), alloc);
                self.store_val(outs[0], c, alloc);
            }
            NodeKind::ConstF32(bits) => {
                let c = self.intern_const(SpvConstKey::F32(bits), alloc);
                self.store_val(outs[0], c, alloc);
            }
            NodeKind::ConstBool(v) => {
                let c = self.intern_const(SpvConstKey::Bool(v), alloc);
                self.store_val(outs[0], c, alloc);
            }
            NodeKind::GpuThreadId { axis } => {
                self.emit_gpu_builtin(GpuBuiltinKind::GlobalId, axis, outs[0], alloc);
            }
            NodeKind::GpuBuiltin { kind: bk, axis } => {
                self.emit_gpu_builtin(bk, axis, outs[0], alloc);
            }
            NodeKind::Barrier { scope, .. } => {
                let exec_scope = self.intern_const(
                    SpvConstKey::U32(match scope {
                        BarrierScope::Workgroup => SCOPE_WORKGROUP,
                        BarrierScope::Subgroup => SCOPE_SUBGROUP,
                    }),
                    alloc,
                );
                let mem_scope = self.intern_const(SpvConstKey::U32(SCOPE_WORKGROUP), alloc);
                let sem = self.intern_const(SpvConstKey::U32(SEMANTICS_WORKGROUP_ACQ_REL), alloc);
                emit_inst(self.sec_body, alloc, OP_CONTROL_BARRIER, &[exec_scope, mem_scope, sem]);
            }
            NodeKind::MatMulTile { .. } | NodeKind::AttentionTile { .. } => {
                return Err(LowerGpuError::UnsupportedOperation {
                    what: "SPIR-V: tensor tile operations require target-specific lowering",
                });
            }
            NodeKind::Unary { op, arg } => {
                let a = self.load_val(arg, alloc)?;
                let src_s =
                    self.module.val_ty(arg).and_then(AirGpuTy::scalar).unwrap_or(ScalarTy::F32);
                let dst_s = self.module.val_ty(outs[0]).and_then(AirGpuTy::scalar).unwrap_or(src_s);
                let dst_ty = self.ty_scalar(dst_s, alloc)?;
                let res = self.emit_unary_ssa(op, src_s, dst_s, dst_ty, a, alloc)?;
                self.store_val(outs[0], res, alloc);
            }
            NodeKind::Binary { op, lhs, rhs } => {
                let l = self.load_val(lhs, alloc)?;
                let r = self.load_val(rhs, alloc)?;
                let lhs_s =
                    self.module.val_ty(lhs).and_then(AirGpuTy::scalar).unwrap_or(ScalarTy::I32);
                let dst_s = self.module.val_ty(outs[0]).and_then(AirGpuTy::scalar).unwrap_or(lhs_s);
                let dst_ty = self.ty_scalar(dst_s, alloc)?;
                let res = self.emit_binary_ssa(op, lhs_s, dst_ty, l, r, alloc)?;
                self.store_val(outs[0], res, alloc);
            }
            NodeKind::Select { cond, if_true, if_false } => {
                let c = self.load_val(cond, alloc)?;
                let t = self.load_val(if_true, alloc)?;
                let f = self.load_val(if_false, alloc)?;
                let dst_s =
                    self.module.val_ty(outs[0]).and_then(AirGpuTy::scalar).unwrap_or(ScalarTy::F32);
                let dst_ty = self.ty_scalar(dst_s, alloc)?;
                let res = self.fresh_id();
                emit_inst(self.sec_body, alloc, OP_SELECT, &[dst_ty, res, c, t, f]);
                self.store_val(outs[0], res, alloc);
            }
            NodeKind::Load { buf, idx, .. } | NodeKind::SoaField { base: buf, idx, .. } => {
                let idx_ssa = self.load_val(idx, alloc)?;
                let (elem_ty, gep) = self.emit_buf_gep(buf, idx_ssa, alloc)?;
                let loaded = self.fresh_id();
                emit_inst(self.sec_body, alloc, OP_LOAD, &[elem_ty, loaded, gep]);
                self.store_val(outs[0], loaded, alloc);
            }
            NodeKind::Store { buf, idx, val, .. } => {
                check_spirv_store(self.module, buf)?;
                let idx_ssa = self.load_val(idx, alloc)?;
                let v_ssa = self.load_val(val, alloc)?;
                let (_, gep) = self.emit_buf_gep(buf, idx_ssa, alloc)?;
                emit_inst(self.sec_body, alloc, OP_STORE, &[gep, v_ssa]);
            }
            NodeKind::AtomicAddU32 { buf, idx, val, .. }
            | NodeKind::AtomicAddU64 { buf, idx, val, .. } => {
                let scope_val = check_spirv_atomic_scope(self.module, buf)?;
                let idx_ssa = self.load_val(idx, alloc)?;
                let v_ssa = self.load_val(val, alloc)?;
                let (elem_ty, gep) = self.emit_buf_gep(buf, idx_ssa, alloc)?;
                let scope_id = self.intern_const(SpvConstKey::U32(scope_val), alloc);
                let sem_id = self.intern_const(SpvConstKey::U32(SEMANTICS_NONE), alloc);
                let res = self.fresh_id();
                emit_inst(
                    self.sec_body,
                    alloc,
                    OP_ATOMIC_I_ADD,
                    &[elem_ty, res, gep, scope_id, sem_id, v_ssa],
                );
                self.store_val(outs[0], res, alloc);
            }
            NodeKind::AtomicMinU32 { buf, idx, val, .. }
            | NodeKind::AtomicMinU64 { buf, idx, val, .. } => {
                let scope_val = check_spirv_atomic_scope(self.module, buf)?;
                let idx_ssa = self.load_val(idx, alloc)?;
                let v_ssa = self.load_val(val, alloc)?;
                let (elem_ty, gep) = self.emit_buf_gep(buf, idx_ssa, alloc)?;
                let scope_id = self.intern_const(SpvConstKey::U32(scope_val), alloc);
                let sem_id = self.intern_const(SpvConstKey::U32(SEMANTICS_NONE), alloc);
                let res = self.fresh_id();
                emit_inst(
                    self.sec_body,
                    alloc,
                    OP_ATOMIC_U_MIN,
                    &[elem_ty, res, gep, scope_id, sem_id, v_ssa],
                );
                self.store_val(outs[0], res, alloc);
            }
            NodeKind::AtomicCasU32 { buf, idx, expected, desired, .. } => {
                let scope_val = check_spirv_atomic_scope(self.module, buf)?;
                let idx_ssa = self.load_val(idx, alloc)?;
                let exp_ssa = self.load_val(expected, alloc)?;
                let des_ssa = self.load_val(desired, alloc)?;
                let (elem_ty, gep) = self.emit_buf_gep(buf, idx_ssa, alloc)?;
                let scope_id = self.intern_const(SpvConstKey::U32(scope_val), alloc);
                let sem_id = self.intern_const(SpvConstKey::U32(SEMANTICS_NONE), alloc);
                let res = self.fresh_id();
                // SPIR-V OpAtomicCompareExchange order: Pointer, Memory, Equal, Unequal, Value (desired), Comparator (expected).
                emit_inst(
                    self.sec_body,
                    alloc,
                    OP_ATOMIC_COMPARE_EXCHANGE,
                    &[elem_ty, res, gep, scope_id, sem_id, sem_id, des_ssa, exp_ssa],
                );
                self.store_val(outs[0], res, alloc);
            }
            NodeKind::If { .. }
            | NodeKind::Switch { .. }
            | NodeKind::For { .. }
            | NodeKind::While { .. }
            | NodeKind::Source { .. }
            | NodeKind::Map { .. }
            | NodeKind::Filter { .. }
            | NodeKind::Zip { .. }
            | NodeKind::Reduce { .. }
            | NodeKind::Scan { .. }
            | NodeKind::Tile { .. }
            | NodeKind::FusedPipeline { .. } => {
                return Err(LowerGpuError::UnsupportedOperation {
                    what: "SPIR-V: structured or stream node reached simple node emitter",
                });
            }
        }
        Ok(())
    }

    fn emit_gpu_builtin<A: Allocator>(
        &mut self,
        kind: GpuBuiltinKind,
        axis: u8,
        out_val: ValId,
        alloc: &BrandedAlloc<'id, A>,
    ) {
        let var = self.builtin_vars.get(gpu_builtin_slot(kind)).copied().unwrap_or(0);
        let u32_ty = self.ty_u32(alloc);
        let v3_ty = self.intern_type(SpvTyKey::Vec { elem: u32_ty, count: 3 }, alloc);
        let loaded = self.fresh_id();
        emit_inst(self.sec_body, alloc, OP_LOAD, &[v3_ty, loaded, var]);
        let comp = self.fresh_id();
        emit_inst(
            self.sec_body,
            alloc,
            OP_COMPOSITE_EXTRACT,
            &[u32_ty, comp, loaded, u32::from(axis.min(2))],
        );
        self.store_val(out_val, comp, alloc);
    }

    fn emit_unary_ssa<A: Allocator>(
        &mut self,
        op: UnaryOp,
        src_s: ScalarTy,
        dst_s: ScalarTy,
        dst_ty: u32,
        a: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<u32, LowerGpuError> {
        Ok(match op {
            UnaryOp::Neg => {
                let res = self.fresh_id();
                let spv_op = if src_s.is_float() { OP_F_NEGATE } else { OP_S_NEGATE };
                emit_inst(self.sec_body, alloc, spv_op, &[dst_ty, res, a]);
                res
            }
            UnaryOp::Not => {
                let res = self.fresh_id();
                let spv_op = if src_s == ScalarTy::Bool { OP_LOGICAL_NOT } else { OP_NOT };
                emit_inst(self.sec_body, alloc, spv_op, &[dst_ty, res, a]);
                res
            }
            UnaryOp::Abs => {
                if src_s.is_float() {
                    let res = self.fresh_id();
                    emit_inst(
                        self.sec_body,
                        alloc,
                        OP_EXT_INST,
                        &[dst_ty, res, self.glsl_ext_id, GLSL_FABS, a],
                    );
                    res
                } else if src_s.is_signed_int() {
                    let res = self.fresh_id();
                    emit_inst(
                        self.sec_body,
                        alloc,
                        OP_EXT_INST,
                        &[dst_ty, res, self.glsl_ext_id, GLSL_SABS, a],
                    );
                    res
                } else {
                    a
                }
            }
            UnaryOp::Sqrt => self.emit_glsl_unary(GLSL_SQRT, dst_ty, a, alloc),
            UnaryOp::Exp => self.emit_glsl_unary(GLSL_EXP, dst_ty, a, alloc),
            UnaryOp::Sin => self.emit_glsl_unary(GLSL_SIN, dst_ty, a, alloc),
            UnaryOp::Cos => self.emit_glsl_unary(GLSL_COS, dst_ty, a, alloc),
            UnaryOp::Floor => self.emit_glsl_unary(GLSL_FLOOR, dst_ty, a, alloc),
            UnaryOp::Fract => self.emit_glsl_unary(GLSL_FRACT, dst_ty, a, alloc),
            UnaryOp::Rsqrt => self.emit_glsl_unary(GLSL_INVERSE_SQRT, dst_ty, a, alloc),
            UnaryOp::Cast(_) => self.emit_cast_ssa(src_s, dst_s, dst_ty, a, alloc)?,
        })
    }

    fn emit_glsl_unary<A: Allocator>(
        &mut self,
        ext_op: u32,
        dst_ty: u32,
        a: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> u32 {
        let res = self.fresh_id();
        emit_inst(self.sec_body, alloc, OP_EXT_INST, &[dst_ty, res, self.glsl_ext_id, ext_op, a]);
        res
    }

    fn emit_cast_ssa<A: Allocator>(
        &mut self,
        src_s: ScalarTy,
        dst_s: ScalarTy,
        dst_ty: u32,
        a: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<u32, LowerGpuError> {
        if src_s == dst_s {
            return Ok(a);
        }
        if src_s == ScalarTy::Bool {
            let (c1, c0) = match dst_s {
                ScalarTy::I32 => (
                    self.intern_const(SpvConstKey::I32(1), alloc),
                    self.intern_const(SpvConstKey::I32(0), alloc),
                ),
                ScalarTy::U32 => (
                    self.intern_const(SpvConstKey::U32(1), alloc),
                    self.intern_const(SpvConstKey::U32(0), alloc),
                ),
                ScalarTy::I64 => (
                    self.intern_const(SpvConstKey::I64(1), alloc),
                    self.intern_const(SpvConstKey::I64(0), alloc),
                ),
                ScalarTy::U64 => (
                    self.intern_const(SpvConstKey::U64(1), alloc),
                    self.intern_const(SpvConstKey::U64(0), alloc),
                ),
                ScalarTy::F32 => (
                    self.intern_const(SpvConstKey::F32(1.0_f32.to_bits()), alloc),
                    self.intern_const(SpvConstKey::F32(0.0_f32.to_bits()), alloc),
                ),
                ScalarTy::F64 => (
                    self.intern_const(SpvConstKey::F64(1.0_f64.to_bits()), alloc),
                    self.intern_const(SpvConstKey::F64(0.0_f64.to_bits()), alloc),
                ),
                ScalarTy::Bool => return Ok(a),
                ScalarTy::I8
                | ScalarTy::I16
                | ScalarTy::U8
                | ScalarTy::U16
                | ScalarTy::Fp8
                | ScalarTy::F16
                | ScalarTy::Bf16 => {
                    return Err(LowerGpuError::UnsupportedType { ty: dst_s, target: "SPIR-V" });
                }
            };
            let res = self.fresh_id();
            emit_inst(self.sec_body, alloc, OP_SELECT, &[dst_ty, res, a, c1, c0]);
            return Ok(res);
        }
        if dst_s == ScalarTy::Bool {
            let zero = match src_s {
                ScalarTy::I32 => self.intern_const(SpvConstKey::I32(0), alloc),
                ScalarTy::U32 => self.intern_const(SpvConstKey::U32(0), alloc),
                ScalarTy::I64 => self.intern_const(SpvConstKey::I64(0), alloc),
                ScalarTy::U64 => self.intern_const(SpvConstKey::U64(0), alloc),
                ScalarTy::F32 => self.intern_const(SpvConstKey::F32(0.0_f32.to_bits()), alloc),
                ScalarTy::F64 => self.intern_const(SpvConstKey::F64(0.0_f64.to_bits()), alloc),
                ScalarTy::Bool => return Ok(a),
                ScalarTy::I8
                | ScalarTy::I16
                | ScalarTy::U8
                | ScalarTy::U16
                | ScalarTy::Fp8
                | ScalarTy::F16
                | ScalarTy::Bf16 => {
                    return Err(LowerGpuError::UnsupportedType {
                        ty: if src_s == ScalarTy::Bool { dst_s } else { src_s },
                        target: "SPIR-V",
                    });
                }
            };
            let res = self.fresh_id();
            let op = if src_s.is_float() { OP_F_UNORD_NOT_EQUAL } else { OP_I_NOT_EQUAL };
            emit_inst(self.sec_body, alloc, op, &[dst_ty, res, a, zero]);
            return Ok(res);
        }
        let res = self.fresh_id();
        match (src_s.is_float(), dst_s.is_float()) {
            (true, true) => emit_inst(self.sec_body, alloc, OP_F_CONVERT, &[dst_ty, res, a]),
            (true, false) => {
                let op = if dst_s.is_signed_int() { OP_CONVERT_F_TO_S } else { OP_CONVERT_F_TO_U };
                emit_inst(self.sec_body, alloc, op, &[dst_ty, res, a]);
            }
            (false, true) => {
                let op = if src_s.is_signed_int() { OP_CONVERT_S_TO_F } else { OP_CONVERT_U_TO_F };
                emit_inst(self.sec_body, alloc, op, &[dst_ty, res, a]);
            }
            (false, false) => {
                if src_s.byte_width() == dst_s.byte_width() {
                    emit_inst(self.sec_body, alloc, OP_BITCAST, &[dst_ty, res, a]);
                } else {
                    let op = if dst_s.is_signed_int() { OP_S_CONVERT } else { OP_U_CONVERT };
                    emit_inst(self.sec_body, alloc, op, &[dst_ty, res, a]);
                }
            }
        }
        Ok(res)
    }

    fn emit_binary_ssa<A: Allocator>(
        &mut self,
        op: BinaryOp,
        lhs_s: ScalarTy,
        dst_ty: u32,
        l: u32,
        r: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<u32, LowerGpuError> {
        let res = self.fresh_id();
        if lhs_s == ScalarTy::Bool {
            let opcode = match op {
                BinaryOp::Eq => OP_LOGICAL_EQUAL,
                BinaryOp::Ne | BinaryOp::Xor => OP_LOGICAL_NOT_EQUAL,
                BinaryOp::Or => OP_LOGICAL_OR,
                BinaryOp::And => OP_LOGICAL_AND,
                _ => {
                    return Err(LowerGpuError::UnsupportedOperation {
                        what: "SPIR-V: invalid boolean binary operation",
                    });
                }
            };
            emit_inst(self.sec_body, alloc, opcode, &[dst_ty, res, l, r]);
        } else if lhs_s.is_float() {
            match op {
                BinaryOp::Add => emit_inst(self.sec_body, alloc, OP_F_ADD, &[dst_ty, res, l, r]),
                BinaryOp::Sub => emit_inst(self.sec_body, alloc, OP_F_SUB, &[dst_ty, res, l, r]),
                BinaryOp::Mul => emit_inst(self.sec_body, alloc, OP_F_MUL, &[dst_ty, res, l, r]),
                BinaryOp::Div => emit_inst(self.sec_body, alloc, OP_F_DIV, &[dst_ty, res, l, r]),
                BinaryOp::Rem => emit_inst(self.sec_body, alloc, OP_F_REM, &[dst_ty, res, l, r]),
                BinaryOp::Min => emit_inst(
                    self.sec_body,
                    alloc,
                    OP_EXT_INST,
                    &[dst_ty, res, self.glsl_ext_id, GLSL_FMIN, l, r],
                ),
                BinaryOp::Max => emit_inst(
                    self.sec_body,
                    alloc,
                    OP_EXT_INST,
                    &[dst_ty, res, self.glsl_ext_id, GLSL_FMAX, l, r],
                ),
                BinaryOp::Pow => emit_inst(
                    self.sec_body,
                    alloc,
                    OP_EXT_INST,
                    &[dst_ty, res, self.glsl_ext_id, GLSL_POW, l, r],
                ),
                BinaryOp::Atan2 => emit_inst(
                    self.sec_body,
                    alloc,
                    OP_EXT_INST,
                    &[dst_ty, res, self.glsl_ext_id, GLSL_ATAN2, l, r],
                ),
                BinaryOp::Eq => {
                    emit_inst(self.sec_body, alloc, OP_F_ORD_EQUAL, &[dst_ty, res, l, r]);
                }
                BinaryOp::Ne => {
                    emit_inst(self.sec_body, alloc, OP_F_UNORD_NOT_EQUAL, &[dst_ty, res, l, r]);
                }
                BinaryOp::Lt => {
                    emit_inst(self.sec_body, alloc, OP_F_ORD_LESS_THAN, &[dst_ty, res, l, r]);
                }
                BinaryOp::Le => {
                    emit_inst(self.sec_body, alloc, OP_F_ORD_LESS_THAN_EQUAL, &[dst_ty, res, l, r]);
                }
                BinaryOp::Gt => {
                    emit_inst(self.sec_body, alloc, OP_F_ORD_GREATER_THAN, &[dst_ty, res, l, r]);
                }
                BinaryOp::Ge => {
                    emit_inst(
                        self.sec_body,
                        alloc,
                        OP_F_ORD_GREATER_THAN_EQUAL,
                        &[dst_ty, res, l, r],
                    );
                }
                BinaryOp::And | BinaryOp::Or | BinaryOp::Xor | BinaryOp::Shl | BinaryOp::Shr => {
                    return Err(LowerGpuError::UnsupportedOperation {
                        what: "SPIR-V: bitwise operations require integer operands",
                    });
                }
            }
        } else {
            let signed = lhs_s.is_signed_int();
            match op {
                BinaryOp::Add => emit_inst(self.sec_body, alloc, OP_I_ADD, &[dst_ty, res, l, r]),
                BinaryOp::Sub => emit_inst(self.sec_body, alloc, OP_I_SUB, &[dst_ty, res, l, r]),
                BinaryOp::Mul => emit_inst(self.sec_body, alloc, OP_I_MUL, &[dst_ty, res, l, r]),
                BinaryOp::Pow | BinaryOp::Atan2 => {
                    return Err(LowerGpuError::UnsupportedOperation {
                        what: "SPIR-V: pow and atan2 require floating-point operands",
                    });
                }
                BinaryOp::Div => emit_inst(
                    self.sec_body,
                    alloc,
                    if signed { OP_S_DIV } else { OP_U_DIV },
                    &[dst_ty, res, l, r],
                ),
                BinaryOp::Rem => emit_inst(
                    self.sec_body,
                    alloc,
                    if signed { OP_S_REM } else { OP_U_MOD },
                    &[dst_ty, res, l, r],
                ),
                BinaryOp::Min => emit_inst(
                    self.sec_body,
                    alloc,
                    OP_EXT_INST,
                    &[
                        dst_ty,
                        res,
                        self.glsl_ext_id,
                        if signed { GLSL_SMIN } else { GLSL_UMIN },
                        l,
                        r,
                    ],
                ),
                BinaryOp::Max => emit_inst(
                    self.sec_body,
                    alloc,
                    OP_EXT_INST,
                    &[
                        dst_ty,
                        res,
                        self.glsl_ext_id,
                        if signed { GLSL_SMAX } else { GLSL_UMAX },
                        l,
                        r,
                    ],
                ),
                BinaryOp::And => {
                    emit_inst(self.sec_body, alloc, OP_BITWISE_AND, &[dst_ty, res, l, r]);
                }
                BinaryOp::Or => {
                    emit_inst(self.sec_body, alloc, OP_BITWISE_OR, &[dst_ty, res, l, r]);
                }
                BinaryOp::Xor => {
                    emit_inst(self.sec_body, alloc, OP_BITWISE_XOR, &[dst_ty, res, l, r]);
                }
                BinaryOp::Shl => {
                    emit_inst(self.sec_body, alloc, OP_SHIFT_LEFT_LOGICAL, &[dst_ty, res, l, r]);
                }
                BinaryOp::Shr => emit_inst(
                    self.sec_body,
                    alloc,
                    if signed { OP_SHIFT_RIGHT_ARITHMETIC } else { OP_SHIFT_RIGHT_LOGICAL },
                    &[dst_ty, res, l, r],
                ),
                BinaryOp::Eq => emit_inst(self.sec_body, alloc, OP_I_EQUAL, &[dst_ty, res, l, r]),
                BinaryOp::Ne => {
                    emit_inst(self.sec_body, alloc, OP_I_NOT_EQUAL, &[dst_ty, res, l, r]);
                }
                BinaryOp::Lt => emit_inst(
                    self.sec_body,
                    alloc,
                    if signed { OP_S_LESS_THAN } else { OP_U_LESS_THAN },
                    &[dst_ty, res, l, r],
                ),
                BinaryOp::Le => emit_inst(
                    self.sec_body,
                    alloc,
                    if signed { OP_S_LESS_THAN_EQUAL } else { OP_U_LESS_THAN_EQUAL },
                    &[dst_ty, res, l, r],
                ),
                BinaryOp::Gt => emit_inst(
                    self.sec_body,
                    alloc,
                    if signed { OP_S_GREATER_THAN } else { OP_U_GREATER_THAN },
                    &[dst_ty, res, l, r],
                ),
                BinaryOp::Ge => emit_inst(
                    self.sec_body,
                    alloc,
                    if signed { OP_S_GREATER_THAN_EQUAL } else { OP_U_GREATER_THAN_EQUAL },
                    &[dst_ty, res, l, r],
                ),
            }
        }
        Ok(res)
    }

    fn emit_monoid_ssa<A: Allocator>(
        &mut self,
        op: MonoidOp,
        scalar: ScalarTy,
        dst_ty: u32,
        acc: u32,
        val: u32,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<u32, LowerGpuError> {
        let bin = match op {
            MonoidOp::Add => BinaryOp::Add,
            MonoidOp::Mul => BinaryOp::Mul,
            MonoidOp::Min => BinaryOp::Min,
            MonoidOp::Max => BinaryOp::Max,
        };
        self.emit_binary_ssa(bin, scalar, dst_ty, acc, val, alloc)
    }

    fn emit_pure_region<A: Allocator>(
        &mut self,
        region: RegionId,
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), LowerGpuError> {
        for &nid in self.module.region_nodes(region) {
            let Some(&kind) = self.module.node_kinds().get(nid.index()) else { continue };
            let outs = self.module.node_outputs(nid);
            self.emit_simple_node(kind, outs, alloc)?;
        }
        Ok(())
    }

    fn emit_fused_pipeline<A: Allocator>(
        &mut self,
        source_buf: ValId,
        rhs_buf: Option<ValId>,
        len: u32,
        elem: ScalarTy,
        stages: RangeU32,
        sink: FusedSink,
        outs: &[ValId],
        alloc: &BrandedAlloc<'id, A>,
    ) -> Result<(), LowerGpuError> {
        match sink {
            FusedSink::Scan { out_buf, .. } | FusedSink::Store { out_buf } => {
                check_spirv_store(self.module, out_buf)?;
            }
            FusedSink::Reduce { .. } => {}
        }
        let acc_val = outs[0];
        let acc_scalar = self.module.val_ty(acc_val).and_then(AirGpuTy::scalar).unwrap_or(elem);

        // Initialize accumulator before the fused loop.
        match sink {
            FusedSink::Reduce { init, .. } | FusedSink::Scan { init, .. } => {
                let iv = self.load_val(init, alloc)?;
                self.store_val(acc_val, iv, alloc);
            }
            FusedSink::Store { .. } => {
                let c0 = self.intern_const(SpvConstKey::U32(0), alloc);
                self.store_val(acc_val, c0, alloc);
            }
        }

        let u32_ty = self.ty_u32(alloc);
        let bool_ty = self.ty_bool(alloc);
        let c0 = self.intern_const(SpvConstKey::U32(0), alloc);
        let c1 = self.intern_const(SpvConstKey::U32(1), alloc);
        let c_len = self.intern_const(SpvConstKey::U32(len), alloc);

        let i_var = self.alloc_fn_var(u32_ty, alloc);
        emit_inst(self.sec_body, alloc, OP_STORE, &[i_var, c0]);

        let hdr_lbl = self.fresh_id();
        let body_lbl = self.fresh_id();
        let cont_lbl = self.fresh_id();
        let merge_lbl = self.fresh_id();

        emit_inst(self.sec_body, alloc, OP_BRANCH, &[hdr_lbl]);
        emit_inst(self.sec_body, alloc, OP_LABEL, &[hdr_lbl]);
        let cur_i = self.fresh_id();
        emit_inst(self.sec_body, alloc, OP_LOAD, &[u32_ty, cur_i, i_var]);
        let cmp = self.fresh_id();
        emit_inst(self.sec_body, alloc, OP_U_LESS_THAN, &[bool_ty, cmp, cur_i, c_len]);
        emit_inst(self.sec_body, alloc, OP_LOOP_MERGE, &[merge_lbl, cont_lbl, 0]);
        emit_inst(self.sec_body, alloc, OP_BRANCH_CONDITIONAL, &[cmp, body_lbl, merge_lbl]);

        emit_inst(self.sec_body, alloc, OP_LABEL, &[body_lbl]);
        self.emit_fuel_guard(merge_lbl, alloc);
        let (src_ty, src_gep) = self.emit_buf_gep(source_buf, cur_i, alloc)?;
        let mut cur_ssa = self.fresh_id();
        emit_inst(self.sec_body, alloc, OP_LOAD, &[src_ty, cur_ssa, src_gep]);
        let mut cur_scalar = elem;

        let rhs_ssa = if let Some(rb) = rhs_buf {
            let (r_ty, r_gep) = self.emit_buf_gep(rb, cur_i, alloc)?;
            let loaded = self.fresh_id();
            emit_inst(self.sec_body, alloc, OP_LOAD, &[r_ty, loaded, r_gep]);
            Some(loaded)
        } else {
            None
        };

        for &stage in self.module.fused_stage_slice(stages) {
            match stage {
                FusedStage::Map { region } => {
                    let p0 = self.module.region_params(region)[0];
                    self.store_val(p0, cur_ssa, alloc);
                    self.emit_pure_region(region, alloc)?;
                    let res_v = self.module.region_results(region)[0];
                    cur_ssa = self.load_val(res_v, alloc)?;
                    if let Some(ns) = self.module.val_ty(res_v).and_then(AirGpuTy::scalar) {
                        cur_scalar = ns;
                    }
                }
                FusedStage::ZipMap { region } => {
                    let ps = self.module.region_params(region);
                    self.store_val(ps[0], cur_ssa, alloc);
                    if let Some(rs) = rhs_ssa {
                        self.store_val(ps[1], rs, alloc);
                    }
                    self.emit_pure_region(region, alloc)?;
                    let res_v = self.module.region_results(region)[0];
                    cur_ssa = self.load_val(res_v, alloc)?;
                    if let Some(ns) = self.module.val_ty(res_v).and_then(AirGpuTy::scalar) {
                        cur_scalar = ns;
                    }
                }
                FusedStage::Filter { region } => {
                    let p0 = self.module.region_params(region)[0];
                    self.store_val(p0, cur_ssa, alloc);
                    self.emit_pure_region(region, alloc)?;
                    let pred_v = self.module.region_results(region)[0];
                    let pred_ssa = self.load_val(pred_v, alloc)?;
                    let pass_lbl = self.fresh_id();
                    emit_inst(self.sec_body, alloc, OP_SELECTION_MERGE, &[pass_lbl, 0]);
                    emit_inst(
                        self.sec_body,
                        alloc,
                        OP_BRANCH_CONDITIONAL,
                        &[pred_ssa, pass_lbl, cont_lbl],
                    );
                    emit_inst(self.sec_body, alloc, OP_LABEL, &[pass_lbl]);
                }
            }
        }

        // Terminal sink update.
        let acc_ty = self.ty_scalar(acc_scalar, alloc)?;
        match sink {
            FusedSink::Reduce { op, .. } => {
                let acc_ssa = self.load_val(acc_val, alloc)?;
                let next_acc =
                    self.emit_monoid_ssa(op, cur_scalar, acc_ty, acc_ssa, cur_ssa, alloc)?;
                self.store_val(acc_val, next_acc, alloc);
            }
            FusedSink::Scan { op, out_buf, inclusive, .. } => {
                let acc_ssa = self.load_val(acc_val, alloc)?;
                let next_acc =
                    self.emit_monoid_ssa(op, cur_scalar, acc_ty, acc_ssa, cur_ssa, alloc)?;
                let (_, dst_gep) = self.emit_buf_gep(out_buf, cur_i, alloc)?;
                emit_inst(
                    self.sec_body,
                    alloc,
                    OP_STORE,
                    &[dst_gep, if inclusive { next_acc } else { acc_ssa }],
                );
                self.store_val(acc_val, next_acc, alloc);
            }
            FusedSink::Store { out_buf } => {
                let idx_ssa = self.load_val(acc_val, alloc)?;
                let (_, dst_gep) = self.emit_buf_gep(out_buf, idx_ssa, alloc)?;
                emit_inst(self.sec_body, alloc, OP_STORE, &[dst_gep, cur_ssa]);
                let next_cnt = self.fresh_id();
                emit_inst(self.sec_body, alloc, OP_I_ADD, &[u32_ty, next_cnt, idx_ssa, c1]);
                self.store_val(acc_val, next_cnt, alloc);
            }
        }

        emit_inst(self.sec_body, alloc, OP_BRANCH, &[cont_lbl]);
        emit_inst(self.sec_body, alloc, OP_LABEL, &[cont_lbl]);
        let i_cur = self.fresh_id();
        emit_inst(self.sec_body, alloc, OP_LOAD, &[u32_ty, i_cur, i_var]);
        let i_next = self.fresh_id();
        emit_inst(self.sec_body, alloc, OP_I_ADD, &[u32_ty, i_next, i_cur, c1]);
        emit_inst(self.sec_body, alloc, OP_STORE, &[i_var, i_next]);
        emit_inst(self.sec_body, alloc, OP_BRANCH, &[hdr_lbl]);

        emit_inst(self.sec_body, alloc, OP_LABEL, &[merge_lbl]);
        Ok(())
    }
}

/// Emits a valid SPIR-V 1.6 binary directly from verified RVSDG `module` (zero Relooper).
pub fn emit_spirv<'id, A: Allocator>(
    module: &AirGpuModule<'id>,
    verified: &VerifiedGpuAir,
    func_idx: usize,
    opts: GpuEmitOpts<'_>,
    alloc: &BrandedAlloc<'id, A>,
) -> Result<SpirvModule<'id>, LowerGpuError> {
    if !verified.matches_module(module) {
        return Err(LowerGpuError::ProofMismatch);
    }
    let Some(&func) = module.funcs.as_slice().get(func_idx) else {
        return Err(LowerGpuError::InvalidFuncIndex {
            index: func_idx,
            count: module.func_count(),
        });
    };

    let entry_name = opts.entry_name.unwrap_or_else(|| {
        let n = module.func_name(&func);
        if n.is_empty() { "air_gpu_kernel" } else { n }
    });
    let root = func.root_region;
    let wg = if func.is_gpu_kernel { func.workgroup_size } else { opts.workgroup_size };

    // Scan function regions for capabilities (Int64 / Int64Atomics / Float64) and used GPU builtins.
    let mut used_builtins = [false; 4];
    let mut uses_i64 = false;
    let mut uses_i64_atomics = false;
    let mut uses_f64 = false;
    {
        let mut scan_stack =
            LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, RegionId>| v.free(alloc));
        scan_stack.push(alloc, root);
        while let Some(rid) = scan_stack.pop() {
            for &value in module.region_params(rid).iter().chain(module.region_results(rid)) {
                if let Some(ty) = module.val_ty(value) {
                    check_spirv_type(ty)?;
                }
            }
            for &p in module.region_params(rid) {
                note_scalar_caps(module.val_ty(p), &mut uses_i64, &mut uses_f64);
            }
            for &nid in module.region_nodes(rid) {
                for &ov in module.node_outputs(nid) {
                    if let Some(ty) = module.val_ty(ov) {
                        check_spirv_type(ty)?;
                    }
                    note_scalar_caps(module.val_ty(ov), &mut uses_i64, &mut uses_f64);
                }
                let Some(&kind) = module.node_kinds().get(nid.index()) else { continue };
                match kind {
                    NodeKind::MatMulTile { .. } | NodeKind::AttentionTile { .. } => {
                        return Err(LowerGpuError::UnsupportedOperation {
                            what: "SPIR-V: tensor tile operations require target-specific lowering",
                        });
                    }
                    NodeKind::Tile { cute_tile: Some(_), .. } => {
                        return Err(LowerGpuError::UnsupportedOperation {
                            what: "SPIR-V: CuTe tile storage is unsupported",
                        });
                    }
                    NodeKind::GpuThreadId { .. } => {
                        used_builtins[0] = true;
                    }
                    NodeKind::GpuBuiltin { kind: bk, .. } => {
                        if let Some(slot) = used_builtins.get_mut(gpu_builtin_slot(bk)) {
                            *slot = true;
                        }
                    }
                    NodeKind::If { then_region, else_region, .. } => {
                        scan_stack.push(alloc, then_region);
                        scan_stack.push(alloc, else_region);
                    }
                    NodeKind::Switch { arms, default_region, .. } => {
                        scan_stack.push(alloc, default_region);
                        for &arm in module.switch_arm_slice(arms) {
                            scan_stack.push(alloc, arm.region);
                        }
                    }
                    NodeKind::For { body_region, .. } | NodeKind::Tile { body_region, .. } => {
                        scan_stack.push(alloc, body_region);
                    }
                    NodeKind::While { cond_region, body_region, .. } => {
                        scan_stack.push(alloc, cond_region);
                        scan_stack.push(alloc, body_region);
                    }
                    NodeKind::FusedPipeline { stages, .. } => {
                        for &st in module.fused_stage_slice(stages) {
                            let r = match st {
                                FusedStage::Map { region }
                                | FusedStage::ZipMap { region }
                                | FusedStage::Filter { region } => region,
                            };
                            scan_stack.push(alloc, r);
                        }
                    }
                    NodeKind::Source { .. }
                    | NodeKind::Map { .. }
                    | NodeKind::Filter { .. }
                    | NodeKind::Zip { .. }
                    | NodeKind::Reduce { .. }
                    | NodeKind::Scan { .. } => {
                        return Err(LowerGpuError::UnfusedStreamNode { node: nid });
                    }
                    NodeKind::AtomicAddU64 { .. } | NodeKind::AtomicMinU64 { .. } => {
                        uses_i64 = true;
                        uses_i64_atomics = true;
                    }
                    NodeKind::ConstI32(_)
                    | NodeKind::ConstU32(_)
                    | NodeKind::ConstI64(_)
                    | NodeKind::ConstF32(_)
                    | NodeKind::ConstBool(_)
                    | NodeKind::Unary { .. }
                    | NodeKind::Binary { .. }
                    | NodeKind::Select { .. }
                    | NodeKind::Load { .. }
                    | NodeKind::Store { .. }
                    | NodeKind::AtomicAddU32 { .. }
                    | NodeKind::AtomicMinU32 { .. }
                    | NodeKind::AtomicCasU32 { .. }
                    | NodeKind::SoaField { .. }
                    | NodeKind::Barrier { .. } => {}
                }
            }
        }
    }

    let mut sec_caps =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut sec_ext_import =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut sec_entry =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut sec_exec_mode =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut sec_decor =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut sec_types =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut sec_func_vars =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let mut sec_body =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));

    let mut type_cache =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, (SpvTyKey, u32)>| {
            v.free(alloc)
        });
    let mut const_cache =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, (SpvConstKey, u32)>| {
            v.free(alloc)
        });
    let mut val_vars =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    val_vars.resize(alloc, module.val_count(), 0);
    let mut buf_infos =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, BufInfo>| v.free(alloc));
    buf_infos.resize(
        alloc,
        module.val_count(),
        BufInfo {
            var_id: 0,
            elem: ScalarTy::F32,
            storage: STORAGE_STORAGE_BUFFER,
            wrapped_in_struct: true,
        },
    );
    let mut iface_vars =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));

    emit_inst(&mut sec_caps, alloc, OP_CAPABILITY, &[CAP_SHADER]);
    if uses_i64 {
        emit_inst(&mut sec_caps, alloc, OP_CAPABILITY, &[CAP_INT64]);
    }
    if uses_i64_atomics {
        emit_inst(&mut sec_caps, alloc, OP_CAPABILITY, &[CAP_INT64_ATOMICS]);
    }
    if uses_f64 {
        emit_inst(&mut sec_caps, alloc, OP_CAPABILITY, &[CAP_FLOAT64]);
    }

    let glsl_ext_id = 1u32;
    emit_inst_str(&mut sec_ext_import, alloc, OP_EXT_INST_IMPORT, &[glsl_ext_id], "GLSL.std.450");

    let mut ctx = SpvCtx {
        module,
        next_id: 2,
        glsl_ext_id,
        sec_decor: &mut sec_decor,
        sec_types: &mut sec_types,
        sec_func_vars: &mut sec_func_vars,
        sec_body: &mut sec_body,
        type_cache: &mut type_cache,
        const_cache: &mut const_cache,
        val_vars: val_vars.as_mut_slice(),
        buf_infos: buf_infos.as_mut_slice(),
        builtin_vars: [0; 4],
        fuel_var: 0,
    };

    // 1. Allocate interface variables for root parameters.
    let mut binding = 0u32;
    for &p in module.region_params(root) {
        match module.val_ty(p) {
            Some(AirGpuTy::Ptr { elem, space }) => {
                let elem_ty = ctx.ty_scalar(elem, alloc)?;
                let (storage, wrapped, var_id) = if space == AddrSpace::Shared {
                    let len =
                        module.shared_tile(p).map_or(256, |t| t.shared_bytes / elem.byte_width());
                    let len_const = ctx.intern_const(SpvConstKey::U32(len), alloc);
                    let arr_ty =
                        ctx.intern_type(SpvTyKey::Array { elem: elem_ty, len_const }, alloc);
                    let ptr_ty = ctx.ty_ptr(STORAGE_WORKGROUP, arr_ty, alloc);
                    let vid = ctx.fresh_id();
                    emit_inst(ctx.sec_types, alloc, OP_VARIABLE, &[ptr_ty, vid, STORAGE_WORKGROUP]);
                    (STORAGE_WORKGROUP, false, vid)
                } else {
                    let sc = if matches!(space, AddrSpace::Uniform | AddrSpace::Constant) {
                        STORAGE_UNIFORM
                    } else {
                        STORAGE_STORAGE_BUFFER
                    };
                    let rarr_ty = ctx.intern_type(
                        SpvTyKey::RuntimeArray { elem: elem_ty, stride: elem.byte_width() },
                        alloc,
                    );
                    let st_ty = ctx.intern_type(SpvTyKey::Struct1 { field: rarr_ty }, alloc);
                    let ptr_ty = ctx.ty_ptr(sc, st_ty, alloc);
                    let vid = ctx.fresh_id();
                    emit_inst(ctx.sec_types, alloc, OP_VARIABLE, &[ptr_ty, vid, sc]);
                    emit_inst(ctx.sec_decor, alloc, OP_DECORATE, &[vid, DEC_DESCRIPTOR_SET, 0]);
                    emit_inst(ctx.sec_decor, alloc, OP_DECORATE, &[vid, DEC_BINDING, binding]);
                    binding += 1;
                    (sc, true, vid)
                };
                iface_vars.push(alloc, var_id);
                if let Some(slot) = ctx.buf_infos.get_mut(p.index()) {
                    *slot = BufInfo { var_id, elem, storage, wrapped_in_struct: wrapped };
                }
            }
            Some(AirGpuTy::Scalar(s)) => {
                // Wrap scalar uniform in a Block struct at DescriptorSet 0, Binding `binding`,
                // and copy into a Function variable at entry so all scalar reads are uniform.
                let s_ty = ctx.ty_scalar(s, alloc)?;
                let st_ty = ctx.intern_type(SpvTyKey::Struct1 { field: s_ty }, alloc);
                let ptr_u_st = ctx.ty_ptr(STORAGE_UNIFORM, st_ty, alloc);
                let u_var = ctx.fresh_id();
                emit_inst(ctx.sec_types, alloc, OP_VARIABLE, &[ptr_u_st, u_var, STORAGE_UNIFORM]);
                emit_inst(ctx.sec_decor, alloc, OP_DECORATE, &[u_var, DEC_DESCRIPTOR_SET, 0]);
                emit_inst(ctx.sec_decor, alloc, OP_DECORATE, &[u_var, DEC_BINDING, binding]);
                binding += 1;
                iface_vars.push(alloc, u_var);

                let fn_var = ctx.alloc_fn_var(s_ty, alloc);
                if let Some(slot) = ctx.val_vars.get_mut(p.index()) {
                    *slot = fn_var;
                }
                let c0 = ctx.intern_const(SpvConstKey::U32(0), alloc);
                let ptr_u_s = ctx.ty_ptr(STORAGE_UNIFORM, s_ty, alloc);
                let gep = ctx.fresh_id();
                emit_inst(ctx.sec_body, alloc, OP_ACCESS_CHAIN, &[ptr_u_s, gep, u_var, c0]);
                let loaded = ctx.fresh_id();
                emit_inst(ctx.sec_body, alloc, OP_LOAD, &[s_ty, loaded, gep]);
                emit_inst(ctx.sec_body, alloc, OP_STORE, &[fn_var, loaded]);
            }
            Some(
                AirGpuTy::Unit
                | AirGpuTy::VecN { .. }
                | AirGpuTy::Tensor { .. }
                | AirGpuTy::State
                | AirGpuTy::Tuple { .. }
                | AirGpuTy::Stream { .. }
                | AirGpuTy::ZippedStream { .. }
                | AirGpuTy::Tile { .. },
            )
            | None => {}
        }
    }

    // 2. Allocate BuiltIn `Input` variables for any used GPU grid coordinates.
    let builtin_decs = [
        BUILTIN_GLOBAL_INVOCATION_ID,
        BUILTIN_LOCAL_INVOCATION_ID,
        BUILTIN_WORKGROUP_ID,
        BUILTIN_NUM_WORKGROUPS,
    ];
    for (idx, (&used, &dec)) in used_builtins.iter().zip(builtin_decs.iter()).enumerate() {
        if !used {
            continue;
        }
        let u32_ty = ctx.ty_u32(alloc);
        let v3_ty = ctx.intern_type(SpvTyKey::Vec { elem: u32_ty, count: 3 }, alloc);
        let ptr_ty = ctx.ty_ptr(STORAGE_INPUT, v3_ty, alloc);
        let vid = ctx.fresh_id();
        emit_inst(ctx.sec_types, alloc, OP_VARIABLE, &[ptr_ty, vid, STORAGE_INPUT]);
        emit_inst(ctx.sec_decor, alloc, OP_DECORATE, &[vid, DEC_BUILT_IN, dec]);
        iface_vars.push(alloc, vid);
        if let Some(slot) = ctx.builtin_vars.get_mut(idx) {
            *slot = vid;
        }
    }

    // 3. Allocate `Function`-storage variables for all non-root scalar values in the module.
    for v_idx in 0..module.val_count() {
        if ctx.val_vars.get(v_idx).copied().unwrap_or(0) != 0 {
            continue;
        }
        if let Some(AirGpuTy::Scalar(s)) = module.val_ty(ValId(usize_to_u32_sat(v_idx))) {
            let s_ty = ctx.ty_scalar(s, alloc)?;
            let fv = ctx.alloc_fn_var(s_ty, alloc);
            if let Some(slot) = ctx.val_vars.get_mut(v_idx) {
                *slot = fv;
            }
        }
    }

    // Optional loop fuel counter in entry block.
    if let Some(fuel) = opts.loop_fuel {
        let u32_ty = ctx.ty_u32(alloc);
        let fvar = ctx.alloc_fn_var(u32_ty, alloc);
        let c_fuel = ctx.intern_const(SpvConstKey::U32(fuel), alloc);
        emit_inst(ctx.sec_body, alloc, OP_STORE, &[fvar, c_fuel]);
        ctx.fuel_var = fvar;
    }

    // 4. Function declaration, EntryPoint, and ExecutionMode LocalSize.
    let void_ty = ctx.ty_void(alloc);
    let fn_ty = ctx.intern_type(SpvTyKey::FuncVoid { ret: void_ty }, alloc);
    let fn_id = ctx.fresh_id();
    emit_entry_point(
        &mut sec_entry,
        alloc,
        EXEC_MODEL_GL_COMPUTE,
        fn_id,
        entry_name,
        iface_vars.as_slice(),
    );
    emit_inst(
        &mut sec_exec_mode,
        alloc,
        OP_EXECUTION_MODE,
        &[fn_id, EXEC_MODE_LOCAL_SIZE, wg[0].max(1), wg[1].max(1), wg[2].max(1)],
    );

    let entry_lbl = ctx.fresh_id();

    // 5. Iterative RVSDG region lowering into structured SPIR-V blocks (zero Relooper!).
    let mut stack =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, SpvFrame>| v.free(alloc));
    stack.push(alloc, SpvFrame { region: root, next_node: 0, finish: SpvFinish::FuncRoot });

    while let Some(top) = stack.as_mut_slice().last_mut() {
        let rid = top.region;
        let nodes = module.region_nodes(rid);
        if let Some(&nid) = nodes.get(top.next_node) {
            top.next_node += 1;
            let Some(&kind) = module.node_kinds().get(nid.index()) else { continue };
            let outs = module.node_outputs(nid);
            let out_range =
                module.node_output_ranges().get(nid.index()).copied().unwrap_or(RangeU32::EMPTY);

            match kind {
                NodeKind::If { cond, inputs, then_region, else_region } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    let cond_ssa = ctx.load_val(cond, alloc)?;
                    let then_lbl = ctx.fresh_id();
                    let else_lbl = ctx.fresh_id();
                    let merge_lbl = ctx.fresh_id();

                    emit_inst(ctx.sec_body, alloc, OP_SELECTION_MERGE, &[merge_lbl, 0]);
                    emit_inst(
                        ctx.sec_body,
                        alloc,
                        OP_BRANCH_CONDITIONAL,
                        &[cond_ssa, then_lbl, else_lbl],
                    );
                    emit_inst(ctx.sec_body, alloc, OP_LABEL, &[then_lbl]);
                    ctx.copy_vals(
                        module.region_params(then_region),
                        module.val_slice(inputs),
                        alloc,
                    )?;

                    stack.push(
                        alloc,
                        SpvFrame {
                            region: then_region,
                            next_node: 0,
                            finish: SpvFinish::IfThen {
                                else_region,
                                else_lbl,
                                merge_lbl,
                                inputs,
                                node_outputs: out_range,
                            },
                        },
                    );
                }

                NodeKind::Switch { scrutinee, inputs, arms, default_region } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    let arm_slice = module.switch_arm_slice(arms);
                    if arm_slice.len() > MAX_SWITCH_ARMS {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_SWITCH_ARMS });
                    }
                    let sc_raw = ctx.load_val(scrutinee, alloc)?;
                    let sc_ty = module
                        .val_ty(scrutinee)
                        .and_then(AirGpuTy::scalar)
                        .unwrap_or(ScalarTy::U32);
                    let sc_ssa = if sc_ty.byte_width() > 4 {
                        let u32_ty = ctx.ty_u32(alloc);
                        let conv = ctx.fresh_id();
                        emit_inst(ctx.sec_body, alloc, OP_U_CONVERT, &[u32_ty, conv, sc_raw]);
                        conv
                    } else {
                        sc_raw
                    };

                    let mut arm_lbls = [0u32; MAX_SWITCH_ARMS];
                    for slot in arm_lbls.iter_mut().take(arm_slice.len()) {
                        *slot = ctx.fresh_id();
                    }
                    let default_lbl = ctx.fresh_id();
                    let merge_lbl = ctx.fresh_id();

                    let mut sw_ops =
                        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| {
                            v.free(alloc)
                        });
                    sw_ops.push(alloc, sc_ssa);
                    sw_ops.push(alloc, default_lbl);
                    for (arm, &lbl) in arm_slice.iter().zip(arm_lbls.iter()) {
                        sw_ops.push(alloc, u64_low_u32(arm.value));
                        sw_ops.push(alloc, lbl);
                    }
                    emit_inst(ctx.sec_body, alloc, OP_SELECTION_MERGE, &[merge_lbl, 0]);
                    emit_inst(ctx.sec_body, alloc, OP_SWITCH, sw_ops.as_slice());

                    if arm_slice.is_empty() {
                        emit_inst(ctx.sec_body, alloc, OP_LABEL, &[default_lbl]);
                        ctx.copy_vals(
                            module.region_params(default_region),
                            module.val_slice(inputs),
                            alloc,
                        )?;
                        stack.push(
                            alloc,
                            SpvFrame {
                                region: default_region,
                                next_node: 0,
                                finish: SpvFinish::SwitchDefault {
                                    merge_lbl,
                                    node_outputs: out_range,
                                },
                            },
                        );
                    } else {
                        emit_inst(ctx.sec_body, alloc, OP_LABEL, &[arm_lbls[0]]);
                        ctx.copy_vals(
                            module.region_params(arm_slice[0].region),
                            module.val_slice(inputs),
                            alloc,
                        )?;
                        stack.push(
                            alloc,
                            SpvFrame {
                                region: arm_slice[0].region,
                                next_node: 0,
                                finish: SpvFinish::SwitchArm {
                                    arms,
                                    next_arm: 1,
                                    arm_lbls,
                                    default_region,
                                    default_lbl,
                                    merge_lbl,
                                    inputs,
                                    node_outputs: out_range,
                                },
                            },
                        );
                    }
                }

                NodeKind::For { start, end, step, init_vals, body_region, .. } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    let inits = module.val_slice(init_vals);
                    ctx.copy_vals(outs, inits, alloc)?;

                    let bp = module.region_params(body_region);
                    let iv_val = bp[0];
                    let iv_scalar =
                        module.val_ty(iv_val).and_then(AirGpuTy::scalar).unwrap_or(ScalarTy::U32);
                    let start_ssa = ctx.load_val(start, alloc)?;
                    ctx.store_val(iv_val, start_ssa, alloc);

                    let hdr_lbl = ctx.fresh_id();
                    let body_lbl = ctx.fresh_id();
                    let cont_lbl = ctx.fresh_id();
                    let merge_lbl = ctx.fresh_id();

                    emit_inst(ctx.sec_body, alloc, OP_BRANCH, &[hdr_lbl]);
                    emit_inst(ctx.sec_body, alloc, OP_LABEL, &[hdr_lbl]);
                    let cur_iv = ctx.load_val(iv_val, alloc)?;
                    let end_ssa = ctx.load_val(end, alloc)?;
                    let bool_ty = ctx.ty_bool(alloc);
                    let cmp_op =
                        if iv_scalar.is_signed_int() { OP_S_LESS_THAN } else { OP_U_LESS_THAN };
                    let cmp = ctx.fresh_id();
                    emit_inst(ctx.sec_body, alloc, cmp_op, &[bool_ty, cmp, cur_iv, end_ssa]);
                    emit_inst(ctx.sec_body, alloc, OP_LOOP_MERGE, &[merge_lbl, cont_lbl, 0]);
                    emit_inst(
                        ctx.sec_body,
                        alloc,
                        OP_BRANCH_CONDITIONAL,
                        &[cmp, body_lbl, merge_lbl],
                    );
                    emit_inst(ctx.sec_body, alloc, OP_LABEL, &[body_lbl]);
                    ctx.emit_fuel_guard(merge_lbl, alloc);
                    ctx.copy_vals(&bp[1..], outs, alloc)?;

                    stack.push(
                        alloc,
                        SpvFrame {
                            region: body_region,
                            next_node: 0,
                            finish: SpvFinish::ForBody {
                                hdr_lbl,
                                cont_lbl,
                                merge_lbl,
                                iv_val,
                                iv_scalar,
                                step_val: step,
                                node_outputs: out_range,
                            },
                        },
                    );
                }

                NodeKind::While { init_vals, cond_region, body_region } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    let inits = module.val_slice(init_vals);
                    ctx.copy_vals(outs, inits, alloc)?;

                    let hdr_lbl = ctx.fresh_id();
                    let cond_lbl = ctx.fresh_id();
                    let body_lbl = ctx.fresh_id();
                    let cont_lbl = ctx.fresh_id();
                    let merge_lbl = ctx.fresh_id();

                    emit_inst(ctx.sec_body, alloc, OP_BRANCH, &[hdr_lbl]);
                    emit_inst(ctx.sec_body, alloc, OP_LABEL, &[hdr_lbl]);
                    emit_inst(ctx.sec_body, alloc, OP_LOOP_MERGE, &[merge_lbl, cont_lbl, 0]);
                    emit_inst(ctx.sec_body, alloc, OP_BRANCH, &[cond_lbl]);
                    emit_inst(ctx.sec_body, alloc, OP_LABEL, &[cond_lbl]);
                    ctx.copy_vals(module.region_params(cond_region), outs, alloc)?;

                    stack.push(
                        alloc,
                        SpvFrame {
                            region: cond_region,
                            next_node: 0,
                            finish: SpvFinish::WhileCond {
                                body_region,
                                hdr_lbl,
                                body_lbl,
                                cont_lbl,
                                merge_lbl,
                                node_outputs: out_range,
                            },
                        },
                    );
                }

                NodeKind::Tile { body_region, .. } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    stack.push(
                        alloc,
                        SpvFrame { region: body_region, next_node: 0, finish: SpvFinish::TileBody },
                    );
                }

                NodeKind::FusedPipeline {
                    source_buf, rhs_buf, len, elem, stages, sink, ..
                } => {
                    ctx.emit_fused_pipeline(
                        source_buf, rhs_buf, len, elem, stages, sink, outs, alloc,
                    )?;
                }

                NodeKind::Source { .. }
                | NodeKind::Map { .. }
                | NodeKind::Filter { .. }
                | NodeKind::Zip { .. }
                | NodeKind::Reduce { .. }
                | NodeKind::Scan { .. } => {
                    return Err(LowerGpuError::UnfusedStreamNode { node: nid });
                }

                NodeKind::ConstI32(_)
                | NodeKind::ConstU32(_)
                | NodeKind::ConstI64(_)
                | NodeKind::ConstF32(_)
                | NodeKind::ConstBool(_)
                | NodeKind::Unary { .. }
                | NodeKind::Binary { .. }
                | NodeKind::Select { .. }
                | NodeKind::Load { .. }
                | NodeKind::Store { .. }
                | NodeKind::AtomicAddU32 { .. }
                | NodeKind::AtomicMinU32 { .. }
                | NodeKind::AtomicAddU64 { .. }
                | NodeKind::AtomicMinU64 { .. }
                | NodeKind::AtomicCasU32 { .. }
                | NodeKind::SoaField { .. }
                | NodeKind::GpuThreadId { .. }
                | NodeKind::GpuBuiltin { .. }
                | NodeKind::Barrier { .. }
                | NodeKind::MatMulTile { .. }
                | NodeKind::AttentionTile { .. } => {
                    ctx.emit_simple_node(kind, outs, alloc)?;
                }
            }
        } else {
            let Some(frame) = stack.pop() else {
                break;
            };
            let results = module.region_results(frame.region);
            match frame.finish {
                SpvFinish::FuncRoot => {
                    emit_inst(ctx.sec_body, alloc, OP_RETURN, &[]);
                    emit_inst(ctx.sec_body, alloc, OP_FUNCTION_END, &[]);
                }
                SpvFinish::IfThen { else_region, else_lbl, merge_lbl, inputs, node_outputs } => {
                    ctx.copy_vals(module.val_slice(node_outputs), results, alloc)?;
                    emit_inst(ctx.sec_body, alloc, OP_BRANCH, &[merge_lbl]);
                    emit_inst(ctx.sec_body, alloc, OP_LABEL, &[else_lbl]);
                    ctx.copy_vals(
                        module.region_params(else_region),
                        module.val_slice(inputs),
                        alloc,
                    )?;
                    stack.push(
                        alloc,
                        SpvFrame {
                            region: else_region,
                            next_node: 0,
                            finish: SpvFinish::IfElse { merge_lbl, node_outputs },
                        },
                    );
                }
                SpvFinish::IfElse { merge_lbl, node_outputs }
                | SpvFinish::SwitchDefault { merge_lbl, node_outputs } => {
                    ctx.copy_vals(module.val_slice(node_outputs), results, alloc)?;
                    emit_inst(ctx.sec_body, alloc, OP_BRANCH, &[merge_lbl]);
                    emit_inst(ctx.sec_body, alloc, OP_LABEL, &[merge_lbl]);
                }
                SpvFinish::SwitchArm {
                    arms,
                    next_arm,
                    arm_lbls,
                    default_region,
                    default_lbl,
                    merge_lbl,
                    inputs,
                    node_outputs,
                } => {
                    ctx.copy_vals(module.val_slice(node_outputs), results, alloc)?;
                    emit_inst(ctx.sec_body, alloc, OP_BRANCH, &[merge_lbl]);
                    let arm_slice = module.switch_arm_slice(arms);
                    if let (Some(&arm), Some(&arm_lbl)) =
                        (arm_slice.get(next_arm), arm_lbls.get(next_arm))
                    {
                        emit_inst(ctx.sec_body, alloc, OP_LABEL, &[arm_lbl]);
                        ctx.copy_vals(
                            module.region_params(arm.region),
                            module.val_slice(inputs),
                            alloc,
                        )?;
                        stack.push(
                            alloc,
                            SpvFrame {
                                region: arm.region,
                                next_node: 0,
                                finish: SpvFinish::SwitchArm {
                                    arms,
                                    next_arm: next_arm + 1,
                                    arm_lbls,
                                    default_region,
                                    default_lbl,
                                    merge_lbl,
                                    inputs,
                                    node_outputs,
                                },
                            },
                        );
                    } else {
                        emit_inst(ctx.sec_body, alloc, OP_LABEL, &[default_lbl]);
                        ctx.copy_vals(
                            module.region_params(default_region),
                            module.val_slice(inputs),
                            alloc,
                        )?;
                        stack.push(
                            alloc,
                            SpvFrame {
                                region: default_region,
                                next_node: 0,
                                finish: SpvFinish::SwitchDefault { merge_lbl, node_outputs },
                            },
                        );
                    }
                }
                SpvFinish::ForBody {
                    hdr_lbl,
                    cont_lbl,
                    merge_lbl,
                    iv_val,
                    iv_scalar,
                    step_val,
                    node_outputs,
                } => {
                    ctx.copy_vals(module.val_slice(node_outputs), results, alloc)?;
                    emit_inst(ctx.sec_body, alloc, OP_BRANCH, &[cont_lbl]);
                    emit_inst(ctx.sec_body, alloc, OP_LABEL, &[cont_lbl]);
                    let cur_iv = ctx.load_val(iv_val, alloc)?;
                    let step_ssa = ctx.load_val(step_val, alloc)?;
                    let iv_ty = ctx.ty_scalar(iv_scalar, alloc)?;
                    let next_iv = ctx.fresh_id();
                    emit_inst(ctx.sec_body, alloc, OP_I_ADD, &[iv_ty, next_iv, cur_iv, step_ssa]);
                    ctx.store_val(iv_val, next_iv, alloc);
                    emit_inst(ctx.sec_body, alloc, OP_BRANCH, &[hdr_lbl]);
                    emit_inst(ctx.sec_body, alloc, OP_LABEL, &[merge_lbl]);
                }
                SpvFinish::WhileCond {
                    body_region,
                    hdr_lbl,
                    body_lbl,
                    cont_lbl,
                    merge_lbl,
                    node_outputs,
                } => {
                    let cond_ssa = ctx.load_val(results[0], alloc)?;
                    emit_inst(ctx.sec_body, alloc, OP_SELECTION_MERGE, &[body_lbl, 0]);
                    emit_inst(
                        ctx.sec_body,
                        alloc,
                        OP_BRANCH_CONDITIONAL,
                        &[cond_ssa, body_lbl, merge_lbl],
                    );
                    emit_inst(ctx.sec_body, alloc, OP_LABEL, &[body_lbl]);
                    ctx.emit_fuel_guard(merge_lbl, alloc);
                    ctx.copy_vals(
                        module.region_params(body_region),
                        module.val_slice(node_outputs),
                        alloc,
                    )?;
                    stack.push(
                        alloc,
                        SpvFrame {
                            region: body_region,
                            next_node: 0,
                            finish: SpvFinish::WhileBody {
                                hdr_lbl,
                                cont_lbl,
                                merge_lbl,
                                node_outputs,
                            },
                        },
                    );
                }
                SpvFinish::WhileBody { hdr_lbl, cont_lbl, merge_lbl, node_outputs } => {
                    ctx.copy_vals(module.val_slice(node_outputs), results, alloc)?;
                    emit_inst(ctx.sec_body, alloc, OP_BRANCH, &[cont_lbl]);
                    emit_inst(ctx.sec_body, alloc, OP_LABEL, &[cont_lbl]);
                    emit_inst(ctx.sec_body, alloc, OP_BRANCH, &[hdr_lbl]);
                    emit_inst(ctx.sec_body, alloc, OP_LABEL, &[merge_lbl]);
                }
                SpvFinish::TileBody => {}
            }
        }
    }

    // Prepend OpFunction + entry OpLabel before `sec_func_vars` + `sec_body`.
    let mut fn_hdr =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    emit_inst(&mut fn_hdr, alloc, OP_FUNCTION, &[void_ty, fn_id, 0, fn_ty]);
    emit_inst(&mut fn_hdr, alloc, OP_LABEL, &[entry_lbl]);

    // Assemble final word stream in exact SPIR-V 1.6 section order.
    let mut words =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    let bound = ctx.next_id;
    words.push(alloc, SPIRV_MAGIC);
    words.push(alloc, SPIRV_VERSION_1_6);
    words.push(alloc, BLAZE_GENERATOR_ID);
    words.push(alloc, bound);
    words.push(alloc, 0);

    words.extend_from_slice(alloc, sec_caps.as_slice());
    words.extend_from_slice(alloc, sec_ext_import.as_slice());
    emit_inst(&mut words, alloc, OP_MEMORY_MODEL, &[0 /* Logical */, 1 /* GLSL450 */]);
    words.extend_from_slice(alloc, sec_entry.as_slice());
    words.extend_from_slice(alloc, sec_exec_mode.as_slice());
    words.extend_from_slice(alloc, ctx.sec_decor.as_slice());
    words.extend_from_slice(alloc, ctx.sec_types.as_slice());
    words.extend_from_slice(alloc, fn_hdr.as_slice());
    words.extend_from_slice(alloc, ctx.sec_func_vars.as_slice());
    words.extend_from_slice(alloc, ctx.sec_body.as_slice());

    Ok(SpirvModule { words: LinearGuard::dismiss(words) })
}

fn note_scalar_caps(ty: Option<AirGpuTy>, uses_i64: &mut bool, uses_f64: &mut bool) {
    let check = |s: ScalarTy, i64_f: &mut bool, f64_f: &mut bool| match s {
        ScalarTy::I64 | ScalarTy::U64 => *i64_f = true,
        ScalarTy::F64 => *f64_f = true,
        ScalarTy::Bool
        | ScalarTy::I8
        | ScalarTy::I16
        | ScalarTy::I32
        | ScalarTy::U8
        | ScalarTy::U16
        | ScalarTy::U32
        | ScalarTy::Fp8
        | ScalarTy::F16
        | ScalarTy::Bf16
        | ScalarTy::F32 => {}
    };
    match ty {
        Some(
            AirGpuTy::Scalar(s)
            | AirGpuTy::Ptr { elem: s, .. }
            | AirGpuTy::Stream { elem: s, .. }
            | AirGpuTy::Tile { elem: s, .. },
        ) => {
            check(s, uses_i64, uses_f64);
        }
        Some(AirGpuTy::ZippedStream { lhs, rhs, .. }) => {
            check(lhs, uses_i64, uses_f64);
            check(rhs, uses_i64, uses_f64);
        }
        Some(
            AirGpuTy::Unit
            | AirGpuTy::VecN { .. }
            | AirGpuTy::Tensor { .. }
            | AirGpuTy::State
            | AirGpuTy::Tuple { .. },
        )
        | None => {}
    }
}

fn emit_inst<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u32>,
    alloc: &BrandedAlloc<'id, A>,
    opcode: u16,
    operands: &[u32],
) {
    let wc = usize_to_u32_sat(1 + operands.len());
    out.push(alloc, (wc << 16) | u32::from(opcode));
    out.extend_from_slice(alloc, operands);
}

fn emit_inst_str<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u32>,
    alloc: &BrandedAlloc<'id, A>,
    opcode: u16,
    prefix: &[u32],
    text: &str,
) {
    let bytes = text.as_bytes();
    let str_words = (bytes.len() + 1).div_ceil(4);
    let wc = usize_to_u32_sat(1 + prefix.len() + str_words);
    out.push(alloc, (wc << 16) | u32::from(opcode));
    out.extend_from_slice(alloc, prefix);
    for w in 0..str_words {
        let mut word = 0u32;
        for b in 0..4 {
            let idx = w * 4 + b;
            let byte = bytes.get(idx).copied().unwrap_or(0);
            word |= u32::from(byte) << (b * 8);
        }
        out.push(alloc, word);
    }
}

fn emit_entry_point<'id, A: Allocator>(
    out: &mut UnmanagedVec<'id, u32>,
    alloc: &BrandedAlloc<'id, A>,
    exec_model: u32,
    fn_id: u32,
    name: &str,
    iface_vars: &[u32],
) {
    let bytes = name.as_bytes();
    let str_words = (bytes.len() + 1).div_ceil(4);
    let wc = usize_to_u32_sat(1 + 2 + str_words + iface_vars.len());
    out.push(alloc, (wc << 16) | u32::from(OP_ENTRY_POINT));
    out.push(alloc, exec_model);
    out.push(alloc, fn_id);
    for w in 0..str_words {
        let mut word = 0u32;
        for b in 0..4 {
            let idx = w * 4 + b;
            let byte = bytes.get(idx).copied().unwrap_or(0);
            word |= u32::from(byte) << (b * 8);
        }
        out.push(alloc, word);
    }
    out.extend_from_slice(alloc, iface_vars);
}

// =================================================================================================
// Built-in Structural SPIR-V 1.6 Validator
// =================================================================================================

fn result_id_slot(opcode: u16) -> Option<usize> {
    match opcode {
        OP_EXT_INST_IMPORT
        | OP_TYPE_VOID
        | OP_TYPE_BOOL
        | OP_TYPE_INT
        | OP_TYPE_FLOAT
        | OP_TYPE_VECTOR
        | OP_TYPE_ARRAY
        | OP_TYPE_RUNTIME_ARRAY
        | OP_TYPE_STRUCT
        | OP_TYPE_POINTER
        | OP_TYPE_FUNCTION
        | OP_LABEL => Some(1),
        OP_EXT_INST
        | OP_CONSTANT_TRUE
        | OP_CONSTANT_FALSE
        | OP_CONSTANT
        | OP_FUNCTION
        | OP_FUNCTION_PARAMETER
        | OP_VARIABLE
        | OP_LOAD
        | OP_ACCESS_CHAIN
        | OP_COMPOSITE_EXTRACT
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
        | OP_F_REM
        | OP_LOGICAL_EQUAL
        | OP_LOGICAL_NOT_EQUAL
        | OP_LOGICAL_OR
        | OP_LOGICAL_AND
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
        | OP_F_ORD_NOT_EQUAL
        | OP_F_UNORD_NOT_EQUAL
        | OP_F_ORD_LESS_THAN
        | OP_F_ORD_GREATER_THAN
        | OP_F_ORD_LESS_THAN_EQUAL
        | OP_F_ORD_GREATER_THAN_EQUAL
        | OP_SHIFT_RIGHT_LOGICAL
        | OP_SHIFT_RIGHT_ARITHMETIC
        | OP_SHIFT_LEFT_LOGICAL
        | OP_BITWISE_OR
        | OP_BITWISE_XOR
        | OP_BITWISE_AND
        | OP_NOT
        | OP_ATOMIC_COMPARE_EXCHANGE
        | OP_ATOMIC_I_ADD
        | OP_ATOMIC_U_MIN => Some(2),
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
        | OP_TYPE_ARRAY
        | OP_TYPE_RUNTIME_ARRAY
        | OP_TYPE_STRUCT
        | OP_TYPE_POINTER
        | OP_TYPE_FUNCTION
        | OP_CONSTANT_TRUE
        | OP_CONSTANT_FALSE
        | OP_CONSTANT
        | OP_VARIABLE => 7,
        OP_FUNCTION => 8,
        _ => return None,
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PendingMerge {
    None,
    Selection,
    Loop,
}

/// Validates a SPIR-V 1.6 binary word stream for header magic/version/bound, section ordering,
/// `OpFunction`/`OpFunctionEnd` balance, structured merge-before-branch/switch discipline, and
/// SSA dominance across every function CFG.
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

    let bound_len = u32_to_usize(bound);
    let mut def_block =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    def_block.resize(alloc, bound_len, DEF_NONE);
    let mut def_order =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    def_order.resize(alloc, bound_len, 0);
    let mut label_to_block =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, u32>| v.free(alloc));
    label_to_block.resize(alloc, bound_len, DEF_NONE);

    let mut fn_edges =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, (u32, u32)>| v.free(alloc));
    let mut fn_merges =
        LinearGuard::new(UnmanagedVec::new(), |v: UnmanagedVec<'id, (usize, u32)>| v.free(alloc));
    let mut fn_uses = LinearGuard::new(
        UnmanagedVec::new(),
        |v: UnmanagedVec<'id, (usize, u16, u32, u32, u32)>| v.free(alloc),
    );

    let mut at = 5usize;
    let mut prev_section = 0u8;
    let mut in_function = false;
    let mut in_block = false;
    let mut cur_block = 0u32;
    let mut fn_block_count = 0u32;
    let mut pending_merge = PendingMerge::None;
    let mut seen_non_var_in_entry = false;

    let mut inst_ord = 0u32;
    let mut function_count = 0usize;
    let mut total_blocks = 0usize;
    let mut selection_merges = 0usize;
    let mut loop_merges = 0usize;

    while let Some(&header) = words.get(at) {
        let wc_u32 = header >> 16;
        let wc = u32_to_usize(wc_u32);
        let opcode = u32_low_u16(header);
        let Some(inst) = (wc > 0).then(|| words.get(at..at.saturating_add(wc))).flatten() else {
            return Err(SpirvValidationError::TruncatedInstruction {
                word_offset: at,
                word_count: wc_u32,
            });
        };
        inst_ord += 1;

        if !in_function {
            let Some(rank) = section_rank(opcode, false) else {
                return Err(SpirvValidationError::UnexpectedOpOutsideFunction {
                    word_offset: at,
                    opcode,
                });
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

        // If the previous instruction was a merge, the IMMEDIATELY following instruction MUST be a
        // compatible branch/switch terminator.
        match pending_merge {
            PendingMerge::Selection => {
                if opcode != OP_BRANCH_CONDITIONAL && opcode != OP_SWITCH {
                    return Err(SpirvValidationError::MissingStructuredMerge {
                        word_offset: at,
                        opcode,
                    });
                }
            }
            PendingMerge::Loop => {
                if opcode != OP_BRANCH && opcode != OP_BRANCH_CONDITIONAL {
                    return Err(SpirvValidationError::MissingStructuredMerge {
                        word_offset: at,
                        opcode,
                    });
                }
            }
            PendingMerge::None => {}
        }

        if let Some(slot) = result_id_slot(opcode) {
            let Some(&rid) = inst.get(slot) else {
                return Err(SpirvValidationError::TruncatedInstruction {
                    word_offset: at,
                    word_count: wc_u32,
                });
            };
            let rid_idx = u32_to_usize(rid);
            if rid == 0 || rid >= bound {
                return Err(SpirvValidationError::IdOutOfBounds {
                    word_offset: at,
                    opcode,
                    id: rid,
                    bound,
                });
            }
            if def_block.as_slice().get(rid_idx).copied().unwrap_or(DEF_NONE) != DEF_NONE {
                return Err(SpirvValidationError::DuplicateResultId { word_offset: at, id: rid });
            }
            if slot == 2 {
                let rty = inst[1];
                if rty == 0 || rty >= bound {
                    return Err(SpirvValidationError::IdOutOfBounds {
                        word_offset: at,
                        opcode,
                        id: rty,
                        bound,
                    });
                }
            }
            if opcode == OP_LABEL {
                if !in_function {
                    return Err(SpirvValidationError::UnexpectedOpOutsideFunction {
                        word_offset: at,
                        opcode,
                    });
                }
                if in_block {
                    return Err(SpirvValidationError::UnterminatedBlock { word_offset: at });
                }
                cur_block = fn_block_count;
                fn_block_count += 1;
                total_blocks += 1;
                in_block = true;
                pending_merge = PendingMerge::None;
                if let Some(s) = label_to_block.as_mut_slice().get_mut(rid_idx) {
                    *s = cur_block;
                }
                if let Some(s) = def_block.as_mut_slice().get_mut(rid_idx) {
                    *s = DEF_GLOBAL;
                }
            } else if in_function && opcode != OP_FUNCTION && opcode != OP_FUNCTION_PARAMETER {
                if !in_block {
                    return Err(SpirvValidationError::MissingBlockLabel {
                        word_offset: at,
                        opcode,
                    });
                }
                if opcode == OP_VARIABLE {
                    if cur_block != 0 || seen_non_var_in_entry {
                        return Err(SpirvValidationError::FunctionVarNotInEntryBlock {
                            word_offset: at,
                            id: rid,
                        });
                    }
                } else if cur_block == 0 {
                    seen_non_var_in_entry = true;
                }
                if let Some(s) = def_block.as_mut_slice().get_mut(rid_idx) {
                    *s = cur_block;
                }
                if let Some(s) = def_order.as_mut_slice().get_mut(rid_idx) {
                    *s = inst_ord;
                }
            } else {
                if let Some(s) = def_block.as_mut_slice().get_mut(rid_idx) {
                    *s = DEF_GLOBAL;
                }
                if let Some(s) = def_order.as_mut_slice().get_mut(rid_idx) {
                    *s = inst_ord;
                }
            }
        } else if in_function && opcode != OP_FUNCTION_END {
            if !in_block {
                return Err(SpirvValidationError::MissingBlockLabel { word_offset: at, opcode });
            }
            if cur_block == 0 {
                seen_non_var_in_entry = true;
            }
        }

        match opcode {
            OP_FUNCTION => {
                if in_function {
                    return Err(SpirvValidationError::UnclosedFunction);
                }
                in_function = true;
                in_block = false;
                fn_block_count = 0;
                seen_non_var_in_entry = false;
                pending_merge = PendingMerge::None;
                function_count += 1;
                fn_edges.clear();
                fn_merges.clear();
                fn_uses.clear();
            }
            OP_FUNCTION_END => {
                if !in_function {
                    return Err(SpirvValidationError::UnexpectedOpOutsideFunction {
                        word_offset: at,
                        opcode,
                    });
                }
                if in_block {
                    return Err(SpirvValidationError::UnterminatedBlock { word_offset: at });
                }
                for &(off, tid) in fn_merges.as_slice() {
                    if tid == 0
                        || tid >= bound
                        || label_to_block
                            .as_slice()
                            .get(u32_to_usize(tid))
                            .copied()
                            .unwrap_or(DEF_NONE)
                            == DEF_NONE
                    {
                        return Err(SpirvValidationError::InvalidMergeTarget {
                            word_offset: off,
                            target_id: tid,
                        });
                    }
                }
                if fn_block_count > 0 {
                    let raw_alloc = alloc.alloc();
                    let edges_slice = fn_edges.as_slice();
                    let l2b = label_to_block.as_slice();
                    let cfg = blaze_lir::cfg::CfgAnalysis::build_from_edges(
                        u32_to_usize(fn_block_count),
                        0,
                        |b, emit| {
                            for &(src, dst_lbl) in edges_slice {
                                if src == b
                                    && let Some(&dst) = l2b.get(u32_to_usize(dst_lbl))
                                    && dst != DEF_NONE
                                {
                                    emit(dst);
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
                        let use_idx = u32_to_usize(use_id);
                        let db = def_block.as_slice().get(use_idx).copied().unwrap_or(DEF_NONE);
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
                                def_order.as_slice().get(use_idx).copied().unwrap_or(u32::MAX)
                                    < use_ord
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
                    return Err(SpirvValidationError::TruncatedInstruction {
                        word_offset: at,
                        word_count: wc_u32,
                    });
                }
                selection_merges += 1;
                pending_merge = PendingMerge::Selection;
                fn_merges.push(alloc, (at, inst[1]));
            }
            OP_LOOP_MERGE => {
                if wc < 4 {
                    return Err(SpirvValidationError::TruncatedInstruction {
                        word_offset: at,
                        word_count: wc_u32,
                    });
                }
                loop_merges += 1;
                pending_merge = PendingMerge::Loop;
                fn_merges.push(alloc, (at, inst[1]));
                fn_merges.push(alloc, (at, inst[2]));
            }
            OP_BRANCH => {
                if wc < 2 {
                    return Err(SpirvValidationError::TruncatedInstruction {
                        word_offset: at,
                        word_count: wc_u32,
                    });
                }
                fn_edges.push(alloc, (cur_block, inst[1]));
                in_block = false;
                pending_merge = PendingMerge::None;
            }
            OP_BRANCH_CONDITIONAL => {
                if wc < 4 {
                    return Err(SpirvValidationError::TruncatedInstruction {
                        word_offset: at,
                        word_count: wc_u32,
                    });
                }
                if pending_merge == PendingMerge::None {
                    return Err(SpirvValidationError::MissingStructuredMerge {
                        word_offset: at,
                        opcode,
                    });
                }
                fn_uses.push(alloc, (at, opcode, inst[1], cur_block, inst_ord));
                fn_edges.push(alloc, (cur_block, inst[2]));
                fn_edges.push(alloc, (cur_block, inst[3]));
                in_block = false;
                pending_merge = PendingMerge::None;
            }
            OP_SWITCH => {
                if wc < 3 {
                    return Err(SpirvValidationError::TruncatedInstruction {
                        word_offset: at,
                        word_count: wc_u32,
                    });
                }
                if pending_merge != PendingMerge::Selection {
                    return Err(SpirvValidationError::MissingStructuredMerge {
                        word_offset: at,
                        opcode,
                    });
                }
                fn_uses.push(alloc, (at, opcode, inst[1], cur_block, inst_ord));
                fn_edges.push(alloc, (cur_block, inst[2]));
                for pair in inst.get(3..).unwrap_or(&[]).chunks_exact(2) {
                    fn_edges.push(alloc, (cur_block, pair[1]));
                }
                in_block = false;
                pending_merge = PendingMerge::None;
            }
            _ if is_spv_terminator(opcode) => {
                if opcode == OP_RETURN_VALUE && wc >= 2 {
                    fn_uses.push(alloc, (at, opcode, inst[1], cur_block, inst_ord));
                }
                in_block = false;
                pending_merge = PendingMerge::None;
            }
            _ => {
                if in_block {
                    match opcode {
                        OP_LOAD | OP_COMPOSITE_EXTRACT => {
                            if wc >= 4 {
                                fn_uses.push(alloc, (at, opcode, inst[3], cur_block, inst_ord));
                            }
                        }
                        OP_STORE => {
                            if wc >= 3 {
                                fn_uses.push(alloc, (at, opcode, inst[1], cur_block, inst_ord));
                                fn_uses.push(alloc, (at, opcode, inst[2], cur_block, inst_ord));
                            }
                        }
                        OP_ACCESS_CHAIN => {
                            for &op_id in &inst[3..] {
                                fn_uses.push(alloc, (at, opcode, op_id, cur_block, inst_ord));
                            }
                        }
                        OP_EXT_INST => {
                            if wc >= 5 {
                                fn_uses.push(alloc, (at, opcode, inst[3], cur_block, inst_ord));
                                for &op_id in &inst[5..] {
                                    fn_uses.push(alloc, (at, opcode, op_id, cur_block, inst_ord));
                                }
                            }
                        }
                        OP_CONTROL_BARRIER => {
                            if wc >= 4 {
                                fn_uses.push(alloc, (at, opcode, inst[1], cur_block, inst_ord));
                                fn_uses.push(alloc, (at, opcode, inst[2], cur_block, inst_ord));
                                fn_uses.push(alloc, (at, opcode, inst[3], cur_block, inst_ord));
                            }
                        }
                        OP_ATOMIC_I_ADD | OP_ATOMIC_U_MIN => {
                            if wc >= 7 {
                                fn_uses.push(alloc, (at, opcode, inst[3], cur_block, inst_ord));
                                fn_uses.push(alloc, (at, opcode, inst[4], cur_block, inst_ord));
                                fn_uses.push(alloc, (at, opcode, inst[5], cur_block, inst_ord));
                                fn_uses.push(alloc, (at, opcode, inst[6], cur_block, inst_ord));
                            }
                        }
                        OP_ATOMIC_COMPARE_EXCHANGE => {
                            if wc >= 9 {
                                fn_uses.push(alloc, (at, opcode, inst[3], cur_block, inst_ord));
                                fn_uses.push(alloc, (at, opcode, inst[4], cur_block, inst_ord));
                                fn_uses.push(alloc, (at, opcode, inst[5], cur_block, inst_ord));
                                fn_uses.push(alloc, (at, opcode, inst[6], cur_block, inst_ord));
                                fn_uses.push(alloc, (at, opcode, inst[7], cur_block, inst_ord));
                                fn_uses.push(alloc, (at, opcode, inst[8], cur_block, inst_ord));
                            }
                        }
                        OP_I_ADD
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
                        | OP_F_REM
                        | OP_LOGICAL_EQUAL
                        | OP_LOGICAL_NOT_EQUAL
                        | OP_LOGICAL_OR
                        | OP_LOGICAL_AND
                        | OP_BITWISE_AND
                        | OP_BITWISE_OR
                        | OP_BITWISE_XOR
                        | OP_SHIFT_LEFT_LOGICAL
                        | OP_SHIFT_RIGHT_LOGICAL
                        | OP_SHIFT_RIGHT_ARITHMETIC
                        | OP_I_EQUAL
                        | OP_I_NOT_EQUAL
                        | OP_S_LESS_THAN
                        | OP_S_LESS_THAN_EQUAL
                        | OP_S_GREATER_THAN
                        | OP_S_GREATER_THAN_EQUAL
                        | OP_U_LESS_THAN
                        | OP_U_LESS_THAN_EQUAL
                        | OP_U_GREATER_THAN
                        | OP_U_GREATER_THAN_EQUAL
                        | OP_F_ORD_EQUAL
                        | OP_F_ORD_NOT_EQUAL
                        | OP_F_UNORD_NOT_EQUAL
                        | OP_F_ORD_LESS_THAN
                        | OP_F_ORD_LESS_THAN_EQUAL
                        | OP_F_ORD_GREATER_THAN
                        | OP_F_ORD_GREATER_THAN_EQUAL => {
                            if wc >= 5 {
                                fn_uses.push(alloc, (at, opcode, inst[3], cur_block, inst_ord));
                                fn_uses.push(alloc, (at, opcode, inst[4], cur_block, inst_ord));
                            }
                        }
                        OP_SELECT => {
                            if wc >= 6 {
                                fn_uses.push(alloc, (at, opcode, inst[3], cur_block, inst_ord));
                                fn_uses.push(alloc, (at, opcode, inst[4], cur_block, inst_ord));
                                fn_uses.push(alloc, (at, opcode, inst[5], cur_block, inst_ord));
                            }
                        }
                        OP_S_NEGATE | OP_F_NEGATE | OP_NOT | OP_LOGICAL_NOT | OP_BITCAST
                        | OP_U_CONVERT | OP_S_CONVERT | OP_F_CONVERT | OP_CONVERT_F_TO_S
                        | OP_CONVERT_F_TO_U | OP_CONVERT_S_TO_F | OP_CONVERT_U_TO_F => {
                            if wc >= 4 {
                                fn_uses.push(alloc, (at, opcode, inst[3], cur_block, inst_ord));
                            }
                        }
                        _ => {}
                    }
                    pending_merge = PendingMerge::None;
                }
            }
        }

        at += wc;
    }

    if in_function {
        return Err(SpirvValidationError::UnclosedFunction);
    }

    Ok(SpirvStats {
        word_count: words.len(),
        function_count,
        block_count: total_blocks,
        selection_merges,
        loop_merges,
    })
}
