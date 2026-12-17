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

use blaze_own::cap::{BTreeMap, CompactVec};
use blaze_own::{Alloc, DropWith, LinearGuard};

use crate::lower_gpu::{GpuEmitOpts, LowerGpuError};
use crate::numeric::{u32_low_u16, u32_to_usize, u64_high_u32, u64_low_u32, usize_to_u32_sat};
use crate::verify::{MAX_REGION_DEPTH, VerifiedGpuAir};
use crate::gpu::{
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
const OP_COMPOSITE_CONSTRUCT: u16 = 80;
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
const DEC_NON_WRITABLE: u32 = 24;
const DEC_BINDING: u32 = 33;
const DEC_DESCRIPTOR_SET: u32 = 34;
const DEC_OFFSET: u32 = 35;
const DEC_NO_CONTRACTION: u32 = 42;

const BUILTIN_NUM_WORKGROUPS: u32 = 24;
const BUILTIN_WORKGROUP_ID: u32 = 26;
const BUILTIN_LOCAL_INVOCATION_ID: u32 = 27;
const BUILTIN_GLOBAL_INVOCATION_ID: u32 = 28;

// Device (1), Workgroup (2), Subgroup (3) scopes & memory semantics.
const SCOPE_DEVICE: u32 = 1;
const SCOPE_WORKGROUP: u32 = 2;
const SCOPE_SUBGROUP: u32 = 3;
const SEMANTICS_NONE: u32 = 0;
// AIR threads both storage buffers (UniformMemory) and shared memory through a barrier.
const SEMANTICS_BARRIER: u32 = 0x8 | 0x40 | 0x100;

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

fn check_spirv_store(module: &AirGpuModule, buf: ValId) -> Result<(), LowerGpuError> {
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

fn check_spirv_atomic_scope(module: &AirGpuModule, buf: ValId) -> Result<u32, LowerGpuError> {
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
// NMin/NMax return the numeric operand when exactly one input is NaN.
const GLSL_NMIN: u32 = 79;
const GLSL_UMIN: u32 = 38;
const GLSL_SMIN: u32 = 39;
const GLSL_NMAX: u32 = 80;
const GLSL_UMAX: u32 = 41;
const GLSL_SMAX: u32 = 42;

/// Zero-stored-allocator SPIR-V 1.6 binary module (`CompactVec<u32>`).
#[blaze::linear]
pub struct SpirvModule {
    pub words: CompactVec<u32>,
}

impl SpirvModule {
    #[inline]
    pub fn as_words(&self) -> &[u32] {
        self.words.as_slice()
    }

    #[inline]
    #[blaze::consumes]
    pub fn free(self) using alloc: Alloc<'_> {
        self.words.free();
    }
}

impl<'a> DropWith<Alloc<'a>> for SpirvModule {
    #[inline]
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'a>) {
        self.words.drop_with(alloc);
    }
}

/// Summary statistics returned by [`validate_spirv`] on a valid SPIR-V 1.6 binary.
#[cfg_attr(not(blaze), derive(Clone, Copy, Debug, PartialEq, Eq))]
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
    ExcessiveBound { bound: u32 },
    ModuleTooLarge { words: usize },
    InsufficientStorage { word_offset: usize },
    InvalidOperands { word_offset: usize, opcode: u16 },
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
    LateFunctionParameter {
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
            Self::ExcessiveBound { .. } => "SPIR-V 1.6 validation failed: ID bound exceeds universal limit",
            Self::ModuleTooLarge { .. } => "SPIR-V 1.6 validation failed: word stream exceeds 32-bit indices",
            Self::InsufficientStorage { .. } => "SPIR-V 1.6 validation failed: cannot allocate validation tables",
            Self::InvalidOperands { .. } => "SPIR-V 1.6 validation failed: malformed operands",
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
            Self::LateFunctionParameter { .. } => {
                "SPIR-V 1.6 validation failed: function parameter after first label"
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

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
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

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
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

const MAX_SWITCH_ARMS: usize = 32;

// SPIR-V universal limit on the module header's exclusive ID bound.
const MAX_ID_BOUND: u32 = 0x003f_ffff;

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

struct SpvCtx<'a> {
    module: &'a AirGpuModule,
    next_id: u32,
    glsl_ext_id: u32,
    sec_decor: &'a mut CompactVec<u32>,
    sec_types: &'a mut CompactVec<u32>,
    sec_func_vars: &'a mut CompactVec<u32>,
    sec_body: &'a mut CompactVec<u32>,
    type_cache: &'a mut BTreeMap<SpvTyKey, u32>,
    const_cache: &'a mut BTreeMap<SpvConstKey, u32>,
    val_vars: &'a mut [u32],
    buf_infos: &'a mut [Option<BufInfo>],
    builtin_vars: [u32; 4],
    fuel_var: u32,
}

impl<'a> SpvCtx<'a> {
    #[inline]
    fn fresh_id(&mut self) -> Result<u32, LowerGpuError> {
        if self.next_id >= MAX_ID_BOUND {
            return Err(LowerGpuError::UnsupportedOperation {
                what: "SPIR-V: module exceeds the ID bound",
            });
        }
        let id = self.next_id;
        self.next_id += 1;
        Ok(id)
    }

    fn intern_type(&mut self, key: SpvTyKey) -> Result<u32, LowerGpuError> using alloc: Alloc<'_> {
        if let Some(&id) = self.type_cache.get(&key) {
            return Ok(id);
        }
        let id = self.fresh_id()?;
        match key {
            SpvTyKey::Void => emit_inst(self.sec_types, OP_TYPE_VOID, &[id])?,
            SpvTyKey::Bool => emit_inst(self.sec_types, OP_TYPE_BOOL, &[id])?,
            SpvTyKey::Int { width, signed } => {
                emit_inst(self.sec_types, OP_TYPE_INT, &[id, width, signed])?;
            }
            SpvTyKey::Float { width } => {
                emit_inst(self.sec_types, OP_TYPE_FLOAT, &[id, width])?;
            }
            SpvTyKey::Vec { elem, count } => {
                emit_inst(self.sec_types, OP_TYPE_VECTOR, &[id, elem, count])?;
            }
            SpvTyKey::Array { elem, len_const } => {
                emit_inst(self.sec_types, OP_TYPE_ARRAY, &[id, elem, len_const])?;
            }
            SpvTyKey::RuntimeArray { elem, stride } => {
                emit_inst(self.sec_types, OP_TYPE_RUNTIME_ARRAY, &[id, elem])?;
                emit_inst(self.sec_decor, OP_DECORATE, &[id, DEC_ARRAY_STRIDE, stride])?;
            }
            SpvTyKey::Struct1 { field } => {
                emit_inst(self.sec_types, OP_TYPE_STRUCT, &[id, field])?;
                emit_inst(self.sec_decor, OP_DECORATE, &[id, DEC_BLOCK])?;
                emit_inst(self.sec_decor, OP_MEMBER_DECORATE, &[id, 0, DEC_OFFSET, 0])?;
            }
            SpvTyKey::Ptr { storage, pointee } => {
                emit_inst(self.sec_types, OP_TYPE_POINTER, &[id, storage, pointee])?;
            }
            SpvTyKey::FuncVoid { ret } => {
                emit_inst(self.sec_types, OP_TYPE_FUNCTION, &[id, ret])?;
            }
        }
        let _previous = self.type_cache.try_insert(key, id)
            .map_err(|r| LowerGpuError::Allocation(r.why))?;
        Ok(id)
    }

    #[inline]
    fn ty_void(&mut self) -> Result<u32, LowerGpuError> using alloc: Alloc<'_> {
        self.intern_type(SpvTyKey::Void)
    }

    #[inline]
    fn ty_bool(&mut self) -> Result<u32, LowerGpuError> using alloc: Alloc<'_> {
        self.intern_type(SpvTyKey::Bool)
    }

    #[inline]
    fn ty_u32(&mut self) -> Result<u32, LowerGpuError> using alloc: Alloc<'_> {
        self.intern_type(SpvTyKey::Int { width: 32, signed: 0 })
    }

    #[inline]
    fn ty_scalar(&mut self, s: ScalarTy) -> Result<u32, LowerGpuError> using alloc: Alloc<'_> {
        Ok(match s {
            ScalarTy::Bool => self.ty_bool()?,
            ScalarTy::I32 => self.intern_type(SpvTyKey::Int { width: 32, signed: 1 })?,
            ScalarTy::U32 => self.intern_type(SpvTyKey::Int { width: 32, signed: 0 })?,
            ScalarTy::I64 => self.intern_type(SpvTyKey::Int { width: 64, signed: 1 })?,
            ScalarTy::U64 => self.intern_type(SpvTyKey::Int { width: 64, signed: 0 })?,
            ScalarTy::F32 => self.intern_type(SpvTyKey::Float { width: 32 })?,
            ScalarTy::F64 => self.intern_type(SpvTyKey::Float { width: 64 })?,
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
    fn ty_ptr(&mut self, storage: u32, pointee: u32) -> Result<u32, LowerGpuError> using alloc: Alloc<'_> {
        self.intern_type(SpvTyKey::Ptr { storage, pointee })
    }

    fn intern_const(&mut self, key: SpvConstKey) -> Result<u32, LowerGpuError> using alloc: Alloc<'_> {
        if let Some(&id) = self.const_cache.get(&key) {
            return Ok(id);
        }
        let id = match key {
            SpvConstKey::Bool(b) => {
                let ty = self.ty_bool()?;
                let cid = self.fresh_id()?;
                emit_inst(
                    self.sec_types,
                    if b { OP_CONSTANT_TRUE } else { OP_CONSTANT_FALSE },
                    &[ty, cid],
                )?;
                cid
            }
            SpvConstKey::U32(v) => {
                let ty = self.intern_type(SpvTyKey::Int { width: 32, signed: 0 })?;
                let cid = self.fresh_id()?;
                emit_inst(self.sec_types, OP_CONSTANT, &[ty, cid, v])?;
                cid
            }
            SpvConstKey::I32(v) => {
                let ty = self.intern_type(SpvTyKey::Int { width: 32, signed: 1 })?;
                let cid = self.fresh_id()?;
                emit_inst(self.sec_types, OP_CONSTANT, &[ty, cid, u32::from_le_bytes(v.to_le_bytes())])?;
                cid
            }
            SpvConstKey::U64(v) => {
                let ty = self.intern_type(SpvTyKey::Int { width: 64, signed: 0 })?;
                let cid = self.fresh_id()?;
                emit_inst(
                    self.sec_types,
                    OP_CONSTANT,
                    &[ty, cid, u64_low_u32(v), u64_high_u32(v)],
                )?;
                cid
            }
            SpvConstKey::I64(v) => {
                let ty = self.intern_type(SpvTyKey::Int { width: 64, signed: 1 })?;
                let cid = self.fresh_id()?;
                let u = u64::from_le_bytes(v.to_le_bytes());
                emit_inst(
                    self.sec_types,
                    OP_CONSTANT,
                    &[ty, cid, u64_low_u32(u), u64_high_u32(u)],
                )?;
                cid
            }
            SpvConstKey::F32(bits) => {
                let ty = self.intern_type(SpvTyKey::Float { width: 32 })?;
                let cid = self.fresh_id()?;
                emit_inst(self.sec_types, OP_CONSTANT, &[ty, cid, bits])?;
                cid
            }
            SpvConstKey::F64(bits) => {
                let ty = self.intern_type(SpvTyKey::Float { width: 64 })?;
                let cid = self.fresh_id()?;
                emit_inst(
                    self.sec_types,
                    OP_CONSTANT,
                    &[ty, cid, u64_low_u32(bits), u64_high_u32(bits)],
                )?;
                cid
            }
        };
        let _previous = self.const_cache.try_insert(key, id)
            .map_err(|r| LowerGpuError::Allocation(r.why))?;
        Ok(id)
    }

    fn alloc_fn_var(&mut self, ty_id: u32) -> Result<u32, LowerGpuError> using alloc: Alloc<'_> {
        let ptr_ty = self.ty_ptr(STORAGE_FUNCTION, ty_id)?;
        let vid = self.fresh_id()?;
        emit_inst(self.sec_func_vars, OP_VARIABLE, &[ptr_ty, vid, STORAGE_FUNCTION])?;
        Ok(vid)
    }

    fn scalar_var(&self, v: ValId) -> Result<u32, LowerGpuError> {
        self.val_vars.get(v.index()).copied().filter(|&id| id != 0).ok_or(
            LowerGpuError::UnsupportedOperation {
                what: "SPIR-V: scalar has no function variable",
            },
        )
    }

    fn load_val(&mut self, v: ValId) -> Result<u32, LowerGpuError> using alloc: Alloc<'_> {
        let scalar = self.module.val_ty(v).and_then(AirGpuTy::scalar).ok_or(LowerGpuError::ProofMismatch)?;
        let ty_id = self.ty_scalar(scalar)?;
        let var = self.scalar_var(v)?;
        let tmp = self.fresh_id()?;
        emit_inst(self.sec_body, OP_LOAD, &[ty_id, tmp, var])?;
        Ok(tmp)
    }

    fn store_val(&mut self, v: ValId, ssa: u32) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
        let var = self.scalar_var(v)?;
        emit_inst(self.sec_body, OP_STORE, &[var, ssa])?;
        Ok(())
    }

    fn copy_vals(
        &mut self,
        dsts: &[ValId],
        srcs: &[ValId],
    ) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
        if dsts.len() != srcs.len() {
            return Err(LowerGpuError::ProofMismatch);
        }
        for (&d, &s) in dsts.iter().zip(srcs.iter()) {
            if matches!(self.module.val_ty(d), Some(AirGpuTy::Ptr { .. })) {
                // Region inputs alias their source binding. Dynamic pointer results are
                // rejected by the capability scan before any code is emitted.
                let info = self.buf_infos.get(s.index()).copied().flatten()
                    .ok_or(LowerGpuError::ProofMismatch)?;
                *self.buf_infos.get_mut(d.index()).ok_or(LowerGpuError::ProofMismatch)? = Some(info);
            } else if self.module.val_ty(d).and_then(AirGpuTy::scalar).is_some() {
                let val = self.load_val(s)?;
                self.store_val(d, val)?;
            }
        }
        Ok(())
    }

    fn emit_fuel_guard(&mut self, merge_lbl: u32) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
        if self.fuel_var == 0 {
            return Ok(());
        }
        let u32_ty = self.ty_u32()?;
        let bool_ty = self.ty_bool()?;
        let c0 = self.intern_const(SpvConstKey::U32(0))?;
        let c1 = self.intern_const(SpvConstKey::U32(1))?;
        let cur = self.fresh_id()?;
        emit_inst(self.sec_body, OP_LOAD, &[u32_ty, cur, self.fuel_var])?;
        let is_zero = self.fresh_id()?;
        emit_inst(self.sec_body, OP_I_EQUAL, &[bool_ty, is_zero, cur, c0])?;
        let ok_lbl = self.fresh_id()?;
        emit_inst(self.sec_body, OP_SELECTION_MERGE, &[ok_lbl, 0])?;
        emit_inst(self.sec_body, OP_BRANCH_CONDITIONAL, &[is_zero, merge_lbl, ok_lbl])?;
        emit_inst(self.sec_body, OP_LABEL, &[ok_lbl])?;
        let dec = self.fresh_id()?;
        emit_inst(self.sec_body, OP_I_SUB, &[u32_ty, dec, cur, c1])?;
        emit_inst(self.sec_body, OP_STORE, &[self.fuel_var, dec])?;
        Ok(())
    }

    fn emit_buf_gep(
        &mut self,
        buf: ValId,
        idx_ssa: u32,
    ) -> Result<(u32, u32), LowerGpuError> using alloc: Alloc<'_> {
        let info = self.buf_infos.get(buf.index()).copied().flatten().ok_or(LowerGpuError::UnsupportedOperation {
            what: "SPIR-V: buffer access has no statically bound pointer",
        })?;
        let elem_ty = self.ty_scalar(info.elem)?;
        let elem_ptr_ty = self.ty_ptr(info.storage, elem_ty)?;
        let gep = self.fresh_id()?;
        if info.wrapped_in_struct {
            let c0 = self.intern_const(SpvConstKey::U32(0))?;
            emit_inst(
                self.sec_body,
                OP_ACCESS_CHAIN,
                &[elem_ptr_ty, gep, info.var_id, c0, idx_ssa],
            )?;
        } else {
            emit_inst(
                self.sec_body,
                OP_ACCESS_CHAIN,
                &[elem_ptr_ty, gep, info.var_id, idx_ssa],
            )?;
        }
        Ok((elem_ty, gep))
    }

    fn emit_simple_node(
        &mut self,
        kind: NodeKind,
        outs: &[ValId],
        contract_fma: bool,
    ) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
        let output = outs.first().copied().ok_or(LowerGpuError::ProofMismatch);
        match kind {
            NodeKind::ConstI32(v) => {
                let c = self.intern_const(SpvConstKey::I32(v))?;
                self.store_val(output?, c)?;
            }
            NodeKind::ConstU32(v) => {
                let c = self.intern_const(SpvConstKey::U32(v))?;
                self.store_val(output?, c)?;
            }
            NodeKind::ConstI64(v) => {
                let c = self.intern_const(SpvConstKey::I64(v))?;
                self.store_val(output?, c)?;
            }
            NodeKind::ConstF32(bits) => {
                let c = self.intern_const(SpvConstKey::F32(bits))?;
                self.store_val(output?, c)?;
            }
            NodeKind::ConstBool(v) => {
                let c = self.intern_const(SpvConstKey::Bool(v))?;
                self.store_val(output?, c)?;
            }
            NodeKind::GpuThreadId { axis } => {
                self.emit_gpu_builtin(GpuBuiltinKind::GlobalId, axis, output?)?;
            }
            NodeKind::GpuBuiltin { kind: bk, axis } => {
                self.emit_gpu_builtin(bk, axis, output?)?;
            }
            NodeKind::Barrier { scope, .. } => {
                let exec_scope = self.intern_const(
                    SpvConstKey::U32(match scope {
                        BarrierScope::Workgroup => SCOPE_WORKGROUP,
                        BarrierScope::Subgroup => SCOPE_SUBGROUP,
                    }),
                )?;
                let sem = self.intern_const(SpvConstKey::U32(SEMANTICS_BARRIER))?;
                emit_inst(self.sec_body, OP_CONTROL_BARRIER, &[exec_scope, exec_scope, sem])?;
            }
            NodeKind::MatMulTile { .. } | NodeKind::AttentionTile { .. } => {
                return Err(LowerGpuError::UnsupportedOperation {
                    what: "SPIR-V: tensor tile operations require target-specific lowering",
                });
            }
            NodeKind::Unary { op, arg } => {
                let a = self.load_val(arg)?;
                let src_s =
                    self.module.val_ty(arg).and_then(AirGpuTy::scalar).ok_or(LowerGpuError::ProofMismatch)?;
                let dst_s = self.module.val_ty(output?)
                    .and_then(AirGpuTy::scalar).ok_or(LowerGpuError::ProofMismatch)?;
                let dst_ty = self.ty_scalar(dst_s)?;
                let res = self.emit_unary_ssa(op, src_s, dst_s, dst_ty, a)?;
                self.store_val(output?, res)?;
            }
            NodeKind::Binary { op, lhs, rhs } => {
                let l = self.load_val(lhs)?;
                let r = self.load_val(rhs)?;
                let lhs_s =
                    self.module.val_ty(lhs).and_then(AirGpuTy::scalar).ok_or(LowerGpuError::ProofMismatch)?;
                let dst_s = self.module.val_ty(output?)
                    .and_then(AirGpuTy::scalar).ok_or(LowerGpuError::ProofMismatch)?;
                let dst_ty = self.ty_scalar(dst_s)?;
                let res = self.emit_binary_ssa(op, lhs_s, dst_ty, l, r, contract_fma)?;
                self.store_val(output?, res)?;
            }
            NodeKind::Select { cond, if_true, if_false } => {
                let c = self.load_val(cond)?;
                let t = self.load_val(if_true)?;
                let f = self.load_val(if_false)?;
                let dst_s =
                    self.module.val_ty(output?).and_then(AirGpuTy::scalar).ok_or(LowerGpuError::ProofMismatch)?;
                let dst_ty = self.ty_scalar(dst_s)?;
                let res = self.fresh_id()?;
                emit_inst(self.sec_body, OP_SELECT, &[dst_ty, res, c, t, f])?;
                self.store_val(output?, res)?;
            }
            NodeKind::Load { buf, idx, .. } | NodeKind::SoaField { base: buf, idx, .. } => {
                let idx_ssa = self.load_val(idx)?;
                let (elem_ty, gep) = self.emit_buf_gep(buf, idx_ssa)?;
                let loaded = self.fresh_id()?;
                emit_inst(self.sec_body, OP_LOAD, &[elem_ty, loaded, gep])?;
                self.store_val(output?, loaded)?;
            }
            NodeKind::Store { buf, idx, val, .. } => {
                check_spirv_store(self.module, buf)?;
                let idx_ssa = self.load_val(idx)?;
                let v_ssa = self.load_val(val)?;
                let (_, gep) = self.emit_buf_gep(buf, idx_ssa)?;
                emit_inst(self.sec_body, OP_STORE, &[gep, v_ssa])?;
            }
            NodeKind::AtomicAddU32 { buf, idx, val, .. }
            | NodeKind::AtomicAddU64 { buf, idx, val, .. } => {
                let scope_val = check_spirv_atomic_scope(self.module, buf)?;
                let idx_ssa = self.load_val(idx)?;
                let v_ssa = self.load_val(val)?;
                let (elem_ty, gep) = self.emit_buf_gep(buf, idx_ssa)?;
                let scope_id = self.intern_const(SpvConstKey::U32(scope_val))?;
                let sem_id = self.intern_const(SpvConstKey::U32(SEMANTICS_NONE))?;
                let res = self.fresh_id()?;
                emit_inst(
                    self.sec_body,
                    OP_ATOMIC_I_ADD,
                    &[elem_ty, res, gep, scope_id, sem_id, v_ssa],
                )?;
                self.store_val(output?, res)?;
            }
            NodeKind::AtomicMinU32 { buf, idx, val, .. }
            | NodeKind::AtomicMinU64 { buf, idx, val, .. } => {
                let scope_val = check_spirv_atomic_scope(self.module, buf)?;
                let idx_ssa = self.load_val(idx)?;
                let v_ssa = self.load_val(val)?;
                let (elem_ty, gep) = self.emit_buf_gep(buf, idx_ssa)?;
                let scope_id = self.intern_const(SpvConstKey::U32(scope_val))?;
                let sem_id = self.intern_const(SpvConstKey::U32(SEMANTICS_NONE))?;
                let res = self.fresh_id()?;
                emit_inst(
                    self.sec_body,
                    OP_ATOMIC_U_MIN,
                    &[elem_ty, res, gep, scope_id, sem_id, v_ssa],
                )?;
                self.store_val(output?, res)?;
            }
            NodeKind::AtomicCasU32 { buf, idx, expected, desired, .. } => {
                let scope_val = check_spirv_atomic_scope(self.module, buf)?;
                let idx_ssa = self.load_val(idx)?;
                let exp_ssa = self.load_val(expected)?;
                let des_ssa = self.load_val(desired)?;
                let (elem_ty, gep) = self.emit_buf_gep(buf, idx_ssa)?;
                let scope_id = self.intern_const(SpvConstKey::U32(scope_val))?;
                let sem_id = self.intern_const(SpvConstKey::U32(SEMANTICS_NONE))?;
                let res = self.fresh_id()?;
                // SPIR-V OpAtomicCompareExchange order: Pointer, Memory, Equal, Unequal, Value (desired), Comparator (expected).
                emit_inst(
                    self.sec_body,
                    OP_ATOMIC_COMPARE_EXCHANGE,
                    &[elem_ty, res, gep, scope_id, sem_id, sem_id, des_ssa, exp_ssa],
                )?;
                self.store_val(output?, res)?;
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

    fn emit_gpu_builtin(
        &mut self,
        kind: GpuBuiltinKind,
        axis: u8,
        out_val: ValId,
    ) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
        let var = self.builtin_vars.get(gpu_builtin_slot(kind)).copied()
            .filter(|&id| id != 0).ok_or(LowerGpuError::ProofMismatch)?;
        if axis >= 3 {
            return Err(LowerGpuError::ProofMismatch);
        }
        let u32_ty = self.ty_u32()?;
        let v3_ty = self.intern_type(SpvTyKey::Vec { elem: u32_ty, count: 3 })?;
        let loaded = self.fresh_id()?;
        emit_inst(self.sec_body, OP_LOAD, &[v3_ty, loaded, var])?;
        let comp = self.fresh_id()?;
        emit_inst(
            self.sec_body,
            OP_COMPOSITE_EXTRACT,
            &[u32_ty, comp, loaded, u32::from(axis)],
        )?;
        self.store_val(out_val, comp)
    }

    fn emit_unary_ssa(
        &mut self,
        op: UnaryOp,
        src_s: ScalarTy,
        dst_s: ScalarTy,
        dst_ty: u32,
        a: u32,
    ) -> Result<u32, LowerGpuError> using alloc: Alloc<'_> {
        if src_s == ScalarTy::F64 && matches!(op, UnaryOp::Exp | UnaryOp::Sin | UnaryOp::Cos) {
            return Err(LowerGpuError::UnsupportedOperation {
                what: "SPIR-V: GLSL.std.450 Exp, Sin and Cos do not accept f64",
            });
        }
        Ok(match op {
            UnaryOp::Neg => {
                let res = self.fresh_id()?;
                let spv_op = if src_s.is_float() { OP_F_NEGATE } else { OP_S_NEGATE };
                emit_inst(self.sec_body, spv_op, &[dst_ty, res, a])?;
                res
            }
            UnaryOp::Not => {
                let res = self.fresh_id()?;
                let spv_op = if src_s == ScalarTy::Bool { OP_LOGICAL_NOT } else { OP_NOT };
                emit_inst(self.sec_body, spv_op, &[dst_ty, res, a])?;
                res
            }
            UnaryOp::Abs => {
                if src_s.is_float() {
                    let res = self.fresh_id()?;
                    emit_inst(
                        self.sec_body,
                        OP_EXT_INST,
                        &[dst_ty, res, self.glsl_ext_id, GLSL_FABS, a],
                    )?;
                    res
                } else if src_s.is_signed_int() {
                    let res = self.fresh_id()?;
                    emit_inst(
                        self.sec_body,
                        OP_EXT_INST,
                        &[dst_ty, res, self.glsl_ext_id, GLSL_SABS, a],
                    )?;
                    res
                } else {
                    a
                }
            }
            UnaryOp::Sqrt => self.emit_glsl_unary(GLSL_SQRT, dst_ty, a)?,
            UnaryOp::Exp => self.emit_glsl_unary(GLSL_EXP, dst_ty, a)?,
            UnaryOp::Sin => self.emit_glsl_unary(GLSL_SIN, dst_ty, a)?,
            UnaryOp::Cos => self.emit_glsl_unary(GLSL_COS, dst_ty, a)?,
            UnaryOp::Floor => self.emit_glsl_unary(GLSL_FLOOR, dst_ty, a)?,
            UnaryOp::Fract => self.emit_glsl_unary(GLSL_FRACT, dst_ty, a)?,
            UnaryOp::Rsqrt => self.emit_glsl_unary(GLSL_INVERSE_SQRT, dst_ty, a)?,
            UnaryOp::Cast(_) => self.emit_cast_ssa(src_s, dst_s, dst_ty, a)?,
        })
    }

    fn emit_glsl_unary(&mut self, ext_op: u32, dst_ty: u32, a: u32) -> Result<u32, LowerGpuError> using alloc: Alloc<'_> {
        let res = self.fresh_id()?;
        emit_inst(self.sec_body, OP_EXT_INST, &[dst_ty, res, self.glsl_ext_id, ext_op, a])?;
        Ok(res)
    }

    fn emit_cast_ssa(
        &mut self,
        src_s: ScalarTy,
        dst_s: ScalarTy,
        dst_ty: u32,
        a: u32,
    ) -> Result<u32, LowerGpuError> using alloc: Alloc<'_> {
        if src_s == dst_s {
            return Ok(a);
        }
        if src_s == ScalarTy::Bool {
            let (c1, c0) = match dst_s {
                ScalarTy::I32 => (
                    self.intern_const(SpvConstKey::I32(1))?,
                    self.intern_const(SpvConstKey::I32(0))?,
                ),
                ScalarTy::U32 => (
                    self.intern_const(SpvConstKey::U32(1))?,
                    self.intern_const(SpvConstKey::U32(0))?,
                ),
                ScalarTy::I64 => (
                    self.intern_const(SpvConstKey::I64(1))?,
                    self.intern_const(SpvConstKey::I64(0))?,
                ),
                ScalarTy::U64 => (
                    self.intern_const(SpvConstKey::U64(1))?,
                    self.intern_const(SpvConstKey::U64(0))?,
                ),
                ScalarTy::F32 => (
                    self.intern_const(SpvConstKey::F32(1.0_f32.to_bits()))?,
                    self.intern_const(SpvConstKey::F32(0.0_f32.to_bits()))?,
                ),
                ScalarTy::F64 => (
                    self.intern_const(SpvConstKey::F64(1.0_f64.to_bits()))?,
                    self.intern_const(SpvConstKey::F64(0.0_f64.to_bits()))?,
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
            let res = self.fresh_id()?;
            emit_inst(self.sec_body, OP_SELECT, &[dst_ty, res, a, c1, c0])?;
            return Ok(res);
        }
        if dst_s == ScalarTy::Bool {
            let zero = match src_s {
                ScalarTy::I32 => self.intern_const(SpvConstKey::I32(0))?,
                ScalarTy::U32 => self.intern_const(SpvConstKey::U32(0))?,
                ScalarTy::I64 => self.intern_const(SpvConstKey::I64(0))?,
                ScalarTy::U64 => self.intern_const(SpvConstKey::U64(0))?,
                ScalarTy::F32 => self.intern_const(SpvConstKey::F32(0.0_f32.to_bits()))?,
                ScalarTy::F64 => self.intern_const(SpvConstKey::F64(0.0_f64.to_bits()))?,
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
            let res = self.fresh_id()?;
            let op = if src_s.is_float() { OP_F_UNORD_NOT_EQUAL } else { OP_I_NOT_EQUAL };
            emit_inst(self.sec_body, op, &[dst_ty, res, a, zero])?;
            return Ok(res);
        }
        let res = self.fresh_id()?;
        match (src_s.is_float(), dst_s.is_float()) {
            (true, true) => emit_inst(self.sec_body, OP_F_CONVERT, &[dst_ty, res, a])?,
            (true, false) => {
                // OpConvertFTo* is undefined outside the destination range. Use
                // exact powers of two for the exclusive upper bound, since MAX
                // itself may round up. Ordered comparisons send NaN to zero.
                let signed = dst_s.is_signed_int();
                let power = dst_s.bit_width() - u32::from(signed);
                let (lo, hi, zero) = if src_s == ScalarTy::F32 {
                    let top = (127 + power) << 23;
                    (
                        SpvConstKey::F32(if signed { top | (1 << 31) } else { 0 }),
                        SpvConstKey::F32(top),
                        SpvConstKey::F32(0),
                    )
                } else {
                    let top = (1023 + u64::from(power)) << 52;
                    (
                        SpvConstKey::F64(if signed { top | (1 << 63) } else { 0 }),
                        SpvConstKey::F64(top),
                        SpvConstKey::F64(0),
                    )
                };
                let (min, max) = match dst_s {
                    ScalarTy::I32 => (SpvConstKey::I32(i32::MIN), SpvConstKey::I32(i32::MAX)),
                    ScalarTy::I64 => (SpvConstKey::I64(i64::MIN), SpvConstKey::I64(i64::MAX)),
                    ScalarTy::U32 => (SpvConstKey::U32(0), SpvConstKey::U32(u32::MAX)),
                    ScalarTy::U64 => (SpvConstKey::U64(0), SpvConstKey::U64(u64::MAX)),
                    ScalarTy::Bool | ScalarTy::I8 | ScalarTy::I16 | ScalarTy::U8
                    | ScalarTy::U16 | ScalarTy::Fp8 | ScalarTy::F16 | ScalarTy::Bf16
                    | ScalarTy::F32 | ScalarTy::F64 => {
                        return Err(LowerGpuError::UnsupportedType { ty: dst_s, target: "SPIR-V" });
                    }
                };
                let lo = self.intern_const(lo)?;
                let hi = self.intern_const(hi)?;
                let zero = self.intern_const(zero)?;
                let min = self.intern_const(min)?;
                let max = self.intern_const(max)?;
                let bool_ty = self.ty_bool()?;
                let src_ty = self.ty_scalar(src_s)?;
                let ge_lo = self.fresh_id()?;
                let lt_hi = self.fresh_id()?;
                let valid = self.fresh_id()?;
                let safe = self.fresh_id()?;
                let converted = self.fresh_id()?;
                let below = self.fresh_id()?;
                let above = self.fresh_id()?;
                let lower = self.fresh_id()?;
                emit_inst(self.sec_body, OP_F_ORD_GREATER_THAN_EQUAL, &[bool_ty, ge_lo, a, lo])?;
                emit_inst(self.sec_body, OP_F_ORD_LESS_THAN, &[bool_ty, lt_hi, a, hi])?;
                emit_inst(self.sec_body, OP_LOGICAL_AND, &[bool_ty, valid, ge_lo, lt_hi])?;
                emit_inst(self.sec_body, OP_SELECT, &[src_ty, safe, valid, a, zero])?;
                let op = if signed { OP_CONVERT_F_TO_S } else { OP_CONVERT_F_TO_U };
                emit_inst(self.sec_body, op, &[dst_ty, converted, safe])?;
                emit_inst(self.sec_body, OP_F_ORD_LESS_THAN, &[bool_ty, below, a, lo])?;
                emit_inst(self.sec_body, OP_F_ORD_GREATER_THAN_EQUAL, &[bool_ty, above, a, hi])?;
                emit_inst(self.sec_body, OP_SELECT, &[dst_ty, lower, below, min, converted])?;
                emit_inst(self.sec_body, OP_SELECT, &[dst_ty, res, above, max, lower])?;
            }
            (false, true) => {
                let op = if src_s.is_signed_int() { OP_CONVERT_S_TO_F } else { OP_CONVERT_U_TO_F };
                emit_inst(self.sec_body, op, &[dst_ty, res, a])?;
            }
            (false, false) => {
                if src_s.byte_width() == dst_s.byte_width() {
                    emit_inst(self.sec_body, OP_BITCAST, &[dst_ty, res, a])?;
                } else if src_s.byte_width() < dst_s.byte_width()
                    && src_s.is_signed_int() != dst_s.is_signed_int()
                {
                    // Extend according to the source before reinterpreting the widened bits.
                    let (op, wide) = if src_s.is_signed_int() {
                        (OP_S_CONVERT, ScalarTy::I64)
                    } else {
                        (OP_U_CONVERT, ScalarTy::U64)
                    };
                    let wide_ty = self.ty_scalar(wide)?;
                    let tmp = self.fresh_id()?;
                    emit_inst(self.sec_body, op, &[wide_ty, tmp, a])?;
                    emit_inst(self.sec_body, OP_BITCAST, &[dst_ty, res, tmp])?;
                } else {
                    let op = if dst_s.is_signed_int() { OP_S_CONVERT } else { OP_U_CONVERT };
                    emit_inst(self.sec_body, op, &[dst_ty, res, a])?;
                }
            }
        }
        Ok(res)
    }

    fn emit_binary_ssa(
        &mut self,
        op: BinaryOp,
        lhs_s: ScalarTy,
        dst_ty: u32,
        l: u32,
        r: u32,
        contract_fma: bool,
    ) -> Result<u32, LowerGpuError> using alloc: Alloc<'_> {
        let res = self.fresh_id()?;
        if lhs_s == ScalarTy::Bool {
            let opcode = match op {
                BinaryOp::Eq => OP_LOGICAL_EQUAL,
                BinaryOp::Ne | BinaryOp::Xor => OP_LOGICAL_NOT_EQUAL,
                BinaryOp::Or => OP_LOGICAL_OR,
                BinaryOp::And => OP_LOGICAL_AND,
                BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div
                | BinaryOp::Rem | BinaryOp::Min | BinaryOp::Max | BinaryOp::Pow
                | BinaryOp::Atan2 | BinaryOp::Shl | BinaryOp::Shr | BinaryOp::Lt
                | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                    return Err(LowerGpuError::UnsupportedOperation {
                        what: "SPIR-V: invalid boolean binary operation",
                    });
                }
            };
            emit_inst(self.sec_body, opcode, &[dst_ty, res, l, r])?;
        } else if lhs_s.is_float() {
            if lhs_s == ScalarTy::F64 && matches!(op, BinaryOp::Pow | BinaryOp::Atan2) {
                return Err(LowerGpuError::UnsupportedOperation {
                    what: "SPIR-V: GLSL.std.450 Pow and Atan2 do not accept f64",
                });
            }
            if !contract_fma && matches!(op, BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul) {
                emit_inst(self.sec_decor, OP_DECORATE, &[res, DEC_NO_CONTRACTION])?;
            }
            match op {
                BinaryOp::Add => emit_inst(self.sec_body, OP_F_ADD, &[dst_ty, res, l, r])?,
                BinaryOp::Sub => emit_inst(self.sec_body, OP_F_SUB, &[dst_ty, res, l, r])?,
                BinaryOp::Mul => emit_inst(self.sec_body, OP_F_MUL, &[dst_ty, res, l, r])?,
                BinaryOp::Div => emit_inst(self.sec_body, OP_F_DIV, &[dst_ty, res, l, r])?,
                BinaryOp::Rem => emit_inst(self.sec_body, OP_F_REM, &[dst_ty, res, l, r])?,
                BinaryOp::Min => emit_inst(
                    self.sec_body,
                    OP_EXT_INST,
                    &[dst_ty, res, self.glsl_ext_id, GLSL_NMIN, l, r],
                )?,
                BinaryOp::Max => emit_inst(
                    self.sec_body,
                    OP_EXT_INST,
                    &[dst_ty, res, self.glsl_ext_id, GLSL_NMAX, l, r],
                )?,
                BinaryOp::Pow => emit_inst(
                    self.sec_body,
                    OP_EXT_INST,
                    &[dst_ty, res, self.glsl_ext_id, GLSL_POW, l, r],
                )?,
                BinaryOp::Atan2 => emit_inst(
                    self.sec_body,
                    OP_EXT_INST,
                    &[dst_ty, res, self.glsl_ext_id, GLSL_ATAN2, l, r],
                )?,
                BinaryOp::Eq => {
                    emit_inst(self.sec_body, OP_F_ORD_EQUAL, &[dst_ty, res, l, r])?;
                }
                BinaryOp::Ne => {
                    emit_inst(self.sec_body, OP_F_UNORD_NOT_EQUAL, &[dst_ty, res, l, r])?;
                }
                BinaryOp::Lt => {
                    emit_inst(self.sec_body, OP_F_ORD_LESS_THAN, &[dst_ty, res, l, r])?;
                }
                BinaryOp::Le => {
                    emit_inst(self.sec_body, OP_F_ORD_LESS_THAN_EQUAL, &[dst_ty, res, l, r])?;
                }
                BinaryOp::Gt => {
                    emit_inst(self.sec_body, OP_F_ORD_GREATER_THAN, &[dst_ty, res, l, r])?;
                }
                BinaryOp::Ge => {
                    emit_inst(
                        self.sec_body,
                        OP_F_ORD_GREATER_THAN_EQUAL,
                        &[dst_ty, res, l, r],
                    )?;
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
                BinaryOp::Add => emit_inst(self.sec_body, OP_I_ADD, &[dst_ty, res, l, r])?,
                BinaryOp::Sub => emit_inst(self.sec_body, OP_I_SUB, &[dst_ty, res, l, r])?,
                BinaryOp::Mul => emit_inst(self.sec_body, OP_I_MUL, &[dst_ty, res, l, r])?,
                BinaryOp::Pow | BinaryOp::Atan2 => {
                    return Err(LowerGpuError::UnsupportedOperation {
                        what: "SPIR-V: pow and atan2 require floating-point operands",
                    });
                }
                BinaryOp::Div => emit_inst(
                    self.sec_body,
                    if signed { OP_S_DIV } else { OP_U_DIV },
                    &[dst_ty, res, l, r],
                )?,
                BinaryOp::Rem => emit_inst(
                    self.sec_body,
                    if signed { OP_S_REM } else { OP_U_MOD },
                    &[dst_ty, res, l, r],
                )?,
                BinaryOp::Min => emit_inst(
                    self.sec_body,
                    OP_EXT_INST,
                    &[
                        dst_ty,
                        res,
                        self.glsl_ext_id,
                        if signed { GLSL_SMIN } else { GLSL_UMIN },
                        l,
                        r,
                    ],
                )?,
                BinaryOp::Max => emit_inst(
                    self.sec_body,
                    OP_EXT_INST,
                    &[
                        dst_ty,
                        res,
                        self.glsl_ext_id,
                        if signed { GLSL_SMAX } else { GLSL_UMAX },
                        l,
                        r,
                    ],
                )?,
                BinaryOp::And => {
                    emit_inst(self.sec_body, OP_BITWISE_AND, &[dst_ty, res, l, r])?;
                }
                BinaryOp::Or => {
                    emit_inst(self.sec_body, OP_BITWISE_OR, &[dst_ty, res, l, r])?;
                }
                BinaryOp::Xor => {
                    emit_inst(self.sec_body, OP_BITWISE_XOR, &[dst_ty, res, l, r])?;
                }
                BinaryOp::Shl | BinaryOp::Shr => {
                    // SPIR-V leaves counts >= the base width undefined.
                    let mask = match lhs_s {
                        ScalarTy::I32 => SpvConstKey::I32(31),
                        ScalarTy::U32 => SpvConstKey::U32(31),
                        ScalarTy::I64 => SpvConstKey::I64(63),
                        ScalarTy::U64 => SpvConstKey::U64(63),
                        ScalarTy::I8 | ScalarTy::U8 | ScalarTy::I16 | ScalarTy::U16
                        | ScalarTy::Bool | ScalarTy::Fp8 | ScalarTy::F16 | ScalarTy::Bf16
                        | ScalarTy::F32 | ScalarTy::F64 => return Err(LowerGpuError::ProofMismatch),
                    };
                    let mask = self.intern_const(mask)?;
                    let count = self.fresh_id()?;
                    emit_inst(self.sec_body, OP_BITWISE_AND, &[dst_ty, count, r, mask])?;
                    let opcode = if op == BinaryOp::Shl {
                        OP_SHIFT_LEFT_LOGICAL
                    } else if signed {
                        OP_SHIFT_RIGHT_ARITHMETIC
                    } else {
                        OP_SHIFT_RIGHT_LOGICAL
                    };
                    emit_inst(self.sec_body, opcode, &[dst_ty, res, l, count])?;
                }
                BinaryOp::Eq => emit_inst(self.sec_body, OP_I_EQUAL, &[dst_ty, res, l, r])?,
                BinaryOp::Ne => {
                    emit_inst(self.sec_body, OP_I_NOT_EQUAL, &[dst_ty, res, l, r])?;
                }
                BinaryOp::Lt => emit_inst(
                    self.sec_body,
                    if signed { OP_S_LESS_THAN } else { OP_U_LESS_THAN },
                    &[dst_ty, res, l, r],
                )?,
                BinaryOp::Le => emit_inst(
                    self.sec_body,
                    if signed { OP_S_LESS_THAN_EQUAL } else { OP_U_LESS_THAN_EQUAL },
                    &[dst_ty, res, l, r],
                )?,
                BinaryOp::Gt => emit_inst(
                    self.sec_body,
                    if signed { OP_S_GREATER_THAN } else { OP_U_GREATER_THAN },
                    &[dst_ty, res, l, r],
                )?,
                BinaryOp::Ge => emit_inst(
                    self.sec_body,
                    if signed { OP_S_GREATER_THAN_EQUAL } else { OP_U_GREATER_THAN_EQUAL },
                    &[dst_ty, res, l, r],
                )?,
            }
        }
        Ok(res)
    }

    fn emit_monoid_ssa(
        &mut self,
        op: MonoidOp,
        scalar: ScalarTy,
        dst_ty: u32,
        acc: u32,
        val: u32,
    ) -> Result<u32, LowerGpuError> using alloc: Alloc<'_> {
        let bin = match op {
            MonoidOp::Add => BinaryOp::Add,
            MonoidOp::Mul => BinaryOp::Mul,
            MonoidOp::Min => BinaryOp::Min,
            MonoidOp::Max => BinaryOp::Max,
        };
        if scalar.is_float() && matches!(op, MonoidOp::Min | MonoidOp::Max) {
            // combine_f32 propagates NaNs and chooses the right operand for equal zeros.
            // An ordered comparison selects val for unordered inputs, so preserve a NaN
            // accumulator explicitly as well.
            let bool_ty = self.ty_bool()?;
            let cmp = if op == MonoidOp::Min { OP_F_ORD_LESS_THAN } else { OP_F_ORD_GREATER_THAN };
            let better = self.fresh_id()?;
            let nan = self.fresh_id()?;
            let keep = self.fresh_id()?;
            let res = self.fresh_id()?;
            emit_inst(self.sec_body, cmp, &[bool_ty, better, acc, val])?;
            emit_inst(self.sec_body, OP_F_UNORD_NOT_EQUAL, &[bool_ty, nan, acc, acc])?;
            emit_inst(self.sec_body, OP_LOGICAL_OR, &[bool_ty, keep, better, nan])?;
            emit_inst(self.sec_body, OP_SELECT, &[dst_ty, res, keep, acc, val])?;
            return Ok(res);
        }
        // Keep reduction steps separately rounded across fused stages.
        self.emit_binary_ssa(bin, scalar, dst_ty, acc, val, false)
    }

    fn emit_pure_region(
        &mut self,
        region: RegionId,
    ) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
        for &nid in self.module.region_nodes(region) {
            let &kind = self.module.node_kinds().get(nid.index())
                .ok_or(LowerGpuError::ProofMismatch)?;
            let outs = self.module.node_outputs(nid);
            let policy = self.module.node_policies().get(nid.index())
                .ok_or(LowerGpuError::ProofMismatch)?;
            self.emit_simple_node(kind, outs, policy.contract_fma)?;
        }
        Ok(())
    }

    fn emit_fused_pipeline(
        &mut self,
        source_buf: ValId,
        rhs_buf: Option<ValId>,
        len: u32,
        elem: ScalarTy,
        stages: RangeU32,
        sink: FusedSink,
        outs: &[ValId],
    ) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
        match sink {
            FusedSink::Scan { out_buf, .. } | FusedSink::Store { out_buf } => {
                check_spirv_store(self.module, out_buf)?;
            }
            FusedSink::Reduce { .. } => {}
        }
        let acc_val = *outs.first().ok_or(LowerGpuError::ProofMismatch)?;
        let acc_scalar = self.module.val_ty(acc_val)
            .and_then(AirGpuTy::scalar).ok_or(LowerGpuError::ProofMismatch)?;

        // Initialize accumulator before the fused loop.
        match sink {
            FusedSink::Reduce { init, .. } | FusedSink::Scan { init, .. } => {
                let iv = self.load_val(init)?;
                self.store_val(acc_val, iv)?;
            }
            FusedSink::Store { .. } => {
                let c0 = self.intern_const(SpvConstKey::U32(0))?;
                self.store_val(acc_val, c0)?;
            }
        }

        let u32_ty = self.ty_u32()?;
        let bool_ty = self.ty_bool()?;
        let c0 = self.intern_const(SpvConstKey::U32(0))?;
        let c1 = self.intern_const(SpvConstKey::U32(1))?;
        let c_len = self.intern_const(SpvConstKey::U32(len))?;

        let i_var = self.alloc_fn_var(u32_ty)?;
        emit_inst(self.sec_body, OP_STORE, &[i_var, c0])?;

        let hdr_lbl = self.fresh_id()?;
        let body_lbl = self.fresh_id()?;
        let cont_lbl = self.fresh_id()?;
        let merge_lbl = self.fresh_id()?;

        emit_inst(self.sec_body, OP_BRANCH, &[hdr_lbl])?;
        emit_inst(self.sec_body, OP_LABEL, &[hdr_lbl])?;
        let cur_i = self.fresh_id()?;
        emit_inst(self.sec_body, OP_LOAD, &[u32_ty, cur_i, i_var])?;
        let cmp = self.fresh_id()?;
        emit_inst(self.sec_body, OP_U_LESS_THAN, &[bool_ty, cmp, cur_i, c_len])?;
        emit_inst(self.sec_body, OP_LOOP_MERGE, &[merge_lbl, cont_lbl, 0])?;
        emit_inst(self.sec_body, OP_BRANCH_CONDITIONAL, &[cmp, body_lbl, merge_lbl])?;

        emit_inst(self.sec_body, OP_LABEL, &[body_lbl])?;
        self.emit_fuel_guard(merge_lbl)?;
        let (src_ty, src_gep) = self.emit_buf_gep(source_buf, cur_i)?;
        let mut cur_ssa = self.fresh_id()?;
        emit_inst(self.sec_body, OP_LOAD, &[src_ty, cur_ssa, src_gep])?;
        let mut cur_scalar = elem;

        let rhs_ssa = if let Some(rb) = rhs_buf {
            let (r_ty, r_gep) = self.emit_buf_gep(rb, cur_i)?;
            let loaded = self.fresh_id()?;
            emit_inst(self.sec_body, OP_LOAD, &[r_ty, loaded, r_gep])?;
            Some(loaded)
        } else {
            None
        };

        for &stage in self.module.fused_stage_slice(stages) {
            match stage {
                FusedStage::Map { region } => {
                    let p0 = *self.module.region_params(region).first().ok_or(LowerGpuError::ProofMismatch)?;
                    self.store_val(p0, cur_ssa)?;
                    self.emit_pure_region(region)?;
                    let res_v = *self.module.region_results(region).first().ok_or(LowerGpuError::ProofMismatch)?;
                    cur_ssa = self.load_val(res_v)?;
                    if let Some(ns) = self.module.val_ty(res_v).and_then(AirGpuTy::scalar) {
                        cur_scalar = ns;
                    }
                }
                FusedStage::ZipMap { region } => {
                    let &[left, right] = self.module.region_params(region) else {
                        return Err(LowerGpuError::ProofMismatch);
                    };
                    self.store_val(left, cur_ssa)?;
                    self.store_val(right, rhs_ssa.ok_or(LowerGpuError::ProofMismatch)?)?;
                    self.emit_pure_region(region)?;
                    let res_v = *self.module.region_results(region).first().ok_or(LowerGpuError::ProofMismatch)?;
                    cur_ssa = self.load_val(res_v)?;
                    if let Some(ns) = self.module.val_ty(res_v).and_then(AirGpuTy::scalar) {
                        cur_scalar = ns;
                    }
                }
                FusedStage::Filter { region } => {
                    let p0 = *self.module.region_params(region).first().ok_or(LowerGpuError::ProofMismatch)?;
                    self.store_val(p0, cur_ssa)?;
                    self.emit_pure_region(region)?;
                    let pred_v = *self.module.region_results(region).first().ok_or(LowerGpuError::ProofMismatch)?;
                    let pred_ssa = self.load_val(pred_v)?;
                    let pass_lbl = self.fresh_id()?;
                    emit_inst(self.sec_body, OP_SELECTION_MERGE, &[pass_lbl, 0])?;
                    emit_inst(
                        self.sec_body,
                        OP_BRANCH_CONDITIONAL,
                        &[pred_ssa, pass_lbl, cont_lbl],
                    )?;
                    emit_inst(self.sec_body, OP_LABEL, &[pass_lbl])?;
                }
            }
        }

        // Terminal sink update.
        let acc_ty = self.ty_scalar(acc_scalar)?;
        match sink {
            FusedSink::Reduce { op, .. } => {
                let acc_ssa = self.load_val(acc_val)?;
                let next_acc =
                    self.emit_monoid_ssa(op, cur_scalar, acc_ty, acc_ssa, cur_ssa)?;
                self.store_val(acc_val, next_acc)?;
            }
            FusedSink::Scan { op, out_buf, inclusive, .. } => {
                let acc_ssa = self.load_val(acc_val)?;
                let next_acc =
                    self.emit_monoid_ssa(op, cur_scalar, acc_ty, acc_ssa, cur_ssa)?;
                let (_, dst_gep) = self.emit_buf_gep(out_buf, cur_i)?;
                emit_inst(
                    self.sec_body,
                    OP_STORE,
                    &[dst_gep, if inclusive { next_acc } else { acc_ssa }],
                )?;
                self.store_val(acc_val, next_acc)?;
            }
            FusedSink::Store { out_buf } => {
                let idx_ssa = self.load_val(acc_val)?;
                let (_, dst_gep) = self.emit_buf_gep(out_buf, idx_ssa)?;
                emit_inst(self.sec_body, OP_STORE, &[dst_gep, cur_ssa])?;
                let next_cnt = self.fresh_id()?;
                emit_inst(self.sec_body, OP_I_ADD, &[u32_ty, next_cnt, idx_ssa, c1])?;
                self.store_val(acc_val, next_cnt)?;
            }
        }

        emit_inst(self.sec_body, OP_BRANCH, &[cont_lbl])?;
        emit_inst(self.sec_body, OP_LABEL, &[cont_lbl])?;
        let i_cur = self.fresh_id()?;
        emit_inst(self.sec_body, OP_LOAD, &[u32_ty, i_cur, i_var])?;
        let i_next = self.fresh_id()?;
        emit_inst(self.sec_body, OP_I_ADD, &[u32_ty, i_next, i_cur, c1])?;
        emit_inst(self.sec_body, OP_STORE, &[i_var, i_next])?;
        emit_inst(self.sec_body, OP_BRANCH, &[hdr_lbl])?;

        emit_inst(self.sec_body, OP_LABEL, &[merge_lbl])?;
        Ok(())
    }
}

/// Emits a valid SPIR-V 1.6 binary directly from verified RVSDG `module` (zero Relooper).
pub fn emit_spirv(
    module: &AirGpuModule,
    verified: &VerifiedGpuAir,
    func_idx: usize,
    opts: GpuEmitOpts<'_>,
) -> Result<SpirvModule, LowerGpuError> using alloc: Alloc<'_> {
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
    let [x, y, z] = if func.is_gpu_kernel { func.workgroup_size } else { opts.workgroup_size };
    if !matches!(x.checked_mul(y).and_then(|xy| xy.checked_mul(z)), Some(1..)) {
        return Err(LowerGpuError::UnsupportedOperation {
            what: "SPIR-V: workgroup volume must be a positive u32",
        });
    }

    // Scan function regions for capabilities (Int64 / Int64Atomics / Float64) and used GPU builtins.
    let mut used_builtins = [false; 4];
    let mut uses_i64 = false;
    let mut uses_i64_atomics = false;
    let mut uses_f64 = false;
    let mut locals = LinearGuard::new(CompactVec::<ValId>::new(), |v| v.drop_with(alloc));
    {
        let mut scan_stack =
            LinearGuard::new(CompactVec::<RegionId>::new(), |v| v.drop_with(alloc));
        scan_stack.try_push(root).map_err(|r| LowerGpuError::Allocation(r.why))?;
        while let Some(rid) = scan_stack.pop() {
            for &value in module.region_params(rid).iter().chain(module.region_results(rid)) {
                if let Some(ty) = module.val_ty(value) {
                    check_spirv_type(ty)?;
                }
            }
            for &p in module.region_params(rid) {
                if rid != root {
                    locals.try_push(p).map_err(|r| LowerGpuError::Allocation(r.why))?;
                }
                note_scalar_caps(module.val_ty(p), &mut uses_i64, &mut uses_f64);
            }
            for &nid in module.region_nodes(rid) {
                for &ov in module.node_outputs(nid) {
                    locals.try_push(ov).map_err(|r| LowerGpuError::Allocation(r.why))?;
                    if let Some(ty) = module.val_ty(ov) {
                        if matches!(ty, AirGpuTy::Ptr { .. }) {
                            return Err(LowerGpuError::UnsupportedOperation {
                                what: "SPIR-V: dynamically selected pointer results are unsupported",
                            });
                        }
                        check_spirv_type(ty)?;
                    }
                    note_scalar_caps(module.val_ty(ov), &mut uses_i64, &mut uses_f64);
                }
                let &kind = module.node_kinds().get(nid.index())
                    .ok_or(LowerGpuError::ProofMismatch)?;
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
                        let [global_id, _, _, _] = &mut used_builtins;
                        *global_id = true;
                    }
                    NodeKind::GpuBuiltin { kind: bk, .. } => {
                        let slot = used_builtins
                            .get_mut(gpu_builtin_slot(bk))
                            .ok_or(LowerGpuError::ProofMismatch)?;
                        *slot = true;
                    }
                    NodeKind::If { then_region, else_region, .. } => {
                        scan_stack.try_push(then_region).map_err(|r| LowerGpuError::Allocation(r.why))?;
                        scan_stack.try_push(else_region).map_err(|r| LowerGpuError::Allocation(r.why))?;
                    }
                    NodeKind::Switch { arms, default_region, .. } => {
                        scan_stack.try_push(default_region).map_err(|r| LowerGpuError::Allocation(r.why))?;
                        for &arm in module.switch_arm_slice(arms) {
                            scan_stack.try_push(arm.region).map_err(|r| LowerGpuError::Allocation(r.why))?;
                        }
                    }
                    NodeKind::For { body_region, .. } | NodeKind::Tile { body_region, .. } => {
                        scan_stack.try_push(body_region).map_err(|r| LowerGpuError::Allocation(r.why))?;
                    }
                    NodeKind::While { cond_region, body_region, .. } => {
                        scan_stack.try_push(cond_region).map_err(|r| LowerGpuError::Allocation(r.why))?;
                        scan_stack.try_push(body_region).map_err(|r| LowerGpuError::Allocation(r.why))?;
                    }
                    NodeKind::FusedPipeline { stages, .. } => {
                        for &st in module.fused_stage_slice(stages) {
                            let r = match st {
                                FusedStage::Map { region }
                                | FusedStage::ZipMap { region }
                                | FusedStage::Filter { region } => region,
                            };
                            scan_stack.try_push(r).map_err(|r| LowerGpuError::Allocation(r.why))?;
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

    let mut sec_caps = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    let mut sec_ext_import = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    let mut sec_entry = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    let mut sec_exec_mode = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    let mut sec_decor = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    let mut sec_types = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    let mut sec_func_vars = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    let mut sec_body = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));

    let mut type_cache =
        LinearGuard::new(BTreeMap::<SpvTyKey, u32>::new(), |v| v.drop_with(alloc));
    let mut const_cache =
        LinearGuard::new(BTreeMap::<SpvConstKey, u32>::new(), |v| v.drop_with(alloc));
    let mut val_vars = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    val_vars.try_resize(module.val_count(), 0).map_err(LowerGpuError::Allocation)?;
    let mut buf_infos =
        LinearGuard::new(CompactVec::<Option<BufInfo>>::new(), |v| v.drop_with(alloc));
    buf_infos.try_resize(module.val_count(), None).map_err(LowerGpuError::Allocation)?;
    let mut iface_vars = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));

    emit_inst(&mut sec_caps, OP_CAPABILITY, &[CAP_SHADER])?;
    if uses_i64 {
        emit_inst(&mut sec_caps, OP_CAPABILITY, &[CAP_INT64])?;
    }
    if uses_i64_atomics {
        emit_inst(&mut sec_caps, OP_CAPABILITY, &[CAP_INT64_ATOMICS])?;
    }
    if uses_f64 {
        emit_inst(&mut sec_caps, OP_CAPABILITY, &[CAP_FLOAT64])?;
    }

    let glsl_ext_id = 1u32;
    emit_inst_str(&mut sec_ext_import, OP_EXT_INST_IMPORT, &[glsl_ext_id], "GLSL.std.450", &[])?;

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
            Some(AirGpuTy::Scalar(ScalarTy::Bool))
            | Some(AirGpuTy::Ptr { elem: ScalarTy::Bool, space: AddrSpace::Global | AddrSpace::Constant }) => {
                return Err(LowerGpuError::UnsupportedOperation {
                    what: "SPIR-V: externally visible booleans require a physical integer layout",
                });
            }
            Some(AirGpuTy::Ptr { space: AddrSpace::Uniform, .. }) => {
                return Err(LowerGpuError::UnsupportedOperation {
                    what: "SPIR-V: uniform blocks require a statically sized array",
                });
            }
            Some(AirGpuTy::Ptr { elem, space }) => {
                let elem_ty = ctx.ty_scalar(elem)?;
                let (storage, wrapped, var_id) = if space == AddrSpace::Shared {
                    let tile = module.shared_tile(p).ok_or(LowerGpuError::UnsupportedOperation {
                        what: "SPIR-V: shared pointer requires a tile storage annotation",
                    })?;
                    if tile.shared_bytes == 0 || tile.shared_bytes % elem.byte_width() != 0 {
                        return Err(LowerGpuError::UnsupportedOperation {
                            what: "SPIR-V: shared tile must contain a positive whole number of elements",
                        });
                    }
                    let len = tile.shared_bytes / elem.byte_width();
                    let len_const = ctx.intern_const(SpvConstKey::U32(len))?;
                    let arr_ty =
                        ctx.intern_type(SpvTyKey::Array { elem: elem_ty, len_const })?;
                    let ptr_ty = ctx.ty_ptr(STORAGE_WORKGROUP, arr_ty)?;
                    let vid = ctx.fresh_id()?;
                    emit_inst(ctx.sec_types, OP_VARIABLE, &[ptr_ty, vid, STORAGE_WORKGROUP])?;
                    (STORAGE_WORKGROUP, false, vid)
                } else {
                    let sc = STORAGE_STORAGE_BUFFER;
                    let rarr_ty = ctx.intern_type(
                        SpvTyKey::RuntimeArray { elem: elem_ty, stride: elem.byte_width() },
                    )?;
                    let st_ty = ctx.intern_type(SpvTyKey::Struct1 { field: rarr_ty })?;
                    let ptr_ty = ctx.ty_ptr(sc, st_ty)?;
                    let vid = ctx.fresh_id()?;
                    emit_inst(ctx.sec_types, OP_VARIABLE, &[ptr_ty, vid, sc])?;
                    if space == AddrSpace::Constant {
                        emit_inst(ctx.sec_decor, OP_DECORATE, &[vid, DEC_NON_WRITABLE])?;
                    }
                    emit_inst(ctx.sec_decor, OP_DECORATE, &[vid, DEC_DESCRIPTOR_SET, 0])?;
                    emit_inst(ctx.sec_decor, OP_DECORATE, &[vid, DEC_BINDING, binding])?;
                    binding = binding.checked_add(1).ok_or(LowerGpuError::UnsupportedOperation {
                        what: "SPIR-V: binding index overflow",
                    })?;
                    (sc, true, vid)
                };
                iface_vars.try_push(var_id).map_err(|r| LowerGpuError::Allocation(r.why))?;
                *ctx.buf_infos.get_mut(p.index()).ok_or(LowerGpuError::ProofMismatch)? = Some(BufInfo {
                    var_id, elem, storage, wrapped_in_struct: wrapped,
                });
            }
            Some(AirGpuTy::Scalar(s)) => {
                // Wrap scalar uniform in a Block struct at DescriptorSet 0, Binding `binding`,
                // and copy into a Function variable at entry so all scalar reads are uniform.
                let s_ty = ctx.ty_scalar(s)?;
                let st_ty = ctx.intern_type(SpvTyKey::Struct1 { field: s_ty })?;
                let ptr_u_st = ctx.ty_ptr(STORAGE_UNIFORM, st_ty)?;
                let u_var = ctx.fresh_id()?;
                emit_inst(ctx.sec_types, OP_VARIABLE, &[ptr_u_st, u_var, STORAGE_UNIFORM])?;
                emit_inst(ctx.sec_decor, OP_DECORATE, &[u_var, DEC_DESCRIPTOR_SET, 0])?;
                emit_inst(ctx.sec_decor, OP_DECORATE, &[u_var, DEC_BINDING, binding])?;
                binding = binding.checked_add(1).ok_or(LowerGpuError::UnsupportedOperation {
                    what: "SPIR-V: binding index overflow",
                })?;
                iface_vars.try_push(u_var).map_err(|r| LowerGpuError::Allocation(r.why))?;

                let fn_var = ctx.alloc_fn_var(s_ty)?;
                *ctx.val_vars.get_mut(p.index()).ok_or(LowerGpuError::ProofMismatch)? = fn_var;
                let c0 = ctx.intern_const(SpvConstKey::U32(0))?;
                let ptr_u_s = ctx.ty_ptr(STORAGE_UNIFORM, s_ty)?;
                let gep = ctx.fresh_id()?;
                emit_inst(ctx.sec_body, OP_ACCESS_CHAIN, &[ptr_u_s, gep, u_var, c0])?;
                let loaded = ctx.fresh_id()?;
                emit_inst(ctx.sec_body, OP_LOAD, &[s_ty, loaded, gep])?;
                emit_inst(ctx.sec_body, OP_STORE, &[fn_var, loaded])?;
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
        let u32_ty = ctx.ty_u32()?;
        let v3_ty = ctx.intern_type(SpvTyKey::Vec { elem: u32_ty, count: 3 })?;
        let ptr_ty = ctx.ty_ptr(STORAGE_INPUT, v3_ty)?;
        let vid = ctx.fresh_id()?;
        emit_inst(ctx.sec_types, OP_VARIABLE, &[ptr_ty, vid, STORAGE_INPUT])?;
        emit_inst(ctx.sec_decor, OP_DECORATE, &[vid, DEC_BUILT_IN, dec])?;
        iface_vars.try_push(vid).map_err(|r| LowerGpuError::Allocation(r.why))?;
        if let Some(slot) = ctx.builtin_vars.get_mut(idx) {
            *slot = vid;
        }
    }

    // 3. Only declare locals covered by this entry point's capability scan.
    for &value in locals.as_slice() {
        let v_idx = value.index();
        if ctx.val_vars.get(v_idx).copied().unwrap_or(0) != 0 {
            continue;
        }
        if let Some(AirGpuTy::Scalar(s)) = module.val_ty(value) {
            let s_ty = ctx.ty_scalar(s)?;
            let fv = ctx.alloc_fn_var(s_ty)?;
            *ctx.val_vars.get_mut(v_idx).ok_or(LowerGpuError::ProofMismatch)? = fv;
        }
    }

    // Optional loop fuel counter in entry block.
    if let Some(fuel) = opts.loop_fuel {
        let u32_ty = ctx.ty_u32()?;
        let fvar = ctx.alloc_fn_var(u32_ty)?;
        let c_fuel = ctx.intern_const(SpvConstKey::U32(fuel))?;
        emit_inst(ctx.sec_body, OP_STORE, &[fvar, c_fuel])?;
        ctx.fuel_var = fvar;
    }

    // 4. Function declaration, EntryPoint, and ExecutionMode LocalSize.
    let void_ty = ctx.ty_void()?;
    let fn_ty = ctx.intern_type(SpvTyKey::FuncVoid { ret: void_ty })?;
    let fn_id = ctx.fresh_id()?;
    emit_inst_str(
        &mut sec_entry,
        OP_ENTRY_POINT,
        &[EXEC_MODEL_GL_COMPUTE, fn_id],
        entry_name,
        iface_vars.as_slice(),
    )?;
    emit_inst(
        &mut sec_exec_mode,
        OP_EXECUTION_MODE,
        &[fn_id, EXEC_MODE_LOCAL_SIZE, x, y, z],
    )?;

    let entry_lbl = ctx.fresh_id()?;

    // 5. Iterative RVSDG region lowering into structured SPIR-V blocks (zero Relooper!).
    let mut stack = LinearGuard::new(CompactVec::<SpvFrame>::new(), |v| v.drop_with(alloc));
    stack.try_push(SpvFrame { region: root, next_node: 0, finish: SpvFinish::FuncRoot })
        .map_err(|r| LowerGpuError::Allocation(r.why))?;

    while let Some(top) = stack.as_mut_slice().last_mut() {
        let rid = top.region;
        let nodes = module.region_nodes(rid);
        if let Some(&nid) = nodes.get(top.next_node) {
            top.next_node += 1;
            let &kind = module.node_kinds().get(nid.index())
                .ok_or(LowerGpuError::ProofMismatch)?;
            let outs = module.node_outputs(nid);
            let out_range =
                module.node_output_ranges().get(nid.index()).copied().ok_or(LowerGpuError::ProofMismatch)?;

            match kind {
                NodeKind::If { cond, inputs, then_region, else_region } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    let cond_ssa = ctx.load_val(cond)?;
                    let then_lbl = ctx.fresh_id()?;
                    let else_lbl = ctx.fresh_id()?;
                    let merge_lbl = ctx.fresh_id()?;

                    emit_inst(ctx.sec_body, OP_SELECTION_MERGE, &[merge_lbl, 0])?;
                    emit_inst(
                        ctx.sec_body,
                        OP_BRANCH_CONDITIONAL,
                        &[cond_ssa, then_lbl, else_lbl],
                    )?;
                    emit_inst(ctx.sec_body, OP_LABEL, &[then_lbl])?;
                    ctx.copy_vals(
                        module.region_params(then_region),
                        module.val_slice(inputs),
                    )?;

                    stack.try_push(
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
                    ).map_err(|r| LowerGpuError::Allocation(r.why))?;
                }

                NodeKind::Switch { scrutinee, inputs, arms, default_region } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    let arm_slice = module.switch_arm_slice(arms);
                    if arm_slice.len() > MAX_SWITCH_ARMS {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_SWITCH_ARMS });
                    }
                    let sc_ssa = ctx.load_val(scrutinee)?;
                    let sc_ty = module
                        .val_ty(scrutinee)
                        .and_then(AirGpuTy::scalar).ok_or(LowerGpuError::ProofMismatch)?;

                    let mut arm_lbls = [0u32; MAX_SWITCH_ARMS];
                    for slot in arm_lbls.iter_mut().take(arm_slice.len()) {
                        *slot = ctx.fresh_id()?;
                    }
                    let default_lbl = ctx.fresh_id()?;
                    let merge_lbl = ctx.fresh_id()?;

                    let mut sw_ops =
                        LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
                    sw_ops.try_reserve(2 + 3 * arm_slice.len()).map_err(LowerGpuError::Allocation)?;
                    sw_ops.push(sc_ssa);
                    sw_ops.push(default_lbl);
                    for (arm, &lbl) in arm_slice.iter().zip(arm_lbls.iter()) {
                        sw_ops.push(u64_low_u32(arm.value));
                        if sc_ty.byte_width() == 8 {
                            sw_ops.push(u64_high_u32(arm.value));
                        }
                        sw_ops.push(lbl);
                    }
                    emit_inst(ctx.sec_body, OP_SELECTION_MERGE, &[merge_lbl, 0])?;
                    let wc = instruction_words(sw_ops.len())?;
                    ctx.sec_body.try_reserve(usize::from(wc)).map_err(LowerGpuError::Allocation)?;
                    ctx.sec_body.push((u32::from(wc) << 16) | u32::from(OP_SWITCH));
                    ctx.sec_body.extend_from_slice(sw_ops.as_slice());

                    if arm_slice.is_empty() {
                        emit_inst(ctx.sec_body, OP_LABEL, &[default_lbl])?;
                        ctx.copy_vals(
                            module.region_params(default_region),
                            module.val_slice(inputs),
                        )?;
                        stack.try_push(
                            SpvFrame {
                                region: default_region,
                                next_node: 0,
                                finish: SpvFinish::SwitchDefault {
                                    merge_lbl,
                                    node_outputs: out_range,
                                },
                            },
                        ).map_err(|r| LowerGpuError::Allocation(r.why))?;
                    } else {
                        let arm = arm_slice.first().ok_or(LowerGpuError::ProofMismatch)?;
                        let label = arm_lbls.first().ok_or(LowerGpuError::ProofMismatch)?;
                        emit_inst(ctx.sec_body, OP_LABEL, &[*label])?;
                        ctx.copy_vals(
                            module.region_params(arm.region),
                            module.val_slice(inputs),
                        )?;
                        stack.try_push(
                            SpvFrame {
                                region: arm.region,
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
                        ).map_err(|r| LowerGpuError::Allocation(r.why))?;
                    }
                }

                NodeKind::For { start, end, step, init_vals, body_region, .. } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    let inits = module.val_slice(init_vals);
                    ctx.copy_vals(outs, inits)?;

                    let bp = module.region_params(body_region);
                    let (&iv_val, carried) = bp.split_first().ok_or(LowerGpuError::ProofMismatch)?;
                    let iv_scalar =
                        module.val_ty(iv_val).and_then(AirGpuTy::scalar).ok_or(LowerGpuError::ProofMismatch)?;
                    let start_ssa = ctx.load_val(start)?;
                    ctx.store_val(iv_val, start_ssa)?;

                    let hdr_lbl = ctx.fresh_id()?;
                    let body_lbl = ctx.fresh_id()?;
                    let cont_lbl = ctx.fresh_id()?;
                    let merge_lbl = ctx.fresh_id()?;

                    emit_inst(ctx.sec_body, OP_BRANCH, &[hdr_lbl])?;
                    emit_inst(ctx.sec_body, OP_LABEL, &[hdr_lbl])?;
                    let cur_iv = ctx.load_val(iv_val)?;
                    let end_ssa = ctx.load_val(end)?;
                    let bool_ty = ctx.ty_bool()?;
                    let cmp_op =
                        if iv_scalar.is_signed_int() { OP_S_LESS_THAN } else { OP_U_LESS_THAN };
                    let cmp = ctx.fresh_id()?;
                    emit_inst(ctx.sec_body, cmp_op, &[bool_ty, cmp, cur_iv, end_ssa])?;
                    emit_inst(ctx.sec_body, OP_LOOP_MERGE, &[merge_lbl, cont_lbl, 0])?;
                    emit_inst(
                        ctx.sec_body,
                        OP_BRANCH_CONDITIONAL,
                        &[cmp, body_lbl, merge_lbl],
                    )?;
                    emit_inst(ctx.sec_body, OP_LABEL, &[body_lbl])?;
                    ctx.emit_fuel_guard(merge_lbl)?;
                    ctx.copy_vals(carried, outs)?;

                    stack.try_push(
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
                    ).map_err(|r| LowerGpuError::Allocation(r.why))?;
                }

                NodeKind::While { init_vals, cond_region, body_region } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    let inits = module.val_slice(init_vals);
                    ctx.copy_vals(outs, inits)?;

                    let hdr_lbl = ctx.fresh_id()?;
                    let cond_lbl = ctx.fresh_id()?;
                    let body_lbl = ctx.fresh_id()?;
                    let cont_lbl = ctx.fresh_id()?;
                    let merge_lbl = ctx.fresh_id()?;

                    emit_inst(ctx.sec_body, OP_BRANCH, &[hdr_lbl])?;
                    emit_inst(ctx.sec_body, OP_LABEL, &[hdr_lbl])?;
                    emit_inst(ctx.sec_body, OP_LOOP_MERGE, &[merge_lbl, cont_lbl, 0])?;
                    emit_inst(ctx.sec_body, OP_BRANCH, &[cond_lbl])?;
                    emit_inst(ctx.sec_body, OP_LABEL, &[cond_lbl])?;
                    ctx.copy_vals(module.region_params(cond_region), outs)?;

                    stack.try_push(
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
                    ).map_err(|r| LowerGpuError::Allocation(r.why))?;
                }

                NodeKind::Tile { body_region, .. } => {
                    if stack.len() >= MAX_REGION_DEPTH {
                        return Err(LowerGpuError::NestingTooDeep { limit: MAX_REGION_DEPTH });
                    }
                    stack.try_push(
                        SpvFrame { region: body_region, next_node: 0, finish: SpvFinish::TileBody },
                    ).map_err(|r| LowerGpuError::Allocation(r.why))?;
                }

                NodeKind::FusedPipeline {
                    source_buf, rhs_buf, len, elem, stages, sink, ..
                } => {
                    ctx.emit_fused_pipeline(
                        source_buf, rhs_buf, len, elem, stages, sink, outs,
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
                    let policy = module.node_policies().get(nid.index())
                        .ok_or(LowerGpuError::ProofMismatch)?;
                    ctx.emit_simple_node(kind, outs, policy.contract_fma)?;
                }
            }
        } else {
            let Some(frame) = stack.pop() else {
                break;
            };
            let results = module.region_results(frame.region);
            match frame.finish {
                SpvFinish::FuncRoot => {
                    emit_inst(ctx.sec_body, OP_RETURN, &[])?;
                    emit_inst(ctx.sec_body, OP_FUNCTION_END, &[])?;
                }
                SpvFinish::IfThen { else_region, else_lbl, merge_lbl, inputs, node_outputs } => {
                    ctx.copy_vals(module.val_slice(node_outputs), results)?;
                    emit_inst(ctx.sec_body, OP_BRANCH, &[merge_lbl])?;
                    emit_inst(ctx.sec_body, OP_LABEL, &[else_lbl])?;
                    ctx.copy_vals(
                        module.region_params(else_region),
                        module.val_slice(inputs),
                    )?;
                    stack.try_push(
                        SpvFrame {
                            region: else_region,
                            next_node: 0,
                            finish: SpvFinish::IfElse { merge_lbl, node_outputs },
                        },
                    ).map_err(|r| LowerGpuError::Allocation(r.why))?;
                }
                SpvFinish::IfElse { merge_lbl, node_outputs }
                | SpvFinish::SwitchDefault { merge_lbl, node_outputs } => {
                    ctx.copy_vals(module.val_slice(node_outputs), results)?;
                    emit_inst(ctx.sec_body, OP_BRANCH, &[merge_lbl])?;
                    emit_inst(ctx.sec_body, OP_LABEL, &[merge_lbl])?;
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
                    ctx.copy_vals(module.val_slice(node_outputs), results)?;
                    emit_inst(ctx.sec_body, OP_BRANCH, &[merge_lbl])?;
                    let arm_slice = module.switch_arm_slice(arms);
                    if let (Some(&arm), Some(&arm_lbl)) =
                        (arm_slice.get(next_arm), arm_lbls.get(next_arm))
                    {
                        emit_inst(ctx.sec_body, OP_LABEL, &[arm_lbl])?;
                        ctx.copy_vals(
                            module.region_params(arm.region),
                            module.val_slice(inputs),
                        )?;
                        stack.try_push(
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
                        ).map_err(|r| LowerGpuError::Allocation(r.why))?;
                    } else {
                        emit_inst(ctx.sec_body, OP_LABEL, &[default_lbl])?;
                        ctx.copy_vals(
                            module.region_params(default_region),
                            module.val_slice(inputs),
                        )?;
                        stack.try_push(
                            SpvFrame {
                                region: default_region,
                                next_node: 0,
                                finish: SpvFinish::SwitchDefault { merge_lbl, node_outputs },
                            },
                        ).map_err(|r| LowerGpuError::Allocation(r.why))?;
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
                    ctx.copy_vals(module.val_slice(node_outputs), results)?;
                    emit_inst(ctx.sec_body, OP_BRANCH, &[cont_lbl])?;
                    emit_inst(ctx.sec_body, OP_LABEL, &[cont_lbl])?;
                    let cur_iv = ctx.load_val(iv_val)?;
                    let step_ssa = ctx.load_val(step_val)?;
                    let iv_ty = ctx.ty_scalar(iv_scalar)?;
                    let next_iv = ctx.fresh_id()?;
                    emit_inst(ctx.sec_body, OP_I_ADD, &[iv_ty, next_iv, cur_iv, step_ssa])?;
                    ctx.store_val(iv_val, next_iv)?;
                    emit_inst(ctx.sec_body, OP_BRANCH, &[hdr_lbl])?;
                    emit_inst(ctx.sec_body, OP_LABEL, &[merge_lbl])?;
                }
                SpvFinish::WhileCond {
                    body_region,
                    hdr_lbl,
                    body_lbl,
                    cont_lbl,
                    merge_lbl,
                    node_outputs,
                } => {
                    let cond_ssa = ctx.load_val(*results.first().ok_or(LowerGpuError::ProofMismatch)?)?;
                    emit_inst(ctx.sec_body, OP_SELECTION_MERGE, &[body_lbl, 0])?;
                    emit_inst(
                        ctx.sec_body,
                        OP_BRANCH_CONDITIONAL,
                        &[cond_ssa, body_lbl, merge_lbl],
                    )?;
                    emit_inst(ctx.sec_body, OP_LABEL, &[body_lbl])?;
                    ctx.emit_fuel_guard(merge_lbl)?;
                    ctx.copy_vals(
                        module.region_params(body_region),
                        module.val_slice(node_outputs),
                    )?;
                    stack.try_push(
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
                    ).map_err(|r| LowerGpuError::Allocation(r.why))?;
                }
                SpvFinish::WhileBody { hdr_lbl, cont_lbl, merge_lbl, node_outputs } => {
                    ctx.copy_vals(module.val_slice(node_outputs), results)?;
                    emit_inst(ctx.sec_body, OP_BRANCH, &[cont_lbl])?;
                    emit_inst(ctx.sec_body, OP_LABEL, &[cont_lbl])?;
                    emit_inst(ctx.sec_body, OP_BRANCH, &[hdr_lbl])?;
                    emit_inst(ctx.sec_body, OP_LABEL, &[merge_lbl])?;
                }
                SpvFinish::TileBody => {}
            }
        }
    }

    // Prepend OpFunction + entry OpLabel before `sec_func_vars` + `sec_body`.
    let mut fn_hdr = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    emit_inst(&mut fn_hdr, OP_FUNCTION, &[void_ty, fn_id, 0, fn_ty])?;
    emit_inst(&mut fn_hdr, OP_LABEL, &[entry_lbl])?;

    // Assemble final word stream in exact SPIR-V 1.6 section order.
    let mut words = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    let bound = ctx.next_id;
    words.try_extend_from_slice(&[SPIRV_MAGIC, SPIRV_VERSION_1_6, BLAZE_GENERATOR_ID, bound, 0])
        .map_err(LowerGpuError::Allocation)?;
    words.try_extend_from_slice(sec_caps.as_slice()).map_err(LowerGpuError::Allocation)?;
    words.try_extend_from_slice(sec_ext_import.as_slice()).map_err(LowerGpuError::Allocation)?;
    emit_inst(&mut words, OP_MEMORY_MODEL, &[0 /* Logical */, 1 /* GLSL450 */])?;
    for section in [
        sec_entry.as_slice(),
        sec_exec_mode.as_slice(),
        ctx.sec_decor.as_slice(),
        ctx.sec_types.as_slice(),
        fn_hdr.as_slice(),
        ctx.sec_func_vars.as_slice(),
        ctx.sec_body.as_slice(),
    ] {
        words.try_extend_from_slice(section).map_err(LowerGpuError::Allocation)?;
    }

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

// Only fixed instruction layouts (at most eight operands) use this path.
// Variable-length switches and string instructions check the 16-bit count first.
fn emit_inst<const N: usize>(
    out: &mut CompactVec<u32>,
    opcode: u16,
    operands: &[u32; N],
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    const { assert!(N <= 8) };
    let wc = usize_to_u32_sat(1 + N);
    out.try_reserve(1 + N).map_err(LowerGpuError::Allocation)?;
    out.push((wc << 16) | u32::from(opcode));
    out.extend_from_slice(operands);
    Ok(())
}

fn instruction_words(operands: usize) -> Result<u16, LowerGpuError> {
    let overflow = LowerGpuError::UnsupportedOperation {
        what: "SPIR-V: instruction exceeds the 16-bit word count",
    };
    let Ok(count) = u16::try_from(operands) else { return Err(overflow) };
    count.checked_add(1).ok_or(overflow)
}

fn emit_inst_str(
    out: &mut CompactVec<u32>,
    opcode: u16,
    prefix: &[u32],
    text: &str,
    suffix: &[u32],
) -> Result<(), LowerGpuError> using alloc: Alloc<'_> {
    let bytes = text.as_bytes();
    // The terminating NUL always occupies the final (possibly padded) word.
    let str_words = bytes.len() / 4 + 1;
    let operands = prefix.len().checked_add(str_words)
        .and_then(|n| n.checked_add(suffix.len()))
        .ok_or(LowerGpuError::UnsupportedOperation {
            what: "SPIR-V: string instruction size overflow",
        })?;
    let wc = instruction_words(operands)?;
    if bytes.contains(&0) {
        return Err(LowerGpuError::UnsupportedOperation {
            what: "SPIR-V: embedded NUL in instruction string",
        });
    }
    out.try_reserve(usize::from(wc)).map_err(LowerGpuError::Allocation)?;
    out.push((u32::from(wc) << 16) | u32::from(opcode));
    out.extend_from_slice(prefix);
    for w in 0..str_words {
        let mut word = 0u32;
        for b in 0..4 {
            let idx = w * 4 + b;
            let byte = bytes.get(idx).copied().unwrap_or(0);
            word |= u32::from(byte) << (b * 8);
        }
        out.push(word);
    }
    out.extend_from_slice(suffix);
    Ok(())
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
        | OP_COMPOSITE_CONSTRUCT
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
pub fn validate_spirv(
    words: &[u32],
) -> Result<SpirvStats, SpirvValidationError> using alloc: Alloc<'_> {
    let &[magic, version, _, bound, reserved, ..] = words else {
        return Err(SpirvValidationError::TooShort { words: words.len() });
    };
    if magic != SPIRV_MAGIC {
        return Err(SpirvValidationError::BadMagic { got: magic });
    }
    let major = (version >> 16) & 0xff;
    let minor = (version >> 8) & 0xff;
    if major != 1 || minor > 6 || (version & 0xff00_00ff) != 0 {
        return Err(SpirvValidationError::BadVersion { got: version });
    }
    if bound == 0 {
        return Err(SpirvValidationError::ZeroBound);
    }
    if bound > MAX_ID_BOUND {
        return Err(SpirvValidationError::ExcessiveBound { bound });
    }
    // Every instruction consumes at least one word. This also bounds the
    // instruction ordinal and the lengths of the per-function compact tables.
    if u32::try_from(words.len()).is_err() {
        return Err(SpirvValidationError::ModuleTooLarge { words: words.len() });
    }
    if reserved != 0 {
        return Err(SpirvValidationError::NonZeroReserved { got: reserved });
    }

    const DEF_NONE: u32 = u32::MAX;
    const DEF_GLOBAL: u32 = u32::MAX - 1;
    const DEF_PARAM: u32 = u32::MAX - 2;

    let bound_len = u32_to_usize(bound);
    let mut def_block = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    let Ok(()) = def_block.try_resize(bound_len, DEF_NONE) else {
        return Err(SpirvValidationError::InsufficientStorage { word_offset: 3 });
    };
    let mut def_order = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    let Ok(()) = def_order.try_resize(bound_len, 0) else {
        return Err(SpirvValidationError::InsufficientStorage { word_offset: 3 });
    };
    let mut label_to_block = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
    let Ok(()) = label_to_block.try_resize(bound_len, DEF_NONE) else {
        return Err(SpirvValidationError::InsufficientStorage { word_offset: 3 });
    };
    // OpSwitch case literals have the selector's width. Propagate it from type to value IDs.
    // Float constants also have literal widths, but cannot select a switch.
    #[derive(Clone, Copy)]
    enum Literal {
        Other,
        IntType(u8),
        FloatType(u8),
        IntValue(u8),
    }
    let mut literals = LinearGuard::new(CompactVec::<Literal>::new(), |v| v.drop_with(alloc));
    let Ok(()) = literals.try_resize(bound_len, Literal::Other) else {
        return Err(SpirvValidationError::InsufficientStorage { word_offset: 3 });
    };

    // Branch operands arrive in block order. Record each block's start so the CFG
    // builder can visit its successors directly on each pass, including empty rows.
    let mut edge_offsets = LinearGuard::new(CompactVec::<usize>::new(), |v| v.drop_with(alloc));
    let mut fn_edges = LinearGuard::new(CompactVec::<(usize, u32)>::new(), |v| v.drop_with(alloc));
    let mut fn_merges = LinearGuard::new(CompactVec::<(usize, u32)>::new(), |v| v.drop_with(alloc));
    let mut fn_uses = LinearGuard::new(
        CompactVec::<(usize, u16, u32, u32, u32)>::new(),
        |v| v.drop_with(alloc),
    );

    let mut string = LinearGuard::new(CompactVec::<u8>::new(), |v| v.drop_with(alloc));
    let mut at = 5usize;
    let mut prev_section = 0u8;
    let mut in_function = false;
    let mut in_block = false;
    let mut cur_block = 0u32;
    let mut pending_merge = PendingMerge::None;
    let mut seen_non_var_in_entry = false;

    let mut inst_ord = 0u32;
    let mut function_start = 0u32;
    let mut function_count = 0usize;
    let mut total_blocks = 0usize;
    let mut selection_merges = 0usize;
    let mut loop_merges = 0usize;

    while let Some(&header) = words.get(at) {
        let wc_u32 = header >> 16;
        let wc = u32_to_usize(wc_u32);
        let opcode = u32_low_u16(header);
        let truncated = SpirvValidationError::TruncatedInstruction {
            word_offset: at,
            word_count: wc_u32,
        };
        let end = at.checked_add(wc).ok_or(truncated)?;
        let inst = words.get(at..end).filter(|slice| !slice.is_empty()).ok_or(truncated)?;
        let storage = SpirvValidationError::InsufficientStorage { word_offset: at };
        let operand = |slot: usize| inst.get(slot).copied().ok_or(truncated);
        let invalid = SpirvValidationError::InvalidOperands { word_offset: at, opcode };
        let (min, max) = match opcode {
            OP_RETURN | OP_KILL | OP_UNREACHABLE | OP_FUNCTION_END => (1, 1),
            OP_LABEL | OP_BRANCH | OP_RETURN_VALUE | OP_TYPE_VOID | OP_TYPE_BOOL
            | OP_CAPABILITY => (2, 2),
            OP_MEMORY_MODEL | OP_SELECTION_MERGE | OP_CONSTANT_TRUE | OP_CONSTANT_FALSE
            | OP_FUNCTION_PARAMETER | OP_TYPE_RUNTIME_ARRAY | OP_TYPE_FLOAT => (3, 3),
            OP_TYPE_INT | OP_TYPE_VECTOR | OP_TYPE_ARRAY | OP_TYPE_POINTER
            | OP_CONTROL_BARRIER => (4, 4),
            OP_FUNCTION => (5, 5),
            OP_VARIABLE => (4, 5),
            OP_BRANCH_CONDITIONAL => (4, 6),
            OP_COMPOSITE_EXTRACT => (5, usize::MAX),
            OP_ACCESS_CHAIN | OP_COMPOSITE_CONSTRUCT | OP_LOOP_MERGE => (4, usize::MAX),
            OP_ATOMIC_I_ADD | OP_ATOMIC_U_MIN => (7, 7),
            OP_ATOMIC_COMPARE_EXCHANGE => (9, 9),
            _ => (1, usize::MAX),
        };
        if wc < min {
            return Err(truncated);
        }
        if wc > max || (opcode == OP_BRANCH_CONDITIONAL && wc == 5) {
            return Err(invalid);
        }
        if matches!(opcode, OP_ENTRY_POINT | OP_EXTENSION | OP_EXT_INST_IMPORT) {
            let start = if opcode == OP_ENTRY_POINT { 3 } else if opcode == OP_EXTENSION { 1 } else { 2 };
            string.clear();
            let mut terminated = false;
            for &word in inst.get(start..).ok_or(truncated)? {
                if terminated {
                    return Err(invalid);
                }
                let bytes = word.to_le_bytes();
                if let Some(n) = bytes.iter().position(|&b| b == 0) {
                    if bytes.iter().skip(n).any(|&b| b != 0) {
                        return Err(invalid);
                    }
                    let Ok(()) = string.try_extend_from_slice(bytes.get(..n).ok_or(truncated)?) else {
                        return Err(storage);
                    };
                    terminated = true;
                    // Only entry points may have interface IDs following the name.
                    if opcode == OP_ENTRY_POINT {
                        break;
                    }
                } else {
                    let Ok(()) = string.try_extend_from_slice(&bytes) else {
                        return Err(storage);
                    };
                }
            }
            if !terminated || core::str::from_utf8(string.as_slice()).is_err() {
                return Err(invalid);
            }
        }
        if matches!(opcode, OP_LOAD | OP_STORE) {
            let base = if opcode == OP_LOAD { 4 } else { 3 };
            let access = inst.get(base..).ok_or(truncated)?;
            if let Some((&mask, args)) = access.split_first() {
                // Logical GLSL450 supports Volatile, Aligned and Nontemporal.
                if mask & !7 != 0 || (mask & 2 == 0 && !args.is_empty())
                    || (mask & 2 != 0 && !matches!(args, [align] if align.is_power_of_two()))
                {
                    return Err(invalid);
                }
            }
        }
        inst_ord += 1;

        if in_function && opcode != OP_VARIABLE && section_rank(opcode, false).is_some() {
            return Err(invalid);
        }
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
            let width = if slot == 2 {
                let rty = operand(1)?;
                if rty == 0 || rty >= bound {
                    return Err(SpirvValidationError::IdOutOfBounds {
                        word_offset: at,
                        opcode,
                        id: rty,
                        bound,
                    });
                }
                let ty = *literals.as_slice().get(u32_to_usize(rty)).ok_or(truncated)?;
                if opcode == OP_CONSTANT {
                    let (Literal::IntType(count) | Literal::FloatType(count)) = ty else {
                        return Err(invalid);
                    };
                    if wc != 3 + usize::from(count) {
                        return Err(invalid);
                    }
                }
                match ty {
                    Literal::IntType(count) => Literal::IntValue(count),
                    Literal::Other | Literal::IntValue(_) | Literal::FloatType(_) => Literal::Other,
                }
            } else if matches!(opcode, OP_TYPE_INT | OP_TYPE_FLOAT) {
                let count = match operand(2)? {
                    8 if opcode == OP_TYPE_INT => 1,
                    16 | 32 => 1,
                    64 => 2,
                    _ => return Err(invalid),
                };
                if opcode == OP_TYPE_INT {
                    if operand(3)? > 1 {
                        return Err(invalid);
                    }
                    Literal::IntType(count)
                } else {
                    Literal::FloatType(count)
                }
            } else {
                Literal::Other
            };
            *literals.as_mut_slice().get_mut(rid_idx).ok_or(truncated)? = width;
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
                let Ok(block) = u32::try_from(edge_offsets.len()) else {
                    return Err(SpirvValidationError::ModuleTooLarge { words: words.len() });
                };
                cur_block = block;
                let Ok(()) = edge_offsets.try_push(fn_edges.len()) else {
                    return Err(storage);
                };
                total_blocks += 1;
                in_block = true;
                pending_merge = PendingMerge::None;
                if let Some(s) = label_to_block.as_mut_slice().get_mut(rid_idx) {
                    *s = cur_block;
                }
                *def_order.as_mut_slice().get_mut(rid_idx).ok_or(truncated)? = inst_ord;
                if let Some(s) = def_block.as_mut_slice().get_mut(rid_idx) {
                    *s = DEF_GLOBAL;
                }
            } else if opcode == OP_FUNCTION_PARAMETER {
                // section_rank rejects parameters outside a function. A parameter
                // dominates every block in its own function, including dead blocks.
                if !edge_offsets.is_empty() {
                    return Err(SpirvValidationError::LateFunctionParameter {
                        word_offset: at,
                        id: rid,
                    });
                }
                *def_block.as_mut_slice().get_mut(rid_idx).ok_or(truncated)? = DEF_PARAM;
                *def_order.as_mut_slice().get_mut(rid_idx).ok_or(truncated)? = inst_ord;
            } else if in_function && opcode != OP_FUNCTION {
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
                function_start = inst_ord;
                in_block = false;
                edge_offsets.clear();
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
                        || def_order.as_slice().get(u32_to_usize(tid)).copied().unwrap_or(0) < function_start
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
                if !edge_offsets.is_empty() {
                    let block_count = edge_offsets.len();
                    let Ok(()) = edge_offsets.try_push(fn_edges.len()) else {
                        return Err(storage);
                    };
                    let offsets = edge_offsets.as_slice();
                    let edges = fn_edges.as_mut_slice();
                    let l2b = label_to_block.as_slice();
                    // Resolve every forward edge before building the CFG. A missing target
                    // must not silently drop an edge or bind to a previous function's label.
                    for (off, target) in edges.iter_mut() {
                        let idx = u32_to_usize(*target);
                        let block = l2b.get(idx).copied().unwrap_or(DEF_NONE);
                        if block == 0 || block == DEF_NONE
                            || def_order.as_slice().get(idx).copied().unwrap_or(0) < function_start
                        {
                            return Err(SpirvValidationError::MissingBlockLabel {
                                word_offset: *off,
                                opcode: u32_low_u16(*words.get(*off).ok_or(truncated)?),
                            });
                        }
                        *target = block;
                    }
                    let mut bad_row = false;
                    let cfg = blaze_lir::cfg::CfgAnalysis::build_from_edges(
                        block_count,
                        0,
                        |b, emit| {
                            let i = u32_to_usize(b);
                            let row = offsets.get(i..).and_then(|pair| match pair {
                                [start, end, ..] => edges.get(*start..*end),
                                [] | [_] => None,
                            });
                            if let Some(successors) = row {
                                for &(_, block) in successors {
                                    emit(block);
                                }
                            } else {
                                bad_row = true;
                            }
                        },
                        alloc,
                    );
                    if bad_row {
                        return Err(SpirvValidationError::MissingBlockLabel { word_offset: at, opcode });
                    }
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
                        // Branch targets are checked separately. A label cannot
                        // supply a value, even if it belongs to an earlier function.
                        if db == DEF_NONE || l2b.get(use_idx).copied() != Some(DEF_NONE) {
                            return Err(SpirvValidationError::DominanceViolation {
                                word_offset: off,
                                opcode: u_op,
                                use_id,
                                use_block: use_blk,
                                def_block: DEF_NONE,
                            });
                        }
                        if db != DEF_GLOBAL {
                            let order = def_order.as_slice().get(use_idx).copied().unwrap_or(0);
                            let ok = order >= function_start && if db == DEF_PARAM || db == use_blk {
                                order < use_ord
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
                let Ok(()) = fn_merges.try_push((at, operand(1)?)) else {
                    return Err(storage);
                };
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
                let Ok(()) = fn_merges.try_push((at, operand(1)?)) else {
                    return Err(storage);
                };
                let Ok(()) = fn_merges.try_push((at, operand(2)?)) else {
                    return Err(storage);
                };
            }
            OP_BRANCH => {
                if wc < 2 {
                    return Err(SpirvValidationError::TruncatedInstruction {
                        word_offset: at,
                        word_count: wc_u32,
                    });
                }
                let Ok(()) = fn_edges.try_push((at, operand(1)?)) else {
                    return Err(storage);
                };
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
                let Ok(()) = fn_uses.try_push((at, opcode, operand(1)?, cur_block, inst_ord)) else {
                    return Err(storage);
                };
                let Ok(()) = fn_edges.try_push((at, operand(2)?)) else {
                    return Err(storage);
                };
                let Ok(()) = fn_edges.try_push((at, operand(3)?)) else {
                    return Err(storage);
                };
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
                let Ok(()) = fn_uses.try_push((at, opcode, operand(1)?, cur_block, inst_ord)) else {
                    return Err(storage);
                };
                let Ok(()) = fn_edges.try_push((at, operand(2)?)) else {
                    return Err(storage);
                };
                let Some(&Literal::IntValue(count)) = literals.as_slice().get(u32_to_usize(operand(1)?)) else {
                    return Err(invalid);
                };
                let case_words = 1 + usize::from(count);
                if (wc - 3) % case_words != 0 {
                    return Err(SpirvValidationError::TruncatedInstruction {
                        word_offset: at,
                        word_count: wc_u32,
                    });
                }
                for case in inst.get(3..).ok_or(truncated)?.chunks_exact(case_words) {
                    let Ok(()) = fn_edges.try_push((at, *case.last().ok_or(truncated)?)) else {
                        return Err(storage);
                    };
                }
                in_block = false;
                pending_merge = PendingMerge::None;
            }
            _ if is_spv_terminator(opcode) => {
                if opcode == OP_RETURN_VALUE {
                    let Ok(()) = fn_uses.try_push((at, opcode, operand(1)?, cur_block, inst_ord)) else {
                        return Err(storage);
                    };
                }
                in_block = false;
                pending_merge = PendingMerge::None;
            }
            _ => {
                if in_block {
                    let ids = match opcode {
                        OP_VARIABLE if wc > 4 => Some(4..5),
                        OP_LOAD | OP_COMPOSITE_EXTRACT => Some(3..4),
                        OP_STORE => Some(1..3),
                        OP_ACCESS_CHAIN | OP_COMPOSITE_CONSTRUCT => Some(3..wc),
                        OP_EXT_INST => {
                            let Ok(()) = fn_uses.try_push((at, opcode, operand(3)?, cur_block, inst_ord)) else {
                                return Err(storage);
                            };
                            Some(5..wc)
                        }
                        OP_CONTROL_BARRIER => Some(1..4),
                        OP_ATOMIC_I_ADD | OP_ATOMIC_U_MIN => Some(3..7),
                        OP_ATOMIC_COMPARE_EXCHANGE => Some(3..9),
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
                        | OP_F_ORD_GREATER_THAN_EQUAL => Some(3..5),
                        OP_SELECT => Some(3..6),
                        OP_S_NEGATE | OP_F_NEGATE | OP_NOT | OP_LOGICAL_NOT | OP_BITCAST
                        | OP_U_CONVERT | OP_S_CONVERT | OP_F_CONVERT | OP_CONVERT_F_TO_S
                        | OP_CONVERT_F_TO_U | OP_CONVERT_S_TO_F | OP_CONVERT_U_TO_F => Some(3..4),
                        _ => None,
                    };
                    if let Some(range) = ids {
                        for &id in inst.get(range).ok_or(truncated)? {
                            let Ok(()) = fn_uses.try_push((at, opcode, id, cur_block, inst_ord)) else {
                                return Err(storage);
                            };
                        }
                    }
                    pending_merge = PendingMerge::None;
                }
            }
        }

        at = end;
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gpu::{EffectMask, NumericPolicy, RegionKind, SwitchArm, Uniformity};
    use crate::verify_module;
    use blaze_own::{Erased, testing::{Counting, TestHeap}};

    #[test]
    fn reject_malformed_strings_constants_and_memory_operands() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut words = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
            words.extend_from_slice(&[SPIRV_MAGIC, SPIRV_VERSION_1_6, 0, 9, 0]);
            emit_inst_str(&mut words, OP_EXTENSION, &[], "abcé", &[]).unwrap();
            assert!(validate_spirv(words.as_slice()).is_ok());
            for malformed in [0x0000_00c3, 0x0061_0062, 0x6161_6161] {
                words.truncate(5);
                emit_inst(&mut words, OP_EXTENSION, &[malformed]).expect("encode test instruction");
                assert!(matches!(
                    validate_spirv(words.as_slice()),
                    Err(SpirvValidationError::InvalidOperands { opcode: OP_EXTENSION, .. })
                ));
            }
            words.truncate(5);
            emit_inst(&mut words, OP_TYPE_INT, &[1, 32, 2]).expect("encode test instruction");
            assert!(matches!(
                validate_spirv(words.as_slice()),
                Err(SpirvValidationError::InvalidOperands { opcode: OP_TYPE_INT, .. })
            ));
            words.truncate(5);
            emit_inst(&mut words, OP_TYPE_FLOAT, &[1, 64]).expect("encode test instruction");
            emit_inst(&mut words, OP_CONSTANT, &[1, 2, 0]).expect("encode test instruction");
            assert!(matches!(
                validate_spirv(words.as_slice()),
                Err(SpirvValidationError::InvalidOperands { opcode: OP_CONSTANT, .. })
            ));
            words.truncate(8);
            emit_inst(&mut words, OP_CONSTANT, &[1, 2, 0, 0]).expect("encode test instruction");
            emit_inst(&mut words, OP_TYPE_VOID, &[3]).expect("encode test instruction");
            emit_inst(&mut words, OP_TYPE_FUNCTION, &[4, 3]).expect("encode test instruction");
            emit_inst(&mut words, OP_FUNCTION, &[3, 5, 0, 4]).expect("encode test instruction");
            emit_inst(&mut words, OP_LABEL, &[6]).expect("encode test instruction");
            emit_inst(&mut words, OP_SELECTION_MERGE, &[7, 0]).expect("encode test instruction");
            emit_inst(&mut words, OP_SWITCH, &[2, 7]).expect("encode test instruction");
            assert!(matches!(
                validate_spirv(words.as_slice()),
                Err(SpirvValidationError::InvalidOperands { opcode: OP_SWITCH, .. })
            ));
            words.truncate(5);
            emit_inst(&mut words, OP_TYPE_INT, &[1, 32, 0]).expect("encode test instruction");
            emit_inst(&mut words, OP_CONSTANT, &[1, 8, 0]).expect("encode test instruction");
            emit_inst(&mut words, OP_TYPE_POINTER, &[2, STORAGE_FUNCTION, 1]).expect("encode test instruction");
            emit_inst(&mut words, OP_TYPE_VOID, &[3]).expect("encode test instruction");
            emit_inst(&mut words, OP_TYPE_FUNCTION, &[4, 3]).expect("encode test instruction");
            emit_inst(&mut words, OP_FUNCTION, &[3, 5, 0, 4]).expect("encode test instruction");
            emit_inst(&mut words, OP_LABEL, &[6]).expect("encode test instruction");
            emit_inst(&mut words, OP_VARIABLE, &[2, 7, STORAGE_FUNCTION]).expect("encode test instruction");
            emit_inst(&mut words, OP_STORE, &[7, 8, 2, 3]).expect("encode test instruction");
            assert!(matches!(
                validate_spirv(words.as_slice()),
                Err(SpirvValidationError::InvalidOperands { opcode: OP_STORE, .. })
            ));
        }
        counting.assert_empty();
    }

    #[test]
    fn reject_truncated_integer_type_and_label_initializer() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut words = LinearGuard::new(CompactVec::<u32>::new(), |v| v.drop_with(alloc));
            words.extend_from_slice(&[SPIRV_MAGIC, SPIRV_VERSION_1_6, 0, 8, 0]);
            emit_inst(&mut words, OP_TYPE_INT, &[1, 32]).expect("encode test instruction");
            assert!(matches!(
                validate_spirv(words.as_slice()),
                Err(SpirvValidationError::TruncatedInstruction { word_offset: 5, .. })
            ));
            words.truncate(5);
            emit_inst(&mut words, OP_TYPE_INT, &[1, 32, 0]).expect("encode test instruction");
            emit_inst(&mut words, OP_TYPE_POINTER, &[2, STORAGE_FUNCTION, 1]).expect("encode test instruction");
            emit_inst(&mut words, OP_TYPE_VOID, &[3]).expect("encode test instruction");
            emit_inst(&mut words, OP_TYPE_FUNCTION, &[4, 3]).expect("encode test instruction");
            emit_inst(&mut words, OP_FUNCTION, &[3, 5, 0, 4]).expect("encode test instruction");
            emit_inst(&mut words, OP_LABEL, &[6]).expect("encode test instruction");
            emit_inst(&mut words, OP_VARIABLE, &[2, 7, STORAGE_FUNCTION, 6]).expect("encode test instruction");
            emit_inst(&mut words, OP_RETURN, &[]).expect("encode test instruction");
            emit_inst(&mut words, OP_FUNCTION_END, &[]).expect("encode test instruction");
            assert!(matches!(
                validate_spirv(words.as_slice()),
                Err(SpirvValidationError::DominanceViolation { use_id: 6, .. })
            ));
        }
        counting.assert_empty();
    }

    #[test]
    fn float_integer_conversions_guard_the_source_before_truncation() {
        use crate::lower_gpu::{emit_msl, emit_wgsl};
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            for src in [ScalarTy::F32, ScalarTy::F64] {
                for dst in [ScalarTy::I32, ScalarTy::U32, ScalarTy::I64, ScalarTy::U64] {
                    let mut m = AirGpuModule::new();
                    let u = Uniformity::Uniform;
                    let pure = EffectMask::PURE;
                    let root = m.create_region(RegionKind::FuncRoot, &[(AirGpuTy::Scalar(src), u, pure)]);
                    let arg = m.region_params(root)[0];
                    let cast = m.push_node(
                        NodeKind::Unary { op: UnaryOp::Cast(dst), arg },
                        pure, u, NumericPolicy::STRICT, &[(AirGpuTy::Scalar(dst), u, pure)],
                    );
                    m.seal_region(root, &[cast], &[]);
                    m.push_func("guarded_cast", root, true, [1, 1, 1]);
                    let verified = verify_module(&m).expect("verify cast");
                    let spv = emit_spirv(&m, &verified, 0, GpuEmitOpts::new()).expect("SPIR-V cast");
                    let words = spv.as_words();
                    validate_spirv(words).expect("validate guarded conversion");
                    let mut at = 5;
                    let mut selected = 0;
                    let mut converted = false;
                    while at < words.len() {
                        let len = u32_to_usize(words[at] >> 16);
                        let inst = &words[at..at + len];
                        let op = u32_low_u16(inst[0]);
                        if op == OP_SELECT {
                            selected = inst[2];
                        } else if op == OP_CONVERT_F_TO_S || op == OP_CONVERT_F_TO_U {
                            assert_eq!(op == OP_CONVERT_F_TO_S, dst.is_signed_int());
                            assert_ne!(selected, 0);
                            assert_eq!(inst[3], selected);
                            converted = true;
                        }
                        at += len;
                    }
                    assert!(converted);
                    spv.free();
                    if src == ScalarTy::F32 {
                        let metal = emit_msl(&m, &verified, 0, GpuEmitOpts::new()).expect("MSL cast");
                        assert!(metal.as_str().contains("0x7f800000u ? "));
                        assert!(metal.as_str().contains(") >= "));
                        metal.free();
                        if dst.bit_width() == 32 {
                            let wgsl = emit_wgsl(&m, &verified, 0, GpuEmitOpts::new()).expect("WGSL cast");
                            assert!(wgsl.as_str().contains("select(f32("));
                            assert!(wgsl.as_str().contains("0x7f800000u"));
                            wgsl.free();
                        }
                    }
                    m.free();
                }
            }
        }
        counting.assert_empty();
    }

    #[test]
    fn float_extrema_distinguish_binary_and_reduction_nan_rules() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            for (op, reduce_op, ext, cmp) in [
                (BinaryOp::Min, MonoidOp::Min, 79, OP_F_ORD_LESS_THAN),
                (BinaryOp::Max, MonoidOp::Max, 80, OP_F_ORD_GREATER_THAN),
            ] {
                let mut m = AirGpuModule::new();
                let u = Uniformity::Uniform;
                let pure = EffectMask::PURE;
                let read = EffectMask::READ_MEM;
                let elem = ScalarTy::F32;
                let port = (AirGpuTy::F32, u, pure);
                let buf = AirGpuTy::Ptr { elem, space: AddrSpace::Global };
                let root = m.create_region(RegionKind::FuncRoot, &[
                    port, port, (buf, u, pure), (AirGpuTy::State, u, pure),
                ]);
                let lhs = m.region_params(root)[0];
                let rhs = m.region_params(root)[1];
                let source_buf = m.region_params(root)[2];
                let state = m.region_params(root)[3];
                let mul = m.push_node(
                    NodeKind::Binary { op: BinaryOp::Mul, lhs, rhs },
                    pure, u, NumericPolicy::STRICT, &[port],
                );
                let product = m.node_outputs(mul)[0];
                let binary = m.push_node(
                    NodeKind::Binary { op, lhs: product, rhs },
                    pure, u, NumericPolicy::STRICT, &[port],
                );
                let init = m.node_outputs(binary)[0];
                let pipeline = m.push_node(
                    NodeKind::FusedPipeline {
                        source_buf, rhs_buf: None, len: 2, elem, state, stages: RangeU32::EMPTY,
                        sink: FusedSink::Reduce { op: reduce_op, init },
                    },
                    read, u, NumericPolicy::STRICT, &[port, (AirGpuTy::State, u, read)],
                );
                m.seal_region(root, &[mul, binary, pipeline], &[m.node_outputs(pipeline)[1]]);
                m.push_func("extrema", root, true, [1, 1, 1]);
                let verified = verify_module(&m).expect("verify extrema kernel");
                let spv = emit_spirv(&m, &verified, 0, GpuEmitOpts::new()).expect("emit extrema");
                let words = spv.as_words();
                validate_spirv(words).expect("validate extrema");
                let mut at = 5;
                let mut strict = 0;
                let mut seen = [false; 4];
                let mut operands = [0, 0];
                let mut predicates = [0, 0];
                let mut keep = 0;
                while at < words.len() {
                    let len = u32_to_usize(words[at] >> 16);
                    let inst = &words[at..at + len];
                    match u32_low_u16(inst[0]) {
                        OP_DECORATE if inst[2] == 42 => strict = inst[1],
                        OP_F_MUL => seen[0] = strict == inst[2],
                        OP_EXT_INST => seen[1] = inst[4] == ext,
                        opcode if opcode == cmp => {
                            predicates[0] = inst[2];
                            operands = [inst[3], inst[4]];
                        }
                        OP_F_UNORD_NOT_EQUAL => {
                            predicates[1] = inst[2];
                            assert_eq!(&inst[3..], &[operands[0], operands[0]]);
                        }
                        OP_LOGICAL_OR => {
                            seen[2] = inst[3..] == predicates;
                            keep = inst[2];
                        }
                        OP_SELECT => seen[3] = inst[3] == keep && inst[4..] == operands,
                        _ => {}
                    }
                    at += len;
                }
                assert_eq!(seen, [true; 4]);
                spv.free();
                m.free();
            }
        }
        counting.assert_empty();
    }

    #[test]
    fn reject_glsl_transcendentals_without_double_precision_overloads() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            for i in 0..5 {
                let mut m = AirGpuModule::new();
                let port = (AirGpuTy::F64, Uniformity::Uniform, EffectMask::PURE);
                let root = m.create_region(RegionKind::FuncRoot, &[port]);
                let arg = m.region_params(root)[0];
                let kind = [
                    NodeKind::Unary { op: UnaryOp::Exp, arg },
                    NodeKind::Unary { op: UnaryOp::Sin, arg },
                    NodeKind::Unary { op: UnaryOp::Cos, arg },
                    NodeKind::Binary { op: BinaryOp::Atan2, lhs: arg, rhs: arg },
                    NodeKind::Binary { op: BinaryOp::Pow, lhs: arg, rhs: arg },
                ][i];
                let node = m.push_node(
                    kind, EffectMask::PURE, Uniformity::Uniform, NumericPolicy::STRICT, &[port],
                );
                m.seal_region(root, &[node], &[]);
                m.push_func("unsupported", root, true, [1, 1, 1]);
                let verified = verify_module(&m).expect("verify f64 input");
                match emit_spirv(&m, &verified, 0, GpuEmitOpts::new()) {
                    Err(e) => assert!(matches!(e, LowerGpuError::UnsupportedOperation { .. })),
                    Ok(unexpected) => {
                        unexpected.free();
                        panic!("emitted an invalid f64 instruction");
                    }
                }
                m.free();
            }
        }
        counting.assert_empty();
    }

    #[test]
    fn wide_switch_preserves_selector_and_case_bits() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            for (src, dst, extension) in [
                (AirGpuTy::I32, ScalarTy::U64, OP_S_CONVERT),
                (AirGpuTy::U32, ScalarTy::I64, OP_U_CONVERT),
            ] {
                let mut m = AirGpuModule::new();
                let uniform = Uniformity::Uniform;
                let pure = EffectMask::PURE;
                let ptr = AirGpuTy::Ptr { space: AddrSpace::Constant, elem: ScalarTy::U32 };
                let ports = [(ptr, uniform, pure), (AirGpuTy::State, uniform, pure)];
                let root = m.create_region(
                    RegionKind::FuncRoot, &[(src, uniform, pure), ports[0], ports[1]],
                );
                let arg = m.region_params(root)[0];
                let cast = m.push_node(
                    NodeKind::Unary { op: UnaryOp::Cast(dst), arg },
                    pure, uniform, NumericPolicy::STRICT,
                    &[(AirGpuTy::Scalar(dst), uniform, pure)],
                );
                let scrutinee = m.node_outputs(cast)[0];
                let region = m.create_region(RegionKind::SwitchArm, &ports);
                let default_region = m.create_region(RegionKind::SwitchArm, &ports);
                let buf = m.region_params(region)[0];
                let state = m.region_params(region)[1];
                let read = EffectMask::READ_MEM;
                let load = m.push_node(
                    NodeKind::Load { buf, idx: arg, state },
                    read, uniform, NumericPolicy::STRICT,
                    &[(AirGpuTy::U32, uniform, pure), (AirGpuTy::State, uniform, read)],
                );
                m.seal_region(region, &[load], &[m.node_outputs(load)[1]]);
                m.seal_region(default_region, &[], &[m.region_params(default_region)[1]]);
                let arms = m.push_switch_arms(&[SwitchArm { value: 0xffff_ffff_8000_0001, region }]);
                let inputs = m.push_val_list(&[m.region_params(root)[1], m.region_params(root)[2]]);
                let switch = m.push_node(
                    NodeKind::Switch { scrutinee, inputs, arms, default_region },
                    read, uniform, NumericPolicy::STRICT, &[(AirGpuTy::State, uniform, read)],
                );
                m.seal_region(root, &[cast, switch], &[m.node_outputs(switch)[0]]);
                m.push_func("wide", root, true, [1, 1, 1]);
                let verified = verify_module(&m).unwrap_or_else(|e| panic!("{}", e.describe()));
                let mut spv = emit_spirv(&m, &verified, 0, GpuEmitOpts::new())
                    .unwrap_or_else(|e| panic!("{}", e.describe()));
                let words = spv.as_words();
                validate_spirv(words).unwrap_or_else(|e| panic!("{}", e.describe()));
                let mut at = 5;
                let mut extended = 0;
                let mut saw_bitcast = false;
                let mut switch_at = None;
                let mut read_only = 0;
                let mut saw_access = false;
                while at < words.len() {
                    let len = u32_to_usize(words[at] >> 16);
                    let inst = &words[at..at + len];
                    match u32_low_u16(inst[0]) {
                        OP_DECORATE if inst[2] == 24 => read_only = inst[1],
                        OP_ACCESS_CHAIN if switch_at.is_some() => {
                            assert!(read_only != 0);
                            assert_eq!(inst[3], read_only);
                            saw_access = true;
                        }
                        OP_S_CONVERT | OP_U_CONVERT => {
                            assert_eq!(u32_low_u16(inst[0]), extension);
                            extended = inst[2];
                        }
                        OP_BITCAST => {
                            assert_ne!(extended, 0);
                            assert_eq!(inst[3], extended);
                            saw_bitcast = true;
                        }
                        OP_SWITCH => {
                            assert_eq!(len, 6);
                            assert_eq!(&inst[3..5], &[0x8000_0001, u32::MAX]);
                            switch_at = Some(at);
                        }
                        _ => {}
                    }
                    at += len;
                }
                assert!(saw_bitcast && saw_access);
                let switch = switch_at.expect("missing OpSwitch");
                spv.words.as_mut_slice()[switch + 5] = 0;
                assert!(matches!(
                    validate_spirv(spv.as_words()),
                    Err(SpirvValidationError::MissingBlockLabel { word_offset, opcode: OP_SWITCH })
                        if word_offset == switch
                ));
                spv.free();
                m.free();
            }
        }
        counting.assert_empty();
    }

    #[test]
    fn barrier_fences_both_memory_classes_and_ignores_unrelated_interfaces() {
        let counting = Counting::new(TestHeap);
        let erased = Erased::new(&counting);
        with alloc = erased.handle() {
            let mut m = AirGpuModule::new();
            let uniform = Uniformity::Uniform;
            let root = m.create_region(
                RegionKind::FuncRoot, &[(AirGpuTy::State, uniform, EffectMask::PURE)],
            );
            let state = m.region_params(root)[0];
            let barrier = m.push_node(
                NodeKind::Barrier { state, scope: BarrierScope::Subgroup },
                EffectMask::BARRIER, uniform, NumericPolicy::STRICT,
                &[(AirGpuTy::State, uniform, EffectMask::BARRIER)],
            );
            m.seal_region(root, &[barrier], &[m.node_outputs(barrier)[0]]);
            m.push_func("sync", root, true, [32, 1, 1]);
            for ty in [
                AirGpuTy::Scalar(ScalarTy::F64),
                AirGpuTy::BOOL,
                AirGpuTy::Ptr { space: AddrSpace::Uniform, elem: ScalarTy::U32 },
                AirGpuTy::Ptr { space: AddrSpace::Shared, elem: ScalarTy::U32 },
            ] {
                let other = m.create_region(RegionKind::FuncRoot, &[(ty, uniform, EffectMask::PURE)]);
                m.seal_region(other, &[], &[]);
                m.push_func("other", other, true, [1, 1, 1]);
            }
            let verified = verify_module(&m).unwrap_or_else(|e| panic!("{}", e.describe()));
            let spv = emit_spirv(&m, &verified, 0, GpuEmitOpts::new())
                .unwrap_or_else(|e| panic!("{}", e.describe()));
            let words = spv.as_words();
            let mut at = 5;
            let mut semantics = 0;
            let mut subgroup = 0;
            let mut saw_barrier = false;
            while at < words.len() {
                let len = u32_to_usize(words[at] >> 16);
                let inst = &words[at..at + len];
                match u32_low_u16(inst[0]) {
                    OP_TYPE_FLOAT => panic!("unrelated float type leaked into entry point"),
                    OP_CONSTANT if inst[3] == 0x148 => semantics = inst[2],
                    OP_CONSTANT if inst[3] == 3 => subgroup = inst[2],
                    OP_CONTROL_BARRIER => {
                        assert!(subgroup != 0 && semantics != 0);
                        assert_eq!(&inst[1..], &[subgroup, subgroup, semantics]);
                        saw_barrier = true;
                    }
                    _ => {}
                }
                at += len;
            }
            assert!(saw_barrier);
            spv.free();
            for index in [2, 3, 4] {
                match emit_spirv(&m, &verified, index, GpuEmitOpts::new()) {
                    Err(e) => assert!(matches!(e, LowerGpuError::UnsupportedOperation { .. })),
                    Ok(unexpected) => {
                        unexpected.free();
                        panic!("accepted unsupported interface");
                    }
                }
            }
            m.free();
        }
        counting.assert_empty();
    }
}
