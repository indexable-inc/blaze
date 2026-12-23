//! Joint AArch64 Machine-Op Equality Saturation + Meet-in-the-Middle Bitvector Superoptimizer
//! with Persistent BLAKE3 Cache (`blaze_lir::simplify::mach_egraph`).
//!
//! Solves the classical compiler phase-ordering gap between algebraic simplification and AArch64
//! instruction selection by saturating pure scalar integer, comparison, and conditional-select
//! DAGs directly under an explicit **Apple M5 Max execution-port & macro-op fusion cost model**
//! ([`AppleM5PortModel`]):
//!
//! - Models Apple M4/M5 hardware reality: 10-wide decode, 6 ALU pipes, 4 NEON/FP pipes, 3 LD/ST
//!   pipes, zero-cycle `mov`/`fmov` renaming, single-cycle fused `bic`/`orn`/`eon`, shifted and
//!   rotated ALU (`add/sub/and/orr/eor` + `lsl`/`lsr`/`asr`/`ror`), `extr`/`ror`, `ubfx`/`bfxil`,
//!   `csinc`/`csinv`/`csneg`, CSSC `smin`/`smax`/`umin`/`umax`, `madd`/`msub`, and macro-op
//!   branch fusion (`cmp+b.cc`, `adds+b.cc`, `and+cbz`).
//! - Performs bounded multi-round e-graph saturation with fused child-pattern extraction
//!   (explicit iterative worklists; zero recursion).
//! - For compact multi-op pure integer sub-DAGs (`<= 6` ops, `<= 3` inputs, `i32`/`i64`),
//!   hashes the canonical DAG and cost bound with BLAKE3, queries a persistent content-addressable
//!   [`SuperoptCache`], and on cache miss runs a bounded cost-ordered + meet-in-the-middle
//!   enumerative bitvector synthesizer verified against a 64-vector edge-case + SplitMix64
//!   bitvector oracle. Both fresh and cached programs require exact carry-automaton proofs.
//! - Serializes and deserializes [`SuperoptCache`] with `BSO1` framing, BLAKE3 integrity seal,
//!   and zero-trust bounds checking (Rule 26 round-trip).
//!
//! Pure sans-IO, `#![no_std]`, `#![forbid(unsafe_code)]`, deterministic (Rule 25), bounded
//! (Rule 18), explicit allocation only.

use core::alloc::Allocator;
use core::fmt;

use blaze_hash::{BuildKeyHasher, FixedState, Map, MapOpts};
use blaze_ids::Hasher as Blake3Hasher;
use blaze_own::{Alloc, AllocFailure, cap::Vec};

use super::{
    scratch_filled, scratch_vec,
    SimplifyError,
    dce::{NONE, apply_source_fixups, copy_with_source_fixups, dead},
    at, idx_or_zero as to_idx, set_at, to_u32, trunc_u32,
};
use crate::{
    GuardedVec,
    Block, Flags, Func, IntCond, Op, Ty, View,
    arith::{binary, compare, iconst_value, sext, unary, wide_value},
    verify,
};

/// Version 1 could persist budget exhaustion as a negative result.
const DAG_HASH_DOMAIN: &str = "blaze v2 mach superopt dag 2";
/// Domain separator for persistent [`SuperoptCache`] integrity seals.
const CACHE_SEAL_DOMAIN: &str = "blaze v2 mach superopt cache 1";
/// Wire format magic bytes for [`SuperoptCache`].
const CACHE_MAGIC: [u8; 4] = *b"BSO1";
/// Current wire format version for [`SuperoptCache`].
const CACHE_VERSION: u32 = 1;
/// Hard cap on entries accepted by [`SuperoptCache::decode_bytes`] (zero-trust bound).
const MAX_CACHE_ENTRIES: usize = 65_536;
/// Maximum ops in a sub-DAG submitted to the bounded enumerative bitvector synthesizer.
const MAX_DAG_OPS: usize = 6;
/// Maximum distinct external inputs in a sub-DAG submitted to the synthesizer.
const MAX_DAG_INPUTS: usize = 3;
/// Maximum instruction length of a synthesized replacement program.
pub const MAX_SYNTH_LEN: usize = 3;
/// Maximum number of 1-op intermediate states held in the meet-in-the-middle table.
const MAX_MITM_STATES: usize = 64;
/// Number of deterministic full-width verification vectors in the bitvector oracle.
const ORACLE_VECTORS: usize = 64;
/// Sentinel infinite cost for Bellman-Ford extraction (small enough that additions never overflow).
const INF_COST: u32 = u32::MAX / 4;

type EId = u32;

// The closed vocabulary shared by the machine cost model and rewrites.
#[derive(Clone, Copy)]
enum MachineOp {
    Icmp, Add, Sub, And, Iconst, IconstWide, Mul, Neg, Udiv,
    Sdiv, Urem, Srem, Or, Xor, Not, Shl, Lshr, Ashr,
    Rotl, Rotr, Umulhi, Smulhi, Umin, Umax, Smin, Smax, Clz,
    Ctz, Popcnt, Bswap, Bitrev, Select, Zext,
    Other,
}

#[inline]
const fn machine_op(op: Op) -> MachineOp {
    match op {
        Op::Icmp => MachineOp::Icmp,
        Op::Add => MachineOp::Add,
        Op::Sub => MachineOp::Sub,
        Op::And => MachineOp::And,
        Op::Iconst => MachineOp::Iconst,
        Op::IconstWide => MachineOp::IconstWide,
        Op::Mul => MachineOp::Mul,
        Op::Neg => MachineOp::Neg,
        Op::Udiv => MachineOp::Udiv,
        Op::Sdiv => MachineOp::Sdiv,
        Op::Urem => MachineOp::Urem,
        Op::Srem => MachineOp::Srem,
        Op::Or => MachineOp::Or,
        Op::Xor => MachineOp::Xor,
        Op::Not => MachineOp::Not,
        Op::Shl => MachineOp::Shl,
        Op::Lshr => MachineOp::Lshr,
        Op::Ashr => MachineOp::Ashr,
        Op::Rotl => MachineOp::Rotl,
        Op::Rotr => MachineOp::Rotr,
        Op::Umulhi => MachineOp::Umulhi,
        Op::Smulhi => MachineOp::Smulhi,
        Op::Umin => MachineOp::Umin,
        Op::Umax => MachineOp::Umax,
        Op::Smin => MachineOp::Smin,
        Op::Smax => MachineOp::Smax,
        Op::Clz => MachineOp::Clz,
        Op::Ctz => MachineOp::Ctz,
        Op::Popcnt => MachineOp::Popcnt,
        Op::Bswap => MachineOp::Bswap,
        Op::Bitrev => MachineOp::Bitrev,
        Op::Select => MachineOp::Select,
        Op::Zext => MachineOp::Zext,
        Op::Param | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null | Op::Uninit
        | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::UaddOverflow
        | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow
        | Op::SmulOverflow | Op::Fcmp | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc
        | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Fadd | Op::Fsub
        | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum | Op::Fminimum
        | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil
        | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Freeze
        | Op::Assume | Op::PtrAdd | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr
        | Op::FuncAddr | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::SlotLive | Op::SlotDead
        | Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp
        | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::Splat
        | Op::Extract | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul
        | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax
        | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin
        | Op::ReduceFmax | Op::Bitmask | Op::MaskedLoad | Op::MaskedStore | Op::Gather
        | Op::Scatter | Op::Call | Op::CallIndirect | Op::TargetIntrinsic | Op::Asm
        | Op::Project | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer | Op::Jump
        | Op::Br | Op::Switch | Op::Return | Op::Unreachable | Op::Trap | Op::Resume
        | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect | Op::AsmBr
        | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast | Op::GpuBarrier | Op::SubgroupOp
        | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample | Op::RayQuery
        | Op::DynAlloca | Op::StackSave | Op::StackRestore => MachineOp::Other,
    }
}

// ============================================================================
// Public Types & Options (Rule 83)
// ============================================================================

/// Apple M4/M5 execution-port and macro-op fusion cost model.
///
/// Costs are fixed-point hundredths of a cycle (`100` = 1 cycle / 1 ALU uop on a 6-ALU-pipe,
/// 10-wide-decode Apple M4/M5 P-core with 4 NEON/FP pipes, 3 LD/ST pipes, and zero-cycle
/// `mov`/`fmov` renaming).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AppleM5PortModel {
    /// Frontend decode width (10-wide on Apple M4/M5 P-core).
    pub decode_width: u8,
    /// Integer ALU execution pipes (6 on Apple M4/M5 P-core).
    pub alu_pipes: u8,
    /// NEON/FP execution pipes (4 on Apple M4/M5 P-core).
    pub fp_pipes: u8,
    /// Load/store execution pipes (3 on Apple M4/M5 P-core).
    pub ldst_pipes: u8,
    /// Single-cycle simple ALU (`add`, `sub`, `and`, `orr`, `eor`, `lsl`, `lsr`, `asr`, `ror`,
    /// `csel`, `csinc`, `csinv`, `csneg`, `smin`/`smax`/`umin`/`umax` CSSC).
    pub simple_alu: u32,
    /// Single-cycle fused AArch64 2-op instruction (`bic`, `orn`, `eon`, shifted/rotated ALU,
    /// `extr`/`ror`, `ubfx`/`bfxil`, `csinc`/`csinv`/`csneg`, macro-fused `cmp+b.cc`/`and+cbz`).
    pub fused_alu: u32,
    /// Standalone integer multiply (`mul`).
    pub mul: u32,
    /// Fused multiply-add / multiply-subtract (`madd` / `msub`).
    pub madd: u32,
    /// High-half integer multiply (`umulhi` / `smulhi`).
    pub mulhi: u32,
    /// Integer division (`udiv` / `sdiv`).
    pub div: u32,
    /// Integer remainder (`urem` / `srem`).
    pub rem: u32,
}

impl AppleM5PortModel {
    /// Apple M5 Max P-core execution-port and fusion cost model.
    pub const fn apple_m5() -> Self {
        Self {
            decode_width: 10,
            alu_pipes: 6,
            fp_pipes: 4,
            ldst_pipes: 3,
            simple_alu: 100,
            fused_alu: 100,
            mul: 250,
            madd: 260,
            mulhi: 300,
            div: 900,
            rem: 1000,
        }
    }

    /// Cost of materializing an integer constant into a register on AArch64 (`0` for zero register
    /// `xzr`/`wzr`, small penalty for immediate-sized literals, higher for multi-`movk` literals).
    #[inline]
    pub const fn const_cost(&self, val: u64) -> u32 {
        if val == 0 {
            0
        } else if val <= 4095 {
            10
        } else if is_single_mov_const(val) {
            40
        } else {
            80
        }
    }

    /// Combined cost of macro-op fused compare/test + conditional branch on Apple M5
    /// (`cmp + b.cc`, `adds/subs + b.cc`, `and/tst + cbz/b.cc`).
    #[inline]
    pub const fn macro_op_branch_cost(&self, cond_op: Op) -> u32 {
        match machine_op(cond_op) {
            MachineOp::Icmp | MachineOp::Add | MachineOp::Sub | MachineOp::And => self.fused_alu,
            MachineOp::Iconst | MachineOp::IconstWide | MachineOp::Mul | MachineOp::Neg | MachineOp::Udiv | MachineOp::Sdiv | MachineOp::Urem
            | MachineOp::Srem | MachineOp::Or | MachineOp::Xor | MachineOp::Not | MachineOp::Shl | MachineOp::Lshr | MachineOp::Ashr | MachineOp::Rotl
            | MachineOp::Rotr | MachineOp::Umulhi | MachineOp::Smulhi | MachineOp::Umin | MachineOp::Umax | MachineOp::Smin | MachineOp::Smax
            | MachineOp::Clz | MachineOp::Ctz | MachineOp::Popcnt | MachineOp::Bswap | MachineOp::Bitrev | MachineOp::Select | MachineOp::Zext
            | MachineOp::Other => self.simple_alu + self.simple_alu,
        }
    }

    /// Base standalone execution cost of a LIR integer op under the M5 port model.
    #[inline]
    pub const fn op_base_cost(&self, op: Op) -> u32 {
        match machine_op(op) {
            MachineOp::Add
            | MachineOp::Sub
            | MachineOp::And
            | MachineOp::Or
            | MachineOp::Xor
            | MachineOp::Not
            | MachineOp::Neg
            | MachineOp::Shl
            | MachineOp::Lshr
            | MachineOp::Ashr
            | MachineOp::Rotr
            | MachineOp::Smin
            | MachineOp::Smax
            | MachineOp::Umin
            | MachineOp::Umax
            | MachineOp::Icmp
            | MachineOp::Select
            | MachineOp::Zext
            | MachineOp::Clz
            | MachineOp::Ctz
            | MachineOp::Bswap
            | MachineOp::Bitrev => self.simple_alu,
            // AArch64 has native `ror`, not `rol`; constant `rol` lowers to `ror(W-k)`, variable `rol` needs `neg + ror`.
            MachineOp::Rotl => self.simple_alu + 20,
            MachineOp::Popcnt => 200,
            MachineOp::Mul => self.mul,
            MachineOp::Umulhi | MachineOp::Smulhi => self.mulhi,
            MachineOp::Udiv | MachineOp::Sdiv => self.div,
            MachineOp::Urem | MachineOp::Srem => self.rem,
            MachineOp::Iconst | MachineOp::IconstWide | MachineOp::Other => 120,
        }
    }

    /// Returns `true` if `val` is a valid low-bitmask `(1 << w) - 1` (`1 <= w < bits`)
    /// encodable as an AArch64 logical bitmask immediate (`and`/`ubfm`/`ubfx`).
    #[inline]
    pub const fn is_low_bitmask(val: u64, bits: u32) -> bool {
        let m = mask_of(bits);
        val > 0 && val < m && val.wrapping_add(1).is_power_of_two()
    }

    /// Returns `true` if `val` is a contiguous run of 1-bits (optionally rotated) in `bits` width,
    /// encodable as an AArch64 logical bitmask immediate.
    #[inline]
    pub const fn is_bitmask_imm(val: u64, bits: u32) -> bool {
        let m = mask_of(bits);
        let v = val & m;
        if v == 0 || v == m {
            return false;
        }
        // Check contiguous run of 1s: `(v >> tz) + 1` is a power of two.
        let tz = v.trailing_zeros();
        let shifted = v >> tz;
        if shifted < u64::MAX && shifted.wrapping_add(1).is_power_of_two() {
            return true;
        }
        // Check rotated run of 1s (i.e. complement is a contiguous run of 1s).
        let inv = (!v) & m;
        let itz = inv.trailing_zeros();
        let ishifted = inv >> itz;
        ishifted < u64::MAX && ishifted.wrapping_add(1).is_power_of_two()
    }
}

/// Options for [`optimize_mach_egraph`] and [`optimize_mach_egraph_hot`] (Rule 83: single plain options struct).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MachEGraphOpts {
    /// Maximum equality-saturation rounds per basic block.
    pub max_iters: u32,
    /// Hard upper bound on total e-nodes per basic block (Rule 18 bounded progress).
    pub max_enodes: u32,
    /// Enable the bounded enumerative / meet-in-the-middle bitvector superoptimizer on cache misses.
    pub enable_synth: bool,
    /// Hard upper bound on candidate evaluations per sub-DAG during enumerative synthesis.
    pub synth_budget: u32,
    /// When `true`, [`optimize_mach_egraph_hot`] only optimizes blocks for which `is_hot(block_idx)`
    /// returns `true`, skipping straight-line cold blocks with zero e-graph saturation.
    pub hot_only: bool,
}

impl MachEGraphOpts {
    /// Default joint machine-op e-graph + bitvector superoptimizer settings for Apple M5.
    pub const fn apple_m5() -> Self {
        Self {
            max_iters: 4,
            max_enodes: 1024,
            enable_synth: true,
            synth_budget: 2048,
            hot_only: false,
        }
    }
}

/// Telemetry returned by [`optimize_mach_egraph`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct MachEGraphStats {
    pub blocks_optimized: u32,
    pub rewrites_applied: u32,
    pub cost_before: u64,
    pub cost_after: u64,
    pub cache_hits: u32,
    pub synth_wins: u32,
}

/// Output of [`optimize_mach_egraph`]: verified LIR function plus telemetry.
#[derive(Debug)]
pub struct MachEGraphOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: MachEGraphStats,
}

// ============================================================================
// Persistent Content-Addressed Superoptimizer Cache (`SuperoptCache`)
// ============================================================================

/// Primitive operation inside a synthesized bitvector program (`1..=3` ops).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SynthOp {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
    Shl,
    Lshr,
    Ashr,
    Rotr,
    Smin,
    Smax,
    Umin,
    Umax,
    Neg,
    Not,
    /// Fused AArch64 `bic` (`a & !b`).
    Bic,
    /// Fused AArch64 `orn` (`a | !b`).
    Orn,
    /// Fused AArch64 `eon` (`a ^ !b`).
    Eon,
    /// Identity copy of operand `a` (0 instructions).
    Copy,
    /// Constant literal `imm`.
    Const,
}

impl SynthOp {
    #[inline]
    const fn to_byte(self) -> u8 {
        match self {
            SynthOp::Add => 0,
            SynthOp::Sub => 1,
            SynthOp::Mul => 2,
            SynthOp::And => 3,
            SynthOp::Or => 4,
            SynthOp::Xor => 5,
            SynthOp::Shl => 6,
            SynthOp::Lshr => 7,
            SynthOp::Ashr => 8,
            SynthOp::Rotr => 9,
            SynthOp::Smin => 10,
            SynthOp::Smax => 11,
            SynthOp::Umin => 12,
            SynthOp::Umax => 13,
            SynthOp::Neg => 14,
            SynthOp::Not => 15,
            SynthOp::Bic => 16,
            SynthOp::Orn => 17,
            SynthOp::Eon => 18,
            SynthOp::Copy => 19,
            SynthOp::Const => 20,
        }
    }

    #[inline]
    const fn from_byte(b: u8) -> Option<Self> {
        match b {
            0 => Some(SynthOp::Add),
            1 => Some(SynthOp::Sub),
            2 => Some(SynthOp::Mul),
            3 => Some(SynthOp::And),
            4 => Some(SynthOp::Or),
            5 => Some(SynthOp::Xor),
            6 => Some(SynthOp::Shl),
            7 => Some(SynthOp::Lshr),
            8 => Some(SynthOp::Ashr),
            9 => Some(SynthOp::Rotr),
            10 => Some(SynthOp::Smin),
            11 => Some(SynthOp::Smax),
            12 => Some(SynthOp::Umin),
            13 => Some(SynthOp::Umax),
            14 => Some(SynthOp::Neg),
            15 => Some(SynthOp::Not),
            16 => Some(SynthOp::Bic),
            17 => Some(SynthOp::Orn),
            18 => Some(SynthOp::Eon),
            19 => Some(SynthOp::Copy),
            20 => Some(SynthOp::Const),
            _ => None,
        }
    }

    #[inline]
    const fn arity(self) -> u8 {
        match self {
            SynthOp::Const => 0,
            SynthOp::Neg | SynthOp::Not | SynthOp::Copy => 1,
            SynthOp::Add | SynthOp::Sub | SynthOp::Mul | SynthOp::And | SynthOp::Or
            | SynthOp::Xor | SynthOp::Shl | SynthOp::Lshr | SynthOp::Ashr | SynthOp::Rotr
            | SynthOp::Smin | SynthOp::Smax | SynthOp::Umin | SynthOp::Umax | SynthOp::Bic
            | SynthOp::Orn | SynthOp::Eon => 2,
        }
    }
}

/// One instruction in a synthesized bitvector program.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SynthInst {
    pub op: SynthOp,
    /// Operand `a`: `0..num_inputs` addresses canonical inputs `v0..`; `num_inputs..` addresses
    /// earlier instructions in the same [`SynthProg`].
    pub a: u8,
    /// Operand `b` (for binary ops; `0` for unary/const/copy).
    pub b: u8,
    /// Constant literal value when `op == SynthOp::Const` (else `0`).
    pub imm: u64,
}

impl SynthInst {
    const NOP: Self = Self { op: SynthOp::Const, a: 0, b: 0, imm: 0 };

    fn valid_operands(self, available: usize) -> bool {
        let arity = self.op.arity();
        (arity == 0 || usize::from(self.a) < available)
            && (arity < 2 || usize::from(self.b) < available)
    }
}

/// Candidate replacement program (`1..=MAX_SYNTH_LEN` ops) over `<= 3` canonical inputs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SynthProg {
    pub num_inputs: u8,
    pub len: u8,
    pub bits: u8,
    pub cost: u32,
    pub insts: [SynthInst; MAX_SYNTH_LEN],
}

/// Cached outcome for a canonical DAG BLAKE3 digest.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CachedRewrite {
    /// Completed the search without finding a verified cheaper program.
    NoImprovement,
    /// A cheaper candidate requiring proof against the current DAG before use.
    Better(SynthProg),
}

/// Encoding can fail before a complete, decoder-compatible cache has been written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CacheEncodeError {
    /// The allocator rejected scratch or output storage.
    Allocation(AllocFailure),
    /// The decoder limits the number of cache entries.
    TooManyEntries(usize),
    /// A publicly inserted program cannot be represented in the cache.
    InvalidEntry,
}

impl From<AllocFailure> for CacheEncodeError {
    fn from(error: AllocFailure) -> Self {
        Self::Allocation(error)
    }
}

/// Errors returned by [`SuperoptCache::decode_bytes`] (zero-trust validation).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CacheDecodeError {
    /// The allocator rejected storage for the bounded entry count.
    Allocation(AllocFailure),
    /// Input buffer is shorter than the minimum header + BLAKE3 seal (`44` bytes) or truncated mid-entry.
    Truncated,
    /// Header magic does not equal `b"BSO1"`.
    BadMagic,
    /// Trailing 32-byte BLAKE3 integrity seal does not match payload bytes.
    BadDigest,
    /// Format version is unsupported.
    UnsupportedVersion(u32),
    /// Entry count exceeds [`MAX_CACHE_ENTRIES`].
    TooManyEntries(u32),
    /// An entry contains an invalid tag, width, opcode, length, or out-of-bounds operand reference.
    InvalidEntry,
    /// Unexpected trailing bytes remain between the last entry and the integrity seal.
    TrailingBytes,
}

impl fmt::Display for CacheDecodeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CacheDecodeError::Allocation(error) => write!(f, "superopt cache allocation: {error}"),
            CacheDecodeError::Truncated => write!(f, "superopt cache bytes are truncated"),
            CacheDecodeError::BadMagic => write!(f, "superopt cache magic is not BSO1"),
            CacheDecodeError::BadDigest => write!(f, "superopt cache BLAKE3 integrity digest mismatch"),
            CacheDecodeError::UnsupportedVersion(v) => {
                write!(f, "superopt cache version {v} is unsupported")
            }
            CacheDecodeError::TooManyEntries(n) => {
                write!(f, "superopt cache entry count {n} exceeds limit {MAX_CACHE_ENTRIES}")
            }
            CacheDecodeError::InvalidEntry => write!(f, "superopt cache contains an invalid rewrite entry"),
            CacheDecodeError::TrailingBytes => write!(f, "superopt cache contains unexpected trailing bytes"),
        }
    }
}

impl core::error::Error for CacheDecodeError {}

/// Persistent, content-addressed BLAKE3 cache mapping canonical DAG digests (`[u8; 32]`) to
/// synthesis results. Neither the public insertion API nor the integrity seal proves equivalence.
#[derive(Debug)]
pub struct SuperoptCache<A: Allocator> {
    entries: Map<[u8; 32], CachedRewrite, BuildKeyHasher, A>,
}

impl<A: Allocator + Copy> SuperoptCache<A> {
    /// Creates an empty persistent superoptimizer cache in `alloc`.
    pub fn new_in(alloc: A) -> Self {
        Self {
            entries: Map::new(MapOpts {
                hasher: BuildKeyHasher::default(),
                alloc,
                capacity: None,
            }),
        }
    }

    /// Number of cached DAG digests.
    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` if no digests are cached.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// O(1) lookup by canonical DAG BLAKE3 digest.
    #[inline]
    pub fn get(&self, digest: &[u8; 32]) -> Option<CachedRewrite> {
        self.entries.get(digest).copied()
    }

    /// Inserts or updates a cached rewrite for `digest`.
    #[inline]
    pub fn insert(&mut self, digest: [u8; 32], rewrite: CachedRewrite) {
        let _ = self.entries.insert(digest, rewrite);
    }

    /// Deterministically encodes all cache entries into `BSO1` format with a trailing 32-byte
    /// BLAKE3 integrity seal (Rule 25: sorted by digest so output bytes never depend on map order).
    /// Release the returned bytes with the same allocator.
    pub fn encode_bytes(&self, scratch: Alloc<'_>) -> Result<Vec<u8>, CacheEncodeError> {
        let len = self.entries.len();
        if len > MAX_CACHE_ENTRIES {
            return Err(CacheEncodeError::TooManyEntries(len));
        }
        let mut items = crate::guard_vec(Vec::new(), scratch);
        with alloc = scratch {
            items.try_extend_from_iter(self.entries.iter().map(|(&key, &value)| (key, value)))?;
        }
        items.sort_unstable_by(|a, b| a.0.cmp(&b.0));

        let mut out = crate::guard_vec(Vec::new(), scratch);
        out.try_reserve_exact(44 + len * 48)?;
        with alloc = scratch {
            out.try_extend_from_slice(&CACHE_MAGIC)?;
            out.try_extend_from_slice(&CACHE_VERSION.to_le_bytes())?;
            out.try_extend_from_slice(&to_u32(len).to_le_bytes())?;
            for &(digest, rewrite) in items.as_slice() {
                out.try_extend_from_slice(&digest)?;
                match rewrite {
                    CachedRewrite::NoImprovement => out.try_extend_from_slice(&[0])?,
                    CachedRewrite::Better(prog) => {
                        let inputs = usize::from(prog.num_inputs);
                        let insts = prog.insts.get(..usize::from(prog.len)).ok_or(CacheEncodeError::InvalidEntry)?;
                        if inputs > MAX_DAG_INPUTS || insts.is_empty() || !matches!(prog.bits, 32 | 64) {
                            return Err(CacheEncodeError::InvalidEntry);
                        }
                        out.try_extend_from_slice(&[1, prog.num_inputs, prog.len, prog.bits])?;
                        out.try_extend_from_slice(&prog.cost.to_le_bytes())?;
                        for (i, inst) in insts.iter().enumerate() {
                            if !inst.valid_operands(inputs + i) {
                                return Err(CacheEncodeError::InvalidEntry);
                            }
                            out.try_extend_from_slice(&[inst.op.to_byte(), inst.a, inst.b])?;
                            out.try_extend_from_slice(&inst.imm.to_le_bytes())?;
                        }
                    }
                }
            }
            let mut h = Blake3Hasher::new(CACHE_SEAL_DOMAIN);
            h.update(out.as_slice());
            out.try_extend_from_slice(&h.finish().0)?;
        }
        Ok(out.into_inner())
    }

    /// Zero-trust bounds-checked decoder for `BSO1` superoptimizer cache bytes (Rule 26 round-trip).
    ///
    /// Verifies magic, BLAKE3 integrity seal, version, entry count bound, and every entry's
    /// internal DAG invariants before accepting the cache.
    pub fn decode_bytes(bytes: &[u8], alloc: A) -> Result<Self, CacheDecodeError> {
        if bytes.len() < 44 {
            return Err(CacheDecodeError::Truncated);
        }
        let magic = bytes.get(0..4).ok_or(CacheDecodeError::Truncated)?;
        if magic != CACHE_MAGIC {
            return Err(CacheDecodeError::BadMagic);
        }
        let payload_len = bytes.len().checked_sub(32).ok_or(CacheDecodeError::Truncated)?;
        let payload = bytes.get(0..payload_len).ok_or(CacheDecodeError::Truncated)?;
        let stored_seal = bytes.get(payload_len..).ok_or(CacheDecodeError::Truncated)?;

        let mut h = Blake3Hasher::new(CACHE_SEAL_DOMAIN);
        h.update(payload);
        let expected_seal = h.finish().0;
        if stored_seal != expected_seal.as_slice() {
            return Err(CacheDecodeError::BadDigest);
        }

        let mut pos = 4usize;
        let version = read_u32_le(payload, &mut pos).ok_or(CacheDecodeError::Truncated)?;
        if version != CACHE_VERSION {
            return Err(CacheDecodeError::UnsupportedVersion(version));
        }
        let count_u32 = read_u32_le(payload, &mut pos).ok_or(CacheDecodeError::Truncated)?;
        let Ok(count) = usize::try_from(count_u32) else {
            return Err(CacheDecodeError::TooManyEntries(count_u32));
        };
        if count > MAX_CACHE_ENTRIES {
            return Err(CacheDecodeError::TooManyEntries(count_u32));
        }

        // Even a negative entry needs a digest and a one-byte tag.
        if count > payload.len().saturating_sub(pos) / 33 {
            return Err(CacheDecodeError::Truncated);
        }
        let mut entries = Map::try_new(MapOpts {
            hasher: BuildKeyHasher::default(),
            alloc,
            capacity: Some(count),
        }).map_err(CacheDecodeError::Allocation)?;

        for _ in 0..count {
            let digest = read_digest(payload, &mut pos).ok_or(CacheDecodeError::Truncated)?;
            let kind = read_u8(payload, &mut pos).ok_or(CacheDecodeError::Truncated)?;
            let rewrite = match kind {
                0 => CachedRewrite::NoImprovement,
                1 => {
                    let num_inputs = read_u8(payload, &mut pos).ok_or(CacheDecodeError::Truncated)?;
                    let len = read_u8(payload, &mut pos).ok_or(CacheDecodeError::Truncated)?;
                    let bits = read_u8(payload, &mut pos).ok_or(CacheDecodeError::Truncated)?;
                    let cost = read_u32_le(payload, &mut pos).ok_or(CacheDecodeError::Truncated)?;
                    let max_inputs_u8 = u8::try_from(MAX_DAG_INPUTS).unwrap_or(3);
                    let max_len_u8 = u8::try_from(MAX_SYNTH_LEN).unwrap_or(3);
                    if num_inputs > max_inputs_u8 || len == 0 || len > max_len_u8 || (bits != 32 && bits != 64) {
                        return Err(CacheDecodeError::InvalidEntry);
                    }
                    let mut insts = [SynthInst::NOP; MAX_SYNTH_LEN];
                    let n = usize::from(len);
                    for i in 0..n {
                        let op_b = read_u8(payload, &mut pos).ok_or(CacheDecodeError::Truncated)?;
                        let op = SynthOp::from_byte(op_b).ok_or(CacheDecodeError::InvalidEntry)?;
                        let a = read_u8(payload, &mut pos).ok_or(CacheDecodeError::Truncated)?;
                        let b = read_u8(payload, &mut pos).ok_or(CacheDecodeError::Truncated)?;
                        let imm = read_u64_le(payload, &mut pos).ok_or(CacheDecodeError::Truncated)?;
                        let inst = SynthInst { op, a, b, imm };
                        if !inst.valid_operands(usize::from(num_inputs) + i) {
                            return Err(CacheDecodeError::InvalidEntry);
                        }
                        if let Some(slot) = insts.get_mut(i) {
                            *slot = inst;
                        }
                    }
                    CachedRewrite::Better(SynthProg { num_inputs, len, bits, cost, insts })
                }
                _ => return Err(CacheDecodeError::InvalidEntry),
            };
            let _ = entries.insert(digest, rewrite);
        }

        if pos != payload.len() {
            return Err(CacheDecodeError::TrailingBytes);
        }

        Ok(Self { entries })
    }
}

// ============================================================================
// Low-Level Safe Helpers (Zero `as` Casts, Zero Unchecked Indexing)
// ============================================================================

#[inline]
const fn trunc_u64(v: u128) -> u64 {
    let [b0, b1, b2, b3, b4, b5, b6, b7, ..] = v.to_le_bytes();
    u64::from_le_bytes([b0, b1, b2, b3, b4, b5, b6, b7])
}

#[inline]
const fn mask_of(bits: u32) -> u64 {
    if bits >= 64 { u64::MAX } else if bits == 0 { 0 } else { (1u64 << bits) - 1 }
}

/// Returns `true` if `val` fits in a single AArch64 `movz` or `movn` instruction.
#[inline]
const fn is_single_mov_const(val: u64) -> bool {
    if val == 0 {
        return true;
    }
    let inv = !val;
    let mut hw = 0u32;
    while hw < 4 {
        let shift = hw * 16;
        let chunk = (val >> shift) & 0xffff;
        if val == (chunk << shift) {
            return true;
        }
        let ichunk = (inv >> shift) & 0xffff;
        if inv == (ichunk << shift) {
            return true;
        }
        hw += 1;
    }
    false
}

#[inline]
fn read_u8(bytes: &[u8], pos: &mut usize) -> Option<u8> {
    let b = bytes.get(*pos).copied()?;
    *pos = pos.checked_add(1)?;
    Some(b)
}

#[inline]
fn read_u32_le(bytes: &[u8], pos: &mut usize) -> Option<u32> {
    let end = pos.checked_add(4)?;
    let chunk: [u8; 4] = bytes.get(*pos..end)?.try_into().ok()?;
    *pos = end;
    Some(u32::from_le_bytes(chunk))
}

#[inline]
fn read_u64_le(bytes: &[u8], pos: &mut usize) -> Option<u64> {
    let end = pos.checked_add(8)?;
    let chunk: [u8; 8] = bytes.get(*pos..end)?.try_into().ok()?;
    *pos = end;
    Some(u64::from_le_bytes(chunk))
}

#[inline]
fn read_digest(bytes: &[u8], pos: &mut usize) -> Option<[u8; 32]> {
    let end = pos.checked_add(32)?;
    let chunk: [u8; 32] = bytes.get(*pos..end)?.try_into().ok()?;
    *pos = end;
    Some(chunk)
}

// ============================================================================
// Machine-Aware E-Graph (`MachENode`, `UnionFind`, `MachEGraph`)
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum MachENode {
    /// External LIR value (block param, load, call, or value from a dominating block).
    Var(u32),
    /// Known scalar integer constant (masked to class bit width `1`, `32`, or `64`).
    Const(u64),
    /// Pure unary op (`Neg`, `Not`, `Clz`, `Ctz`, `Popcnt`, `Bswap`, `Bitrev`).
    Unary(Op, EId),
    /// Zero-extension from narrower integer e-class (e.g. `i1 -> i32/i64`).
    Zext(EId),
    /// Pure binary op (`Add`, `Sub`, `Mul`, `And`, `Or`, `Xor`, `Shl`, `Lshr`, `Ashr`,
    /// `Rotl`, `Rotr`, `Smin`, `Smax`, `Umin`, `Umax`, `Umulhi`, `Smulhi`,
    /// or non-trapping constant-divisor `Udiv`/`Urem`/`Sdiv`/`Srem`).
    Binary(Op, EId, EId),
    /// Integer comparison producing `Ty::I1`.
    Icmp(IntCond, EId, EId),
    /// Conditional select `Select(cond_i1, if_true, if_false)`.
    Select(EId, EId, EId),
}

// Normalize either order of a logical right shift paired with a left shift.
fn opposite_shifts(a: MachENode, b: MachENode) -> Option<(EId, EId, EId, EId)> {
    match (a, b) {
        (MachENode::Binary(Op::Lshr, x, k1), MachENode::Binary(Op::Shl, y, k2))
        | (MachENode::Binary(Op::Shl, y, k2), MachENode::Binary(Op::Lshr, x, k1)) => {
            Some((x, k1, y, k2))
        }
        (
            MachENode::Var(..) | MachENode::Const(..) | MachENode::Unary(..)
            | MachENode::Zext(..) | MachENode::Binary(..) | MachENode::Icmp(..)
            | MachENode::Select(..),
            MachENode::Var(..) | MachENode::Const(..) | MachENode::Unary(..)
            | MachENode::Zext(..) | MachENode::Binary(..) | MachENode::Icmp(..)
            | MachENode::Select(..),
        ) => None,
    }
}

impl MachENode {
    #[inline]
    fn canonicalize(self, uf: &mut UnionFind<'_>) -> Self {
        match self {
            MachENode::Var(v) => MachENode::Var(v),
            MachENode::Const(c) => MachENode::Const(c),
            MachENode::Unary(op, a) => MachENode::Unary(op, uf.find(a)),
            MachENode::Zext(a) => MachENode::Zext(uf.find(a)),
            MachENode::Binary(op, a, b) => {
                let fa = uf.find(a);
                let fb = uf.find(b);
                let commutative = matches!(
                    op,
                    Op::Add
                        | Op::Mul
                        | Op::And
                        | Op::Or
                        | Op::Xor
                        | Op::Smin
                        | Op::Smax
                        | Op::Umin
                        | Op::Umax
                        | Op::Umulhi
                        | Op::Smulhi
                );
                if commutative && fa > fb {
                    MachENode::Binary(op, fb, fa)
                } else {
                    MachENode::Binary(op, fa, fb)
                }
            }
            MachENode::Icmp(cond, a, b) => {
                let fa = uf.find(a);
                let fb = uf.find(b);
                if fa > fb {
                    MachENode::Icmp(cond.swap(), fb, fa)
                } else {
                    MachENode::Icmp(cond, fa, fb)
                }
            }
            MachENode::Select(c, t, f) => MachENode::Select(uf.find(c), uf.find(t), uf.find(f)),
        }
    }
}

pub(super) struct UnionFind<'a> {
    parent: GuardedVec<'a, EId>,
    size: GuardedVec<'a, u32>,
}

impl<'a> UnionFind<'a> {
    pub(super) fn new(cap: usize, alloc: Alloc<'a>) -> Self {
        let cap = cap.min(usize::MAX / 2 / core::mem::size_of::<EId>());
        Self {
            parent: scratch_vec(cap, alloc),
            size: scratch_vec(cap, alloc),
        }
    }

    #[inline]
    pub(super) fn make_set(&mut self) -> EId {
        let id = to_u32(self.parent.len());
        self.parent.push(id);
        self.size.push(1);
        id
    }

    #[inline]
    pub(super) fn find(&mut self, mut x: EId) -> EId {
        while at(&self.parent, to_idx(x)) != x {
            let p = at(&self.parent, to_idx(x));
            let gp = at(&self.parent, to_idx(p));
            set_at(&mut self.parent, to_idx(x), gp);
            x = p;
        }
        x
    }

    #[inline]
    fn find_ro(&self, mut x: EId) -> EId {
        let mut steps = 0usize;
        let cap = self.parent.len();
        while steps < cap {
            let p = at(&self.parent, to_idx(x));
            if p == x {
                break;
            }
            x = p;
            steps += 1;
        }
        x
    }

    #[inline]
    pub(super) fn union(&mut self, a: EId, b: EId) -> EId {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return ra;
        }
        // Component weight never shrinks when reindex removes duplicate nodes.
        let sa = at(&self.size, to_idx(ra));
        let sb = at(&self.size, to_idx(rb));
        let (keep, drop) = if sa > sb || (sa == sb && ra < rb) {
            (ra, rb)
        } else {
            (rb, ra)
        };
        set_at(&mut self.parent, to_idx(drop), keep);
        set_at(&mut self.size, to_idx(keep), sa + sb);
        keep
    }
}

pub(super) struct EClass<'a, N> {
    pub(super) ty: Ty,
    pub(super) bits: u32,
    pub(super) nodes: GuardedVec<'a, N>,
    pub(super) const_val: Option<u64>,
}

/// The owner of a stored node is always resolved through union-find.
/// Rebuild the index after operand classes change. Each distinct typed
/// node survives once, and every discarded copy implies an exact union.
pub(super) fn reindex<N: Copy + Eq + core::hash::Hash, A: Allocator>(
    uf: &mut UnionFind<'_>,
    classes: &mut [EClass<'_, N>],
    owners: &mut Map<(Ty, N), EId, FixedState, A>,
    merges: &mut GuardedVec<'_, (EId, EId)>,
    canonicalize: impl Fn(N, &mut UnionFind<'_>) -> N,
) {
    owners.clear();
    merges.clear();
    for (i, class) in classes.iter_mut().enumerate() {
        let id = to_u32(i);
        let ty = class.ty;
        class.nodes.retain_mut(|node| {
            *node = canonicalize(*node, uf);
            let key = (ty, *node);
            if let Some(&first) = owners.get(&key) {
                if first != id {
                    merges.push((first, id));
                }
                return false;
            }
            let _ = owners.insert(key, id);
            true
        });
    }
}

struct MachEGraph<'a, A: Allocator> {
    uf: UnionFind<'a>,
    classes: GuardedVec<'a, EClass<'a, MachENode>>,
    owners: Map<(Ty, MachENode), EId, FixedState, A>,
    total_nodes: u32,
    max_nodes: u32,
}

impl<'a, A: Allocator + Copy> MachEGraph<'a, A> {
    fn new(max_nodes: u32, alloc: A, scratch: Alloc<'a>) -> Self {
        Self {
            uf: UnionFind::new(64, scratch),
            classes: scratch_vec(64, scratch),
            owners: Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) }),
            total_nodes: 0,
            max_nodes,
        }
    }

    #[inline]
    fn at_budget(&self) -> bool {
        self.total_nodes >= self.max_nodes
    }

    #[inline]
    fn class_const(&self, id: EId) -> Option<u64> {
        let root = self.uf.find_ro(id);
        self.classes.get(to_idx(root)).and_then(|c| c.const_val)
    }

    #[inline]
    fn class_ty_bits(&self, id: EId) -> Option<(Ty, u32)> {
        let root = self.uf.find_ro(id);
        self.classes.get(to_idx(root)).map(|c| (c.ty, c.bits))
    }

    fn add(&mut self, node: MachENode, ty: Ty, bits: u32) -> Option<EId> {
        let canon = node.canonicalize(&mut self.uf);
        if let Some(&id) = self.owners.get(&(ty, canon)) {
            return Some(self.uf.find(id));
        }
        if self.total_nodes >= self.max_nodes {
            return None;
        }
        let id = self.uf.make_set();
        let mut nodes = scratch_vec(4, self.classes.1);
        nodes.push(canon);
        let _ = self.owners.insert((ty, canon), id);
        let const_val = match canon {
            MachENode::Const(c) => Some(c & mask_of(bits)),
            MachENode::Var(..) | MachENode::Unary(..) | MachENode::Zext(..)
            | MachENode::Binary(..) | MachENode::Icmp(..) | MachENode::Select(..) => None,
        };
        self.classes.push(EClass { ty, bits, nodes, const_val });
        self.total_nodes = self.total_nodes.saturating_add(1);
        Some(id)
    }

    fn union(&mut self, a: EId, b: EId) -> bool {
        let ra = self.uf.find(a);
        let rb = self.uf.find(b);
        if ra == rb {
            return false;
        }
        let ty_a = self.classes.get(to_idx(ra)).map(|c| c.ty);
        let ty_b = self.classes.get(to_idx(rb)).map(|c| c.ty);
        if ty_a != ty_b {
            return false;
        }
        let keep = self.uf.union(ra, rb);
        let drop = if keep == ra { rb } else { ra };
        let drop_const = self.classes.get(to_idx(drop)).and_then(|c| c.const_val);
        if let Some(kc) = self.classes.get_mut(to_idx(keep)) {
            kc.const_val = kc.const_val.or(drop_const);
        }
        let mut moved = scratch_vec(0, self.classes.1);
        if let Some(dc) = self.classes.get_mut(to_idx(drop)) {
            core::mem::swap(&mut moved, &mut dc.nodes);
        }
        if let Some(kc) = self.classes.get_mut(to_idx(keep)) {
            // Deduplication can reverse the ordering of the live buffer sizes.
            if moved.len() > kc.nodes.len() {
                core::mem::swap(&mut moved, &mut kc.nodes);
            }
            with alloc = kc.nodes.1 { kc.nodes.extend_from_slice(moved.as_slice()) };
        }
        true
    }

    fn rebuild(&mut self) {
        let mut merges = scratch_vec(0, self.classes.1);
        for _ in 0..64 {
            reindex(
                &mut self.uf,
                &mut self.classes,
                &mut self.owners,
                &mut merges,
                MachENode::canonicalize,
            );
            if merges.is_empty() {
                break;
            }
            for &(a, b) in merges.as_slice() {
                self.union(a, b);
            }
        }
    }
}

// ============================================================================
// Joint Machine-Aware Cost Evaluation & Fused Extraction (`BestChoice`)
// ============================================================================

/// Specifies whether one or two operand slots of an extracted e-node are fused directly with a
/// specific child e-node (e.g. `bic`, shifted/rotated ALU, `extr`, `ubfx`, `madd`/`msub`,
/// `csinc`/`csinv`/`csneg`) so materialization emits the exact fused AArch64 pattern.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum FusedPattern {
    None,
    /// Operand slot `slot` (0, 1, or 2) is materialized from `node` instead of that child class's
    /// standalone default node.
    One { slot: u8, node: MachENode },
    /// Both binary operand slots (0 and 1) are fused (e.g. `extr`: `(a >> k) | (b << (W - k))`).
    Two { left: MachENode, right: MachENode },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct BestChoice {
    cost: u32,
    node: MachENode,
    fused: FusedPattern,
}

#[inline]
fn class_cost(best: &[Option<BestChoice>], id: EId) -> u32 {
    best.get(to_idx(id)).and_then(|o| o.map(|b| b.cost)).unwrap_or(INF_COST)
}

#[inline]
fn try_update_choice(cur: &mut Option<BestChoice>, cost: u32, node: MachENode, fused: FusedPattern) {
    if cost >= INF_COST {
        return;
    }
    let better = match *cur {
        None => true,
        Some(prev) => cost < prev.cost,
    };
    if better {
        *cur = Some(BestChoice { cost, node, fused });
    }
}

/// Evaluates the minimum Apple M5 port cost of realizing `node` in e-class `cid`, considering all
/// AArch64 single-instruction fused patterns available across its child e-classes.
fn evaluate_m5_node<A: Allocator + Copy>(
    eg: &MachEGraph<'_, A>,
    cid: EId,
    node: MachENode,
    bits: u32,
    best: &[Option<BestChoice>],
    model: &AppleM5PortModel,
) -> Option<BestChoice> {
    let mut out: Option<BestChoice> = None;

    match node {
        MachENode::Var(_) => {
            try_update_choice(&mut out, 0, node, FusedPattern::None);
        }
        MachENode::Const(c) => {
            try_update_choice(&mut out, model.const_cost(c), node, FusedPattern::None);
        }
        MachENode::Unary(op, a) => {
            let ra = eg.uf.find_ro(a);
            if ra == cid {
                return None;
            }
            let ca = class_cost(best, ra);
            let c = ca.saturating_add(model.op_base_cost(op));
            try_update_choice(&mut out, c, node, FusedPattern::None);
        }
        MachENode::Zext(a) => {
            let ra = eg.uf.find_ro(a);
            if ra == cid {
                return None;
            }
            let ca = class_cost(best, ra);
            // `zext i1 -> i32/i64` is either free after `cset` or 1 ALU op (`and #1`).
            let c = ca.saturating_add(model.simple_alu);
            try_update_choice(&mut out, c, node, FusedPattern::None);
        }
        MachENode::Icmp(_cond, a, b) => {
            let ra = eg.uf.find_ro(a);
            let rb = eg.uf.find_ro(b);
            if ra == cid || rb == cid {
                return None;
            }
            let ca = class_cost(best, ra);
            let cb = class_cost(best, rb);
            let const_a = eg.class_const(ra);
            let const_b = eg.class_const(rb);
            // `cmp rn, #imm12` folds small immediate with 0 extra constant cost.
            let c = if const_b.is_some_and(|v| v <= 4095) {
                ca.saturating_add(model.simple_alu)
            } else if const_a.is_some_and(|v| v <= 4095) {
                cb.saturating_add(model.simple_alu)
            } else {
                ca.saturating_add(cb).saturating_add(model.simple_alu)
            };
            try_update_choice(&mut out, c, node, FusedPattern::None);
        }
        MachENode::Select(c_id, t_id, f_id) => {
            let rc = eg.uf.find_ro(c_id);
            let rt = eg.uf.find_ro(t_id);
            let rf = eg.uf.find_ro(f_id);
            if rc == cid || rt == cid || rf == cid {
                return None;
            }
            let cc = class_cost(best, rc);
            let ct = class_cost(best, rt);
            let cf = class_cost(best, rf);

            // Baseline `csel rd, rt, rf, cond`.
            try_update_choice(
                &mut out,
                cc.saturating_add(ct).saturating_add(cf).saturating_add(model.simple_alu),
                node,
                FusedPattern::None,
            );

            // Check AArch64 `csinc` (`x + 1`), `csinv` (`!x`), `csneg` (`-x`) on either branch!
            for &(slot, branch_r, other_cost) in &[(1u8, rt, cf), (2u8, rf, ct)] {
                if let Some(cls) = eg.classes.get(to_idx(branch_r)) {
                    for &bn in cls.nodes.as_slice() {
                        match bn {
                            MachENode::Unary(Op::Not | Op::Neg, inner) => {
                                let ri = eg.uf.find_ro(inner);
                                if ri != cid {
                                    let total = cc
                                        .saturating_add(other_cost)
                                        .saturating_add(class_cost(best, ri))
                                        .saturating_add(model.fused_alu);
                                    try_update_choice(
                                        &mut out,
                                        total,
                                        node,
                                        FusedPattern::One { slot, node: bn },
                                    );
                                }
                            }
                            MachENode::Binary(Op::Add, x, y) => {
                                let rx = eg.uf.find_ro(x);
                                let ry = eg.uf.find_ro(y);
                                let inc_src = if eg.class_const(ry) == Some(1) {
                                    Some(rx)
                                } else if eg.class_const(rx) == Some(1) {
                                    Some(ry)
                                } else {
                                    None
                                };
                                if let Some(ri) = inc_src {
                                    if ri != cid {
                                        let total = cc
                                            .saturating_add(other_cost)
                                            .saturating_add(class_cost(best, ri))
                                            .saturating_add(model.fused_alu);
                                        try_update_choice(
                                            &mut out,
                                            total,
                                            node,
                                            FusedPattern::One { slot, node: bn },
                                        );
                                    }
                                }
                            }
                            MachENode::Var(..) | MachENode::Const(..) | MachENode::Unary(..)
                            | MachENode::Zext(..) | MachENode::Binary(..) | MachENode::Icmp(..)
                            | MachENode::Select(..) => {}
                        }
                    }
                }
            }
        }
        MachENode::Binary(op, a, b) => {
            let ra = eg.uf.find_ro(a);
            let rb = eg.uf.find_ro(b);
            if ra == cid || rb == cid {
                return None;
            }
            let ca = class_cost(best, ra);
            let cb = class_cost(best, rb);
            let const_a = eg.class_const(ra);
            let const_b = eg.class_const(rb);
            let base = model.op_base_cost(op);

            // Baseline unfused binary op.
            try_update_choice(
                &mut out,
                ca.saturating_add(cb).saturating_add(base),
                node,
                FusedPattern::None,
            );

            match machine_op(op) {
                MachineOp::Add => {
                    // Immediate `add rd, rn, #imm12`: constant folds for free!
                    if const_b.is_some_and(|v| v <= 4095) {
                        try_update_choice(
                            &mut out,
                            ca.saturating_add(model.simple_alu),
                            node,
                            FusedPattern::None,
                        );
                    }
                    if const_a.is_some_and(|v| v <= 4095) {
                        try_update_choice(
                            &mut out,
                            cb.saturating_add(model.simple_alu),
                            node,
                            FusedPattern::None,
                        );
                    }
                    // Fused shifted `add rd, rn, rm, lsl/lsr/asr #k` (100 units!) and `madd` (260 units!).
                    for &(slot, child_r, other_cost) in &[(0u8, ra, cb), (1u8, rb, ca)] {
                        if let Some(cls) = eg.classes.get(to_idx(child_r)) {
                            for &cn in cls.nodes.as_slice() {
                                match cn {
                                    MachENode::Binary(Op::Shl | Op::Lshr | Op::Ashr, sx, sk) => {
                                        let rsx = eg.uf.find_ro(sx);
                                        if rsx != cid
                                            && eg.class_const(sk).is_some_and(|k| k < u64::from(bits))
                                        {
                                            let total = other_cost
                                                .saturating_add(class_cost(best, rsx))
                                                .saturating_add(model.fused_alu);
                                            try_update_choice(
                                                &mut out,
                                                total,
                                                node,
                                                FusedPattern::One { slot, node: cn },
                                            );
                                        }
                                    }
                                    MachENode::Binary(Op::Mul, mx, my) => {
                                        let rmx = eg.uf.find_ro(mx);
                                        let rmy = eg.uf.find_ro(my);
                                        if rmx != cid && rmy != cid {
                                            let total = other_cost
                                                .saturating_add(class_cost(best, rmx))
                                                .saturating_add(class_cost(best, rmy))
                                                .saturating_add(model.madd);
                                            try_update_choice(
                                                &mut out,
                                                total,
                                                node,
                                                FusedPattern::One { slot, node: cn },
                                            );
                                        }
                                    }
                                    MachENode::Var(..) | MachENode::Const(..)
                                    | MachENode::Unary(..) | MachENode::Zext(..)
                                    | MachENode::Binary(..) | MachENode::Icmp(..)
                                    | MachENode::Select(..) => {}
                                }
                            }
                        }
                    }
                }
                MachineOp::Sub => {
                    if const_b.is_some_and(|v| v <= 4095) {
                        try_update_choice(
                            &mut out,
                            ca.saturating_add(model.simple_alu),
                            node,
                            FusedPattern::None,
                        );
                    }
                    // Fused shifted `sub rd, rn, rm, lsl/lsr/asr #k` (100 units!) and `msub` (260 units!) on RHS.
                    if let Some(cls) = eg.classes.get(to_idx(rb)) {
                        for &cn in cls.nodes.as_slice() {
                            match cn {
                                MachENode::Binary(Op::Shl | Op::Lshr | Op::Ashr, sx, sk) => {
                                    let rsx = eg.uf.find_ro(sx);
                                    if rsx != cid
                                        && eg.class_const(sk).is_some_and(|k| k < u64::from(bits))
                                    {
                                        let total = ca
                                            .saturating_add(class_cost(best, rsx))
                                            .saturating_add(model.fused_alu);
                                        try_update_choice(
                                            &mut out,
                                            total,
                                            node,
                                            FusedPattern::One { slot: 1, node: cn },
                                        );
                                    }
                                }
                                MachENode::Binary(Op::Mul, mx, my) => {
                                    let rmx = eg.uf.find_ro(mx);
                                    let rmy = eg.uf.find_ro(my);
                                    if rmx != cid && rmy != cid {
                                        let total = ca
                                            .saturating_add(class_cost(best, rmx))
                                            .saturating_add(class_cost(best, rmy))
                                            .saturating_add(model.madd);
                                        try_update_choice(
                                            &mut out,
                                            total,
                                            node,
                                            FusedPattern::One { slot: 1, node: cn },
                                        );
                                    }
                                }
                                MachENode::Var(..) | MachENode::Const(..) | MachENode::Unary(..)
                                | MachENode::Zext(..) | MachENode::Binary(..)
                                | MachENode::Icmp(..) | MachENode::Select(..) => {}
                            }
                        }
                    }
                }
                MachineOp::And | MachineOp::Or | MachineOp::Xor => {
                    // Logical bitmask immediate (`and`/`orr`/`eor rd, rn, #bitmask`): 0 extra const cost!
                    if const_b.is_some_and(|v| AppleM5PortModel::is_bitmask_imm(v, bits)) {
                        try_update_choice(
                            &mut out,
                            ca.saturating_add(model.simple_alu),
                            node,
                            FusedPattern::None,
                        );
                    }
                    if const_a.is_some_and(|v| AppleM5PortModel::is_bitmask_imm(v, bits)) {
                        try_update_choice(
                            &mut out,
                            cb.saturating_add(model.simple_alu),
                            node,
                            FusedPattern::None,
                        );
                    }
                    // Fused `bic`/`orn`/`eon` (`op(a, not(b))`) AND shifted/rotated logic
                    // (`and/orr/eor rd, rn, rm, lsl/lsr/asr/ror #k`): 100 units single cycle!
                    for &(slot, child_r, other_cost) in &[(0u8, ra, cb), (1u8, rb, ca)] {
                        if let Some(cls) = eg.classes.get(to_idx(child_r)) {
                            for &cn in cls.nodes.as_slice() {
                                match cn {
                                    MachENode::Unary(Op::Not, nx) => {
                                        let rnx = eg.uf.find_ro(nx);
                                        if rnx != cid {
                                            let total = other_cost
                                                .saturating_add(class_cost(best, rnx))
                                                .saturating_add(model.fused_alu);
                                            try_update_choice(
                                                &mut out,
                                                total,
                                                node,
                                                FusedPattern::One { slot, node: cn },
                                            );
                                        }
                                    }
                                    MachENode::Binary(
                                        Op::Shl | Op::Lshr | Op::Ashr | Op::Rotr,
                                        sx,
                                        sk,
                                    ) => {
                                        let rsx = eg.uf.find_ro(sx);
                                        if rsx != cid
                                            && eg.class_const(sk).is_some_and(|k| k < u64::from(bits))
                                        {
                                            let total = other_cost
                                                .saturating_add(class_cost(best, rsx))
                                                .saturating_add(model.fused_alu);
                                            try_update_choice(
                                                &mut out,
                                                total,
                                                node,
                                                FusedPattern::One { slot, node: cn },
                                            );
                                        }
                                    }
                                    MachENode::Var(..) | MachENode::Const(..)
                                    | MachENode::Unary(..) | MachENode::Zext(..)
                                    | MachENode::Binary(..) | MachENode::Icmp(..)
                                    | MachENode::Select(..) => {}
                                }
                            }
                        }
                    }
                    // Fused `ubfx` (`(x >> lsb) & ((1 << width) - 1)`): 100 units single instruction!
                    if op == Op::And {
                        for &(slot, shift_r, mask_val) in &[(0u8, ra, const_b), (1u8, rb, const_a)] {
                            if mask_val.is_some_and(|m| AppleM5PortModel::is_low_bitmask(m, bits)) {
                                if let Some(cls) = eg.classes.get(to_idx(shift_r)) {
                                    for &cn in cls.nodes.as_slice() {
                                        if let MachENode::Binary(Op::Lshr, sx, sk) = cn {
                                            let rsx = eg.uf.find_ro(sx);
                                            if rsx != cid
                                                && eg.class_const(sk).is_some_and(|k| k < u64::from(bits))
                                            {
                                                let total = class_cost(best, rsx)
                                                    .saturating_add(model.fused_alu);
                                                try_update_choice(
                                                    &mut out,
                                                    total,
                                                    node,
                                                    FusedPattern::One { slot, node: cn },
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    // Fused `extr` (`(x >> k) | (y << (W - k))` for `x != y`) and `bfxil`
                    // (`(x & !mask) | (y & mask)` for low bitmask `mask`): 100 units single cycle!
                    // Note: `x == y` is intentionally excluded from `extr` so canonical single-op
                    // `Op::Rotr(x, k)` (100) strictly beats `(x >> k) | (x << (W - k))` (200).
                    if op == Op::Or {
                        if let (Some(cls_a), Some(cls_b)) =
                            (eg.classes.get(to_idx(ra)), eg.classes.get(to_idx(rb)))
                        {
                            let width_mask = mask_of(bits);
                            for &an in child_candidates(cls_a.nodes.as_slice()) {
                                for &bn in child_candidates(cls_b.nodes.as_slice()) {
                                    let extr_pair = opposite_shifts(an, bn);
                                    if let Some((x, k1, y, k2)) = extr_pair {
                                        let rx = eg.uf.find_ro(x);
                                        let ry = eg.uf.find_ro(y);
                                        if rx != ry && rx != cid && ry != cid {
                                            if let (Some(v1), Some(v2)) =
                                                (eg.class_const(k1), eg.class_const(k2))
                                            {
                                                if v1 > 0 && v2 > 0 && v1.saturating_add(v2) == u64::from(bits) {
                                                    let total = class_cost(best, rx)
                                                        .saturating_add(class_cost(best, ry))
                                                        .saturating_add(model.fused_alu);
                                                    try_update_choice(
                                                        &mut out,
                                                        total,
                                                        node,
                                                        FusedPattern::Two { left: an, right: bn },
                                                    );
                                                }
                                            }
                                        }
                                    }
                                    if let (
                                        MachENode::Binary(Op::And, x1, x2),
                                        MachENode::Binary(Op::And, y1, y2),
                                    ) = (an, bn)
                                    {
                                        let mx = if let Some(c) = eg.class_const(x2) {
                                            Some((eg.uf.find_ro(x1), c))
                                        } else if let Some(c) = eg.class_const(x1) {
                                            Some((eg.uf.find_ro(x2), c))
                                        } else {
                                            None
                                        };
                                        let my = if let Some(c) = eg.class_const(y2) {
                                            Some((eg.uf.find_ro(y1), c))
                                        } else if let Some(c) = eg.class_const(y1) {
                                            Some((eg.uf.find_ro(y2), c))
                                        } else {
                                            None
                                        };
                                        if let (Some((rx, cmx)), Some((ry, cmy))) = (mx, my) {
                                            if rx != cid && ry != cid && (cmx ^ cmy) == width_mask && (AppleM5PortModel::is_low_bitmask(cmx, bits)
                                                || AppleM5PortModel::is_low_bitmask(cmy, bits))
                                            {
                                                let total = class_cost(best, rx)
                                                    .saturating_add(class_cost(best, ry))
                                                    .saturating_add(model.fused_alu);
                                                try_update_choice(
                                                    &mut out,
                                                    total,
                                                    node,
                                                    FusedPattern::Two { left: an, right: bn },
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                MachineOp::Shl | MachineOp::Lshr | MachineOp::Ashr | MachineOp::Rotr => {
                    // Immediate shift/rotate (`lsl`/`lsr`/`asr`/`ror #k`): shift constant costs 0!
                    if const_b.is_some() {
                        try_update_choice(
                            &mut out,
                            ca.saturating_add(model.simple_alu),
                            node,
                            FusedPattern::None,
                        );
                    }
                }
                MachineOp::Iconst | MachineOp::IconstWide | MachineOp::Mul | MachineOp::Neg | MachineOp::Udiv | MachineOp::Sdiv | MachineOp::Urem
                | MachineOp::Srem | MachineOp::Not | MachineOp::Rotl | MachineOp::Umulhi | MachineOp::Smulhi | MachineOp::Umin | MachineOp::Umax
                | MachineOp::Smin | MachineOp::Smax | MachineOp::Clz | MachineOp::Ctz | MachineOp::Popcnt | MachineOp::Bswap | MachineOp::Bitrev
                | MachineOp::Icmp | MachineOp::Select | MachineOp::Zext | MachineOp::Other => {}
            }
        }
    }

    out
}

/// Computes minimum M5-port-cost [`BestChoice`] for every active e-class via bounded Bellman-Ford.
fn extract_best<'a, A: Allocator + Copy>(
    eg: &MachEGraph<'_, A>,
    limit_classes: usize,
    model: &AppleM5PortModel,
    wave_alloc: Alloc<'a>,
) -> GuardedVec<'a, Option<BestChoice>> {
    let n = limit_classes.min(eg.classes.len());
    let mut best = scratch_filled(n, None, wave_alloc);

    for _ in 0..16 {
        let mut changed = false;
        for cid in 0..n {
            let cid_e = to_u32(cid);
            if eg.uf.find_ro(cid_e) != cid_e {
                continue;
            }
            let Some(cls) = eg.classes.get(cid) else {
                continue;
            };
            let bits = cls.bits;
            let mut cur = best.get(cid).copied().flatten();
            for &node in cls.nodes.as_slice() {
                if let Some(cand) = evaluate_m5_node(eg, cid_e, node, bits, best.as_slice(), model) {
                    let is_better = match cur {
                        None => true,
                        Some(prev) => cand.cost < prev.cost,
                    };
                    if is_better {
                        cur = Some(cand);
                        changed = true;
                    }
                }
            }
            set_at(&mut best, cid, cur);
        }
        if !changed {
            break;
        }
    }

    best
}

// ============================================================================
// Joint AArch64 Equality Saturation Rules (`saturate_round`)
// ============================================================================

/// Exact Granlund-Montgomery unsigned division magic multiplier `(magic, post_shift)` for small
/// divisors `c` where `umulhi(x, magic) >> post_shift == x / c` holds identically for all `2^bits`
/// unsigned inputs.
#[inline]
const fn udiv_exact_magic(c: u64, bits: u32) -> Option<(u64, u64)> {
    match (bits, c) {
        (64, 3) => Some((0xAAAA_AAAA_AAAA_AAAB, 1)),
        (64, 5) => Some((0xCCCC_CCCC_CCCC_CCCD, 2)),
        (64, 10) => Some((0xCCCC_CCCC_CCCC_CCCD, 3)),
        (32, 3) => Some((0xAAAA_AAAB, 1)),
        (32, 5) => Some((0xCCCC_CCCD, 2)),
        (32, 10) => Some((0xCCCC_CCCD, 3)),
        _ => None,
    }
}

/// Limit optional pattern discovery to 16 witnesses per operand (256 pairs).
/// Every parent still participates in saturation and cost extraction.
#[inline]
fn child_candidates(nodes: &[MachENode]) -> &[MachENode] {
    nodes.get(..16).unwrap_or(nodes)
}

/// Runs one deterministic round of AArch64-aware equality saturation rules over `eg`.
fn saturate_round<A: Allocator + Copy>(eg: &mut MachEGraph<'_, A>) -> u32 {
    if eg.at_budget() {
        return 0;
    }
    let mut unions = scratch_vec(0, eg.classes.1);
    let num_classes = eg.classes.len();

    // Unions are deferred until the round ends. Newly added classes cannot
    // be children of existing nodes, so share one immutable snapshot.
    let node_cap = to_idx(eg.total_nodes).min(usize::MAX / 2 / core::mem::size_of::<MachENode>());
    let mut nodes = scratch_vec(node_cap, eg.classes.1);
    let offset_cap = num_classes.saturating_add(1).min(usize::MAX / 2 / core::mem::size_of::<usize>());
    let mut offsets = scratch_vec(offset_cap, eg.classes.1);
    offsets.push(0usize);
    for class in eg.classes.as_slice() {
        with alloc = eg.classes.1 { nodes.extend_from_slice(class.nodes.as_slice()) };
        offsets.push(nodes.len());
    }
    let class_nodes = |id: EId| {
        offsets.get(to_idx(id)..).and_then(|bounds| {
            let [lo, hi, ..] = bounds else { return None };
            nodes.get(*lo..*hi)
        }).unwrap_or(&[])
    };

    for cid in 0..num_classes {
        if eg.at_budget() {
            break;
        }
        let cid_e = to_u32(cid);
        if eg.uf.find(cid_e) != cid_e {
            continue;
        }
        let Some((ty, bits)) = eg.classes.get(cid).map(|c| (c.ty, c.bits)) else {
            continue;
        };
        let mask = mask_of(bits);

        for &node in class_nodes(cid_e) {
            if eg.at_budget() {
                break;
            }
            match node {
                MachENode::Var(_) | MachENode::Const(_) => {}
                MachENode::Unary(op, a) => {
                    let ra = eg.uf.find(a);
                    // Constant fold unary op.
                    if let Some(value) = eg.class_const(ra).and_then(|ca| unary(op, u128::from(ca), bits)) {
                        let res = trunc_u64(value) & mask;
                        if let Some(c_id) = eg.add(MachENode::Const(res), ty, bits) {
                            unions.push((cid_e, c_id));
                        }
                    }
                    for &in_node in child_candidates(class_nodes(ra)) {
                        if eg.at_budget() {
                            break;
                        }
                        match (machine_op(op), in_node) {
                            // Involutions: `not(not(x)) -> x`, `neg(neg(x)) -> x`.
                            (MachineOp::Not, MachENode::Unary(Op::Not, x))
                            | (MachineOp::Neg, MachENode::Unary(Op::Neg, x)) => {
                                unions.push((cid_e, x));
                            }
                            // `neg(sub(a, b)) -> sub(b, a)`.
                            (MachineOp::Neg, MachENode::Binary(Op::Sub, x, y)) => {
                                if let Some(s) = eg.add(MachENode::Binary(Op::Sub, y, x), ty, bits) {
                                    unions.push((cid_e, s));
                                }
                            }
                            // `not(icmp(cond, x, y)) -> icmp(invert(cond), x, y)` on `i1`.
                            (MachineOp::Not, MachENode::Icmp(cond, x, y)) if ty == Ty::I1 => {
                                if let Some(inv) =
                                    eg.add(MachENode::Icmp(cond.invert(), x, y), ty, bits)
                                {
                                    unions.push((cid_e, inv));
                                }
                            }
                            // `not(xor(x, y)) -> xor(x, not(y))` (exposes `eon`!).
                            (MachineOp::Not, MachENode::Binary(Op::Xor, x, y)) => {
                                if let Some(e) = eg.add(MachENode::Unary(Op::Not, y), ty, bits)
                                    .and_then(|ny| eg.add(MachENode::Binary(Op::Xor, x, ny), ty, bits))
                                {
                                    unions.push((cid_e, e));
                                }
                            }
                            (
                                MachineOp::Iconst | MachineOp::IconstWide | MachineOp::Add | MachineOp::Sub | MachineOp::Mul
                                | MachineOp::Neg | MachineOp::Udiv | MachineOp::Sdiv | MachineOp::Urem | MachineOp::Srem | MachineOp::And
                                | MachineOp::Or | MachineOp::Xor | MachineOp::Not | MachineOp::Shl | MachineOp::Lshr | MachineOp::Ashr
                                | MachineOp::Rotl | MachineOp::Rotr | MachineOp::Umulhi | MachineOp::Smulhi | MachineOp::Umin
                                | MachineOp::Umax | MachineOp::Smin | MachineOp::Smax | MachineOp::Clz | MachineOp::Ctz
                                | MachineOp::Popcnt | MachineOp::Bswap | MachineOp::Bitrev | MachineOp::Icmp | MachineOp::Select
                                | MachineOp::Zext | MachineOp::Other,
                                MachENode::Var(..) | MachENode::Const(..) | MachENode::Unary(..)
                                | MachENode::Zext(..) | MachENode::Binary(..)
                                | MachENode::Icmp(..) | MachENode::Select(..),
                            ) => {}
                        }
                    }
                }
                MachENode::Zext(a) => {
                    let ra = eg.uf.find(a);
                    if let Some(ca) = eg.class_const(ra) {
                        if let Some(c_id) = eg.add(MachENode::Const(ca & mask), ty, bits) {
                            unions.push((cid_e, c_id));
                        }
                    }
                }
                MachENode::Icmp(cond, a, b) => {
                    let ra = eg.uf.find(a);
                    let rb = eg.uf.find(b);
                    let op_bits = eg.class_ty_bits(ra).map_or(bits, |(_, ob)| ob);
                    if let (Some(ca), Some(cb)) = (eg.class_const(ra), eg.class_const(rb)) {
                        let res = if compare(cond, u128::from(ca), u128::from(cb), op_bits) {
                            1u64
                        } else {
                            0u64
                        };
                        if let Some(c_id) = eg.add(MachENode::Const(res), Ty::I1, 1) {
                            unions.push((cid_e, c_id));
                        }
                    } else if ra == rb {
                        let res = match cond {
                            IntCond::Eq | IntCond::Ule | IntCond::Uge | IntCond::Sle | IntCond::Sge => {
                                1u64
                            }
                            IntCond::Ne | IntCond::Ult | IntCond::Ugt | IntCond::Slt | IntCond::Sgt => {
                                0u64
                            }
                        };
                        if let Some(c_id) = eg.add(MachENode::Const(res), Ty::I1, 1) {
                            unions.push((cid_e, c_id));
                        }
                    }
                }
                MachENode::Select(c_id, t_id, f_id) => {
                    let rc = eg.uf.find(c_id);
                    let rt = eg.uf.find(t_id);
                    let rf = eg.uf.find(f_id);

                    // Constant condition or equal branches.
                    if let Some(cv) = eg.class_const(rc) {
                        unions.push((cid_e, if (cv & 1) != 0 { rt } else { rf }));
                    } else if rt == rf {
                        unions.push((cid_e, rt));
                    } else {
                        // `Select(c, 1, 0) -> Zext(c)`.
                        if eg.class_const(rt) == Some(1) && eg.class_const(rf) == Some(0) {
                            if let Some(zx) = eg.add(MachENode::Zext(rc), ty, bits) {
                                unions.push((cid_e, zx));
                            }
                        }
                        // `Select(c, x + 1, x) <-> Add(x, Zext(c))` (lets M5 cost model choose `csinc` vs `add+zext`).
                        for &tn in child_candidates(class_nodes(rt)) {
                            if let MachENode::Binary(Op::Add, x, y) = tn {
                                let rx = eg.uf.find(x);
                                let ry = eg.uf.find(y);
                                let is_inc_rf = (rx == rf && eg.class_const(ry) == Some(1))
                                    || (ry == rf && eg.class_const(rx) == Some(1));
                                if is_inc_rf {
                                    if let Some(sum) = eg.add(MachENode::Zext(rc), ty, bits)
                                        .and_then(|zx| eg.add(MachENode::Binary(Op::Add, rf, zx), ty, bits))
                                    {
                                        unions.push((cid_e, sum));
                                    }
                                }
                            }
                        }

                        // Inspect condition class for `Not(c)` and `Icmp(cond, a, b)` -> `smin`/`smax`/`umin`/`umax`!
                        for &cn in child_candidates(class_nodes(rc)) {
                            if eg.at_budget() {
                                break;
                            }
                            match cn {
                                MachENode::Unary(Op::Not, inner_c) => {
                                    if let Some(swapped) =
                                        eg.add(MachENode::Select(inner_c, rf, rt), ty, bits)
                                    {
                                        unions.push((cid_e, swapped));
                                    }
                                }
                                MachENode::Icmp(cond, a, b) => {
                                    let ra = eg.uf.find(a);
                                    let rb = eg.uf.find(b);
                                    // Direct ordering: `Select(cmp(a, b), a, b)` or `Select(cmp(a, b), b, a)`.
                                    if (rt == ra && rf == rb) || (rt == rb && rf == ra) {
                                        let direct = rt == ra;
                                        match cond {
                                            IntCond::Eq => {
                                                // If `a == b`, both arms equal `rf`.
                                                unions.push((cid_e, rf));
                                            }
                                            IntCond::Ne => {
                                                // If `a != b`, choose `rt`; if `a == b`, `rt == rf`.
                                                unions.push((cid_e, rt));
                                            }
                                            IntCond::Slt | IntCond::Sle => {
                                                let mm = if direct { Op::Smin } else { Op::Smax };
                                                if let Some(n) =
                                                    eg.add(MachENode::Binary(mm, ra, rb), ty, bits)
                                                {
                                                    unions.push((cid_e, n));
                                                }
                                            }
                                            IntCond::Sgt | IntCond::Sge => {
                                                let mm = if direct { Op::Smax } else { Op::Smin };
                                                if let Some(n) =
                                                    eg.add(MachENode::Binary(mm, ra, rb), ty, bits)
                                                {
                                                    unions.push((cid_e, n));
                                                }
                                            }
                                            IntCond::Ult | IntCond::Ule => {
                                                let mm = if direct { Op::Umin } else { Op::Umax };
                                                if let Some(n) =
                                                    eg.add(MachENode::Binary(mm, ra, rb), ty, bits)
                                                {
                                                    unions.push((cid_e, n));
                                                }
                                            }
                                            IntCond::Ugt | IntCond::Uge => {
                                                let mm = if direct { Op::Umax } else { Op::Umin };
                                                if let Some(n) =
                                                    eg.add(MachENode::Binary(mm, ra, rb), ty, bits)
                                                {
                                                    unions.push((cid_e, n));
                                                }
                                            }
                                        }
                                    }
                                }
                                MachENode::Var(..) | MachENode::Const(..) | MachENode::Unary(..)
                                | MachENode::Zext(..) | MachENode::Binary(..)
                                | MachENode::Select(..) => {}
                            }
                        }
                    }
                }
                MachENode::Binary(op, a, b) => {
                    let ra = eg.uf.find(a);
                    let rb = eg.uf.find(b);
                    let ca = eg.class_const(ra);
                    let cb = eg.class_const(rb);

                    // 1. Exact constant folding via `blaze_lir::arith::binary`.
                    if let (Some(va), Some(vb)) = (ca, cb) {
                        if let Ok(res) = binary(op, u128::from(va), u128::from(vb), bits) {
                            if let Some(c_id) = eg.add(MachENode::Const(trunc_u64(res) & mask), ty, bits) {
                                unions.push((cid_e, c_id));
                            }
                        }
                    }

                    // 2. Local algebraic identities & strength reduction.
                    match machine_op(op) {
                        MachineOp::Add => {
                            if cb == Some(0) {
                                unions.push((cid_e, ra));
                            } else if ca == Some(0) {
                                unions.push((cid_e, rb));
                            } else if ra == rb {
                                if let Some(sh) = eg.add(MachENode::Const(1), ty, bits)
                                    .and_then(|one| eg.add(MachENode::Binary(Op::Shl, ra, one), ty, bits))
                                {
                                    unions.push((cid_e, sh));
                                }
                            }
                        }
                        MachineOp::Sub => {
                            if cb == Some(0) {
                                unions.push((cid_e, ra));
                            } else if ra == rb {
                                if let Some(z) = eg.add(MachENode::Const(0), ty, bits) {
                                    unions.push((cid_e, z));
                                }
                            } else if ca == Some(0) {
                                if let Some(neg) = eg.add(MachENode::Unary(Op::Neg, rb), ty, bits) {
                                    unions.push((cid_e, neg));
                                }
                            }
                        }
                        MachineOp::Mul => {
                            if ca == Some(0) || cb == Some(0) {
                                if let Some(z) = eg.add(MachENode::Const(0), ty, bits) {
                                    unions.push((cid_e, z));
                                }
                            } else if cb == Some(1) {
                                unions.push((cid_e, ra));
                            } else if ca == Some(1) {
                                unions.push((cid_e, rb));
                            } else {
                                let pair = if let Some(c) = cb {
                                    Some((ra, c))
                                } else if let Some(c) = ca {
                                    Some((rb, c))
                                } else {
                                    None
                                };
                                if let Some((x, c)) = pair {
                                    let neg_c = (0u64.wrapping_sub(c)) & mask;
                                    if c == mask {
                                        // `x * -1 -> neg(x)`
                                        if let Some(ng) = eg.add(MachENode::Unary(Op::Neg, x), ty, bits) {
                                            unions.push((cid_e, ng));
                                        }
                                    } else if c > 1 && c.is_power_of_two() {
                                        let k = c.trailing_zeros();
                                        if k < bits {
                                            if let Some(sh) = eg.add(MachENode::Const(u64::from(k)), ty, bits)
                                                .and_then(|kc| eg.add(MachENode::Binary(Op::Shl, x, kc), ty, bits))
                                            {
                                                unions.push((cid_e, sh));
                                            }
                                        }
                                    } else if c > 2 && (c - 1).is_power_of_two() {
                                        // `x * (2^k + 1) -> add(x, shl(x, k))` = ONE M5 `add_lsl` (100 units)!
                                        let k = (c - 1).trailing_zeros();
                                        if k < bits {
                                            if let Some(sum) = eg.add(MachENode::Const(u64::from(k)), ty, bits)
                                                .and_then(|kc| eg.add(MachENode::Binary(Op::Shl, x, kc), ty, bits))
                                                .and_then(|sh| eg.add(MachENode::Binary(Op::Add, x, sh), ty, bits))
                                            {
                                                unions.push((cid_e, sum));
                                            }
                                        }
                                    } else if c >= 7 && c < u64::MAX && (c + 1).is_power_of_two() {
                                        // `x * (2^k - 1) -> sub(shl(x, k), x)` (200 units vs `mul` 260)!
                                        let k = (c + 1).trailing_zeros();
                                        if k < bits {
                                            if let Some(diff) = eg.add(MachENode::Const(u64::from(k)), ty, bits)
                                                .and_then(|kc| eg.add(MachENode::Binary(Op::Shl, x, kc), ty, bits))
                                                .and_then(|sh| eg.add(MachENode::Binary(Op::Sub, sh, x), ty, bits))
                                            {
                                                unions.push((cid_e, diff));
                                            }
                                        }
                                    } else if neg_c >= 7
                                        && neg_c < u64::MAX
                                        && (neg_c + 1).is_power_of_two()
                                    {
                                        // `x * -(2^k - 1) -> sub(x, shl(x, k))` = ONE M5 `sub_lsl` (100 units)!
                                        let k = (neg_c + 1).trailing_zeros();
                                        if k < bits {
                                            if let Some(diff) = eg.add(MachENode::Const(u64::from(k)), ty, bits)
                                                .and_then(|kc| eg.add(MachENode::Binary(Op::Shl, x, kc), ty, bits))
                                                .and_then(|sh| eg.add(MachENode::Binary(Op::Sub, x, sh), ty, bits))
                                            {
                                                unions.push((cid_e, diff));
                                            }
                                        }
                                    } else if c > 4 && (c & 1) == 0 {
                                        // `x * ((2^k + 1) << m)` e.g. 6, 10, 12, 18, 20, 24, 36 -> `(x + (x << k)) << m`
                                        let m = c.trailing_zeros();
                                        let odd = c >> m;
                                        if odd > 2 && (odd - 1).is_power_of_two() {
                                            let k = (odd - 1).trailing_zeros();
                                            if k < bits && m < bits {
                                                if let (Some(kc), Some(mc)) = (
                                                    eg.add(MachENode::Const(u64::from(k)), ty, bits),
                                                    eg.add(MachENode::Const(u64::from(m)), ty, bits),
                                                )
                                                {
                                                    if let Some(sh2) = eg.add(MachENode::Binary(Op::Shl, x, kc), ty, bits)
                                                        .and_then(|sh1| eg.add(MachENode::Binary(Op::Add, x, sh1), ty, bits))
                                                        .and_then(|sum| eg.add(MachENode::Binary(Op::Shl, sum, mc), ty, bits))
                                                    {
                                                        unions.push((cid_e, sh2));
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        MachineOp::Udiv => {
                            if let Some(c) = cb {
                                if c == 1 {
                                    unions.push((cid_e, ra));
                                } else if c > 1 && c.is_power_of_two() {
                                    let k = c.trailing_zeros();
                                    if k < bits {
                                        if let Some(sh) = eg.add(MachENode::Const(u64::from(k)), ty, bits)
                                            .and_then(|kc| eg.add(MachENode::Binary(Op::Lshr, ra, kc), ty, bits))
                                        {
                                            unions.push((cid_e, sh));
                                        }
                                    }
                                } else if let Some((magic, shift)) = udiv_exact_magic(c, bits) {
                                    if let (Some(mc), Some(sc)) = (
                                        eg.add(MachENode::Const(magic), ty, bits),
                                        eg.add(MachENode::Const(shift), ty, bits),
                                    )
                                    {
                                        if let Some(q) = eg.add(MachENode::Binary(Op::Umulhi, ra, mc), ty, bits)
                                            .and_then(|hi| eg.add(MachENode::Binary(Op::Lshr, hi, sc), ty, bits))
                                        {
                                            unions.push((cid_e, q));
                                        }
                                    }
                                }
                            }
                        }
                        MachineOp::Urem => {
                            if let Some(c) = cb {
                                if c == 1 {
                                    if let Some(z) = eg.add(MachENode::Const(0), ty, bits) {
                                        unions.push((cid_e, z));
                                    }
                                } else if c > 1 && c.is_power_of_two() {
                                    if let Some(and) = eg.add(MachENode::Const(c - 1), ty, bits)
                                        .and_then(|mc| eg.add(MachENode::Binary(Op::And, ra, mc), ty, bits))
                                    {
                                        unions.push((cid_e, and));
                                    }
                                }
                            }
                        }
                        MachineOp::Sdiv => {
                            if cb == Some(1) {
                                unions.push((cid_e, ra));
                            }
                        }
                        MachineOp::Srem => {
                            if cb == Some(1) {
                                if let Some(z) = eg.add(MachENode::Const(0), ty, bits) {
                                    unions.push((cid_e, z));
                                }
                            }
                        }
                        MachineOp::And => {
                            if ca == Some(0) || cb == Some(0) {
                                if let Some(z) = eg.add(MachENode::Const(0), ty, bits) {
                                    unions.push((cid_e, z));
                                }
                            } else if ra == rb || cb == Some(mask) {
                                unions.push((cid_e, ra));
                            } else if ca == Some(mask) {
                                unions.push((cid_e, rb));
                            }
                        }
                        MachineOp::Or => {
                            if ca == Some(mask) || cb == Some(mask) {
                                if let Some(m) = eg.add(MachENode::Const(mask), ty, bits) {
                                    unions.push((cid_e, m));
                                }
                            } else if ra == rb || cb == Some(0) {
                                unions.push((cid_e, ra));
                            } else if ca == Some(0) {
                                unions.push((cid_e, rb));
                            }
                        }
                        MachineOp::Xor => {
                            if ra == rb {
                                if let Some(z) = eg.add(MachENode::Const(0), ty, bits) {
                                    unions.push((cid_e, z));
                                }
                            } else if cb == Some(0) {
                                unions.push((cid_e, ra));
                            } else if ca == Some(0) {
                                unions.push((cid_e, rb));
                            } else if cb == Some(mask) {
                                // `b ^ -1 -> Not(b)` (unlocks AArch64 `bic`/`orn`/`eon`!)
                                if let Some(nt) = eg.add(MachENode::Unary(Op::Not, ra), ty, bits) {
                                    unions.push((cid_e, nt));
                                }
                            } else if ca == Some(mask) {
                                if let Some(nt) = eg.add(MachENode::Unary(Op::Not, rb), ty, bits) {
                                    unions.push((cid_e, nt));
                                }
                            }
                        }
                        MachineOp::Shl | MachineOp::Lshr | MachineOp::Ashr | MachineOp::Rotr => {
                            if let Some(sh) = cb {
                                if (sh % u64::from(bits)) == 0 {
                                    unions.push((cid_e, ra));
                                }
                            }
                        }
                        MachineOp::Rotl => {
                            if let Some(sh) = cb {
                                let k = sh % u64::from(bits);
                                if k == 0 {
                                    unions.push((cid_e, ra));
                                } else {
                                    // AArch64 has native `ror`, not `rol`: `rotl(x, k) -> rotr(x, W - k)`.
                                    let rk = u64::from(bits) - k;
                                    if let Some(rr) = eg.add(MachENode::Const(rk), ty, bits)
                                        .and_then(|rkc| eg.add(MachENode::Binary(Op::Rotr, ra, rkc), ty, bits))
                                    {
                                        unions.push((cid_e, rr));
                                    }
                                }
                            }
                        }
                        MachineOp::Smin | MachineOp::Smax | MachineOp::Umin | MachineOp::Umax => {
                            if ra == rb {
                                unions.push((cid_e, ra));
                            }
                        }
                        MachineOp::Iconst | MachineOp::IconstWide | MachineOp::Neg | MachineOp::Not | MachineOp::Umulhi
                        | MachineOp::Smulhi | MachineOp::Clz | MachineOp::Ctz | MachineOp::Popcnt | MachineOp::Bswap | MachineOp::Bitrev
                        | MachineOp::Icmp | MachineOp::Select | MachineOp::Zext | MachineOp::Other => {}
                    }

                    // 3. Structural multi-node AArch64 machine rewrites.
                    let a_nodes = child_candidates(class_nodes(ra));
                    let b_nodes = child_candidates(class_nodes(rb));

                    // 3a. Rotate discovery: `(x >> k1) |/^/+ (x << k2)` where `k1 + k2 == bits` -> `Rotr(x, k1)`!
                    if matches!(op, Op::Or | Op::Xor | Op::Add) {
                        for &an in a_nodes {
                            if eg.at_budget() {
                                break;
                            }
                            for &bn in b_nodes {
                                let rot_pair = opposite_shifts(an, bn);
                                if let Some((x1, k1, x2, k2)) = rot_pair {
                                    let rx1 = eg.uf.find(x1);
                                    let rx2 = eg.uf.find(x2);
                                    if rx1 == rx2 {
                                        if let (Some(v1), Some(v2)) =
                                            (eg.class_const(k1), eg.class_const(k2))
                                        {
                                            if v1 > 0 && v2 > 0 && v1.saturating_add(v2) == u64::from(bits) {
                                                if let Some(rot) = eg.add(MachENode::Const(v1), ty, bits)
                                                    .and_then(|kc| eg.add(MachENode::Binary(Op::Rotr, rx1, kc), ty, bits))
                                                {
                                                    unions.push((cid_e, rot));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }

                    // 3b. Associative constant folding + shifted/rotated operand reassociation
                    //     for `Add`, `Xor`, `And`, `Or`, `Mul`.
                    if matches!(op, Op::Add | Op::Xor | Op::And | Op::Or | Op::Mul) {
                        // `(x op c1) op c2 -> x op (c1 op c2)`.
                        for &(inner_nodes, outer_c) in &[(a_nodes, cb), (b_nodes, ca)] {
                            if let Some(c2) = outer_c {
                                for &in_n in inner_nodes {
                                    if eg.at_budget() {
                                        break;
                                    }
                                    if let MachENode::Binary(iop, x, y) = in_n {
                                        if iop == op {
                                            let rx = eg.uf.find(x);
                                            let ry = eg.uf.find(y);
                                            let folded = if let Some(c1) = eg.class_const(ry) {
                                                Some((rx, c1))
                                            } else if let Some(c1) = eg.class_const(rx) {
                                                Some((ry, c1))
                                            } else {
                                                None
                                            };
                                            if let Some((var_e, c1)) = folded {
                                                if let Ok(c12) =
                                                    binary(op, u128::from(c1), u128::from(c2), bits)
                                                {
                                                    if let Some(re) = eg.add(MachENode::Const(trunc_u64(c12) & mask), ty, bits)
                                                        .and_then(|c_id| eg.add(MachENode::Binary(op, var_e, c_id), ty, bits))
                                                    {
                                                        unions.push((cid_e, re));
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }

                        // Reassociate shifted/rotated operand to outer RHS so `add+lsl` / `eor+ror` fuses!
                        // `(a op shift(b, k)) op c -> (a op c) op shift(b, k)`.
                        if matches!(op, Op::Add | Op::Xor | Op::Or | Op::And) {
                            for &(inner_nodes, other_r) in &[(a_nodes, rb), (b_nodes, ra)] {
                                for &in_n in inner_nodes {
                                    if eg.at_budget() {
                                        break;
                                    }
                                    if let MachENode::Binary(iop, x, y) = in_n {
                                        if iop == op {
                                            let rx = eg.uf.find(x);
                                            let ry = eg.uf.find(y);
                                            let x_has_shift = has_const_shift_or_rot(eg, rx, op);
                                            let y_has_shift = has_const_shift_or_rot(eg, ry, op);
                                            if y_has_shift && !x_has_shift {
                                                if let Some(re) = eg.add(MachENode::Binary(op, rx, other_r), ty, bits)
                                                    .and_then(|ac| eg.add(MachENode::Binary(op, ac, ry), ty, bits))
                                                {
                                                    unions.push((cid_e, re));
                                                }
                                            } else if x_has_shift && !y_has_shift {
                                                if let Some(re) = eg.add(MachENode::Binary(op, ry, other_r), ty, bits)
                                                    .and_then(|ac| eg.add(MachENode::Binary(op, ac, rx), ty, bits))
                                                {
                                                    unions.push((cid_e, re));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }

                    // 3c. Op-specific structural rewrites.
                    match machine_op(op) {
                        MachineOp::Add => {
                            // `Add(Not(x), 1) -> Neg(x)`.
                            if cb == Some(1) {
                                for &an in a_nodes {
                                    if let MachENode::Unary(Op::Not, x) = an {
                                        if let Some(ng) =
                                            eg.add(MachENode::Unary(Op::Neg, x), ty, bits)
                                        {
                                            unions.push((cid_e, ng));
                                        }
                                    }
                                }
                            }
                            if ca == Some(1) {
                                for &bn in b_nodes {
                                    if let MachENode::Unary(Op::Not, x) = bn {
                                        if let Some(ng) =
                                            eg.add(MachENode::Unary(Op::Neg, x), ty, bits)
                                        {
                                            unions.push((cid_e, ng));
                                        }
                                    }
                                }
                            }
                            // `Add(x, Zext(c)) <-> Select(c, x + 1, x)` (exposes AArch64 `csinc`!).
                            for &(z_nodes, base_r) in &[(b_nodes, ra), (a_nodes, rb)] {
                                for &zn in z_nodes {
                                    if let MachENode::Zext(c_i1) = zn {
                                        if eg.class_ty_bits(c_i1) == Some((Ty::I1, 1)) {
                                            if let Some(sel) = eg.add(MachENode::Const(1), ty, bits)
                                                .and_then(|one| eg.add(MachENode::Binary(Op::Add, base_r, one), ty, bits))
                                                .and_then(|inc| eg.add(MachENode::Select(c_i1, inc, base_r), ty, bits))
                                            {
                                                unions.push((cid_e, sel));
                                            }
                                        }
                                    }
                                }
                            }
                            // Cancellation: `(x - y) + y -> x`.
                            for &an in a_nodes {
                                if let MachENode::Binary(Op::Sub, x, y) = an {
                                    if eg.uf.find(y) == rb {
                                        unions.push((cid_e, x));
                                    }
                                }
                            }
                            for &bn in b_nodes {
                                if let MachENode::Binary(Op::Sub, x, y) = bn {
                                    if eg.uf.find(y) == ra {
                                        unions.push((cid_e, x));
                                    }
                                }
                            }
                            // Distributive factoring: `(x * c) + (y * c) -> (x + y) * c`, `(x << k) + (y << k) -> (x + y) << k`.
                            factor_add_sub(eg, cid_e, Op::Add, a_nodes, b_nodes, ty, bits, &mut unions);
                        }
                        MachineOp::Sub => {
                            // Cancellation: `(x + y) - y -> x`, `x - (x - y) -> y`.
                            for &an in a_nodes {
                                if let MachENode::Binary(Op::Add, x, y) = an {
                                    if eg.uf.find(y) == rb {
                                        unions.push((cid_e, x));
                                    } else if eg.uf.find(x) == rb {
                                        unions.push((cid_e, y));
                                    }
                                }
                            }
                            for &bn in b_nodes {
                                if let MachENode::Binary(Op::Sub, x, y) = bn {
                                    if eg.uf.find(x) == ra {
                                        unions.push((cid_e, y));
                                    }
                                }
                            }
                            factor_add_sub(eg, cid_e, Op::Sub, a_nodes, b_nodes, ty, bits, &mut unions);
                        }
                        MachineOp::And => {
                            // De Morgan: `(!x) & (!y) -> !(x | y)`.
                            for &an in a_nodes {
                                if let MachENode::Unary(Op::Not, x) = an {
                                    let rx = eg.uf.find(x);
                                    if rx == rb {
                                        if let Some(z) = eg.add(MachENode::Const(0), ty, bits) {
                                            unions.push((cid_e, z));
                                        }
                                    }
                                    for &bn in b_nodes {
                                        if let MachENode::Unary(Op::Not, y) = bn {
                                            if let Some(not_or) = eg.add(MachENode::Binary(Op::Or, x, y), ty, bits)
                                                .and_then(|or_xy| eg.add(MachENode::Unary(Op::Not, or_xy), ty, bits))
                                            {
                                                unions.push((cid_e, not_or));
                                            }
                                        }
                                    }
                                }
                            }
                            for &bn in b_nodes {
                                if let MachENode::Unary(Op::Not, y) = bn {
                                    if eg.uf.find(y) == ra {
                                        if let Some(z) = eg.add(MachENode::Const(0), ty, bits) {
                                            unions.push((cid_e, z));
                                        }
                                    }
                                }
                                // Absorption: `x & (x | y) -> x`.
                                if let MachENode::Binary(Op::Or, x, y) = bn {
                                    if (eg.uf.find(x) == ra || eg.uf.find(y) == ra) {
                                        unions.push((cid_e, ra));
                                    }
                                }
                            }
                            for &an in a_nodes {
                                if let MachENode::Binary(Op::Or, x, y) = an {
                                    if (eg.uf.find(x) == rb || eg.uf.find(y) == rb) {
                                        unions.push((cid_e, rb));
                                    }
                                }
                            }
                        }
                        MachineOp::Or => {
                            // De Morgan: `(!x) | (!y) -> !(x & y)`.
                            for &an in a_nodes {
                                if let MachENode::Unary(Op::Not, x) = an {
                                    let rx = eg.uf.find(x);
                                    if rx == rb {
                                        if let Some(m) = eg.add(MachENode::Const(mask), ty, bits) {
                                            unions.push((cid_e, m));
                                        }
                                    }
                                    for &bn in b_nodes {
                                        if let MachENode::Unary(Op::Not, y) = bn {
                                            if let Some(not_and) = eg.add(MachENode::Binary(Op::And, x, y), ty, bits)
                                                .and_then(|and_xy| eg.add(MachENode::Unary(Op::Not, and_xy), ty, bits))
                                            {
                                                unions.push((cid_e, not_and));
                                            }
                                        }
                                    }
                                }
                            }
                            for &bn in b_nodes {
                                if let MachENode::Unary(Op::Not, y) = bn {
                                    if eg.uf.find(y) == ra {
                                        if let Some(m) = eg.add(MachENode::Const(mask), ty, bits) {
                                            unions.push((cid_e, m));
                                        }
                                    }
                                }
                                // Absorption: `x | (x & y) -> x`.
                                if let MachENode::Binary(Op::And, x, y) = bn {
                                    if (eg.uf.find(x) == ra || eg.uf.find(y) == ra) {
                                        unions.push((cid_e, ra));
                                    }
                                }
                            }
                            for &an in a_nodes {
                                if let MachENode::Binary(Op::And, x, y) = an {
                                    if (eg.uf.find(x) == rb || eg.uf.find(y) == rb) {
                                        unions.push((cid_e, rb));
                                    }
                                }
                            }
                        }
                        MachineOp::Xor => {
                            // Cancellation: `(x ^ y) ^ y -> x`.
                            for &an in a_nodes {
                                if let MachENode::Binary(Op::Xor, x, y) = an {
                                    if eg.uf.find(y) == rb {
                                        unions.push((cid_e, x));
                                    } else if eg.uf.find(x) == rb {
                                        unions.push((cid_e, y));
                                    }
                                }
                                // `(!x) ^ (!y) -> x ^ y` and `(!x) ^ x -> all_ones`.
                                if let MachENode::Unary(Op::Not, x) = an {
                                    if eg.uf.find(x) == rb {
                                        if let Some(m) = eg.add(MachENode::Const(mask), ty, bits) {
                                            unions.push((cid_e, m));
                                        }
                                    }
                                    for &bn in b_nodes {
                                        if let MachENode::Unary(Op::Not, y) = bn {
                                            if let Some(xy) =
                                                eg.add(MachENode::Binary(Op::Xor, x, y), ty, bits)
                                            {
                                                unions.push((cid_e, xy));
                                            }
                                        }
                                    }
                                }
                            }
                            for &bn in b_nodes {
                                if let MachENode::Binary(Op::Xor, x, y) = bn {
                                    if eg.uf.find(y) == ra {
                                        unions.push((cid_e, x));
                                    } else if eg.uf.find(x) == ra {
                                        unions.push((cid_e, y));
                                    }
                                }
                                if let MachENode::Unary(Op::Not, y) = bn {
                                    if eg.uf.find(y) == ra {
                                        if let Some(m) = eg.add(MachENode::Const(mask), ty, bits) {
                                            unions.push((cid_e, m));
                                        }
                                    }
                                }
                            }
                        }
                        MachineOp::Lshr => {
                            // `(x << k) >> k -> x & ((1 << (bits - k)) - 1)`.
                            if let Some(k2) = cb {
                                if k2 > 0 && k2 < u64::from(bits) {
                                    for &an in a_nodes {
                                        if let MachENode::Binary(Op::Shl, x, k1) = an {
                                            if eg.class_const(k1) == Some(k2) {
                                                let keep = bits.saturating_sub(trunc_u32(k2));
                                                let m = mask_of(keep);
                                                if let Some(and) = eg.add(MachENode::Const(m), ty, bits)
                                                    .and_then(|mc| eg.add(MachENode::Binary(Op::And, x, mc), ty, bits))
                                                {
                                                    unions.push((cid_e, and));
                                                }
                                            }
                                        } else if let MachENode::Binary(Op::Lshr, x, k1) = an {
                                            if let Some(v1) = eg.class_const(k1) {
                                                if v1 < u64::from(bits) {
                                                    let sum = v1.saturating_add(k2);
                                                    if sum < u64::from(bits) {
                                                        if let Some(sh) = eg.add(MachENode::Const(sum), ty, bits)
                                                            .and_then(|sc| eg.add(MachENode::Binary(Op::Lshr, x, sc), ty, bits))
                                                        {
                                                            unions.push((cid_e, sh));
                                                        }
                                                    } else if let Some(z) = eg.add(MachENode::Const(0), ty, bits) {
                                                        unions.push((cid_e, z));
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        MachineOp::Shl => {
                            // `(x << k1) << k2 -> x << (k1 + k2)` (or `0` when `k1 + k2 >= bits`).
                            if let Some(k2) = cb {
                                if k2 < u64::from(bits) {
                                    for &an in a_nodes {
                                        if let MachENode::Binary(Op::Shl, x, k1) = an {
                                            if let Some(v1) = eg.class_const(k1) {
                                                if v1 < u64::from(bits) {
                                                    let sum = v1.saturating_add(k2);
                                                    if sum < u64::from(bits) {
                                                        if let Some(sh) = eg.add(MachENode::Const(sum), ty, bits)
                                                            .and_then(|sc| eg.add(MachENode::Binary(Op::Shl, x, sc), ty, bits))
                                                        {
                                                            unions.push((cid_e, sh));
                                                        }
                                                    } else if let Some(z) = eg.add(MachENode::Const(0), ty, bits) {
                                                        unions.push((cid_e, z));
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        MachineOp::Rotr => {
                            // `rotr(rotr(x, k1), k2) -> rotr(x, (k1 + k2) % bits)`.
                            if let Some(k2) = cb {
                                for &an in a_nodes {
                                    if let MachENode::Binary(Op::Rotr, x, k1) = an {
                                        if let Some(v1) = eg.class_const(k1) {
                                            let comb =
                                                (v1 % u64::from(bits) + k2 % u64::from(bits)) % u64::from(bits);
                                            if comb == 0 {
                                                unions.push((cid_e, x));
                                            } else if let Some(rr) = eg.add(MachENode::Const(comb), ty, bits)
                                                .and_then(|kc| eg.add(MachENode::Binary(Op::Rotr, x, kc), ty, bits))
                                            {
                                                unions.push((cid_e, rr));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        MachineOp::Iconst | MachineOp::IconstWide | MachineOp::Mul | MachineOp::Neg | MachineOp::Udiv | MachineOp::Sdiv
                        | MachineOp::Urem | MachineOp::Srem | MachineOp::Not | MachineOp::Ashr | MachineOp::Rotl | MachineOp::Umulhi
                        | MachineOp::Smulhi | MachineOp::Umin | MachineOp::Umax | MachineOp::Smin | MachineOp::Smax | MachineOp::Clz
                        | MachineOp::Ctz | MachineOp::Popcnt | MachineOp::Bswap | MachineOp::Bitrev | MachineOp::Icmp | MachineOp::Select
                        | MachineOp::Zext | MachineOp::Other => {}
                    }
                }
            }
        }
    }

    let mut applied = 0u32;
    for &(a, b) in unions.as_slice() {
        if eg.union(a, b) {
            applied = applied.saturating_add(1);
        }
    }
    if applied > 0 {
        eg.rebuild();
    }
    applied
}

#[inline]
fn has_const_shift_or_rot<A: Allocator + Copy>(eg: &MachEGraph<'_, A>, cid: EId, outer: Op) -> bool {
    let root = eg.uf.find_ro(cid);
    let Some(cls) = eg.classes.get(to_idx(root)) else {
        return false;
    };
    let bits = u64::from(cls.bits);
    for &n in child_candidates(cls.nodes.as_slice()) {
        let ok = match n {
            MachENode::Binary(Op::Shl | Op::Lshr | Op::Ashr, _, k) => {
                eg.class_const(k).is_some_and(|v| v < bits)
            }
            MachENode::Binary(Op::Rotr, _, k) if matches!(outer, Op::And | Op::Or | Op::Xor) => {
                eg.class_const(k).is_some_and(|v| v < bits)
            }
            MachENode::Var(..) | MachENode::Const(..) | MachENode::Unary(..)
            | MachENode::Zext(..) | MachENode::Binary(..) | MachENode::Icmp(..)
            | MachENode::Select(..) => false,
        };
        if ok {
            return true;
        }
    }
    false
}

fn factor_add_sub<A: Allocator + Copy>(
    eg: &mut MachEGraph<'_, A>,
    cid_e: EId,
    op: Op,
    a_nodes: &[MachENode],
    b_nodes: &[MachENode],
    ty: Ty,
    bits: u32,
    unions: &mut GuardedVec<'_, (EId, EId)>,
) {
    for &an in a_nodes {
        if eg.at_budget() {
            break;
        }
        if let MachENode::Binary(Op::Mul, x1, x2) = an {
            for &bn in b_nodes {
                if let MachENode::Binary(Op::Mul, y1, y2) = bn {
                    let common = if x2 == y2 {
                        Some((x1, y1, x2))
                    } else if x1 == y1 {
                        Some((x2, y2, x1))
                    } else if x1 == y2 {
                        Some((x2, y1, x1))
                    } else if x2 == y1 {
                        Some((x1, y2, x2))
                    } else {
                        None
                    };
                    if let Some((lhs, rhs, factor)) = common {
                        if let Some(prod) = eg.add(MachENode::Binary(op, lhs, rhs), ty, bits)
                            .and_then(|comb| eg.add(MachENode::Binary(Op::Mul, comb, factor), ty, bits))
                        {
                            unions.push((cid_e, prod));
                        }
                    }
                }
            }
        } else if let MachENode::Binary(Op::Shl, x, k1) = an {
            for &bn in b_nodes {
                if let MachENode::Binary(Op::Shl, y, k2) = bn {
                    if k1 == k2 {
                        if let Some(sh) = eg.add(MachENode::Binary(op, x, y), ty, bits)
                            .and_then(|comb| eg.add(MachENode::Binary(Op::Shl, comb, k1), ty, bits))
                        {
                            unions.push((cid_e, sh));
                        }
                    }
                }
            }
        }
    }
}

// ============================================================================
// Bounded Enumerative & Meet-in-the-Middle Bitvector Superoptimizer
// ============================================================================

/// Canonicalized small pure bitvector DAG (`<= 6` ops, `<= 3` external inputs) extracted from an
/// e-class for BLAKE3 cache lookup and bounded enumerative synthesis.
#[derive(Clone, Copy, Debug)]
struct CanonicalDag {
    bits: u32,
    num_inputs: u8,
    num_nodes: u8,
    /// Original e-class ids corresponding to canonical inputs `v0..v_{num_inputs-1}`.
    leaf_eids: [EId; MAX_DAG_INPUTS],
    /// Normalized topological nodes (`0..num_nodes`).
    nodes: [SynthInst; MAX_DAG_OPS],
    /// Small shift/constant hints extracted from the DAG to guide synthesis.
    const_hints: [u64; 4],
    num_hints: u8,
}

impl CanonicalDag {
    /// A completed negative search is specific to its strict cost bound.
    fn digest(&self, orig_cost: u32) -> [u8; 32] {
        let mut h = Blake3Hasher::new(DAG_HASH_DOMAIN);
        h.update(&orig_cost.to_le_bytes());
        let bits_b = u8::try_from(self.bits).unwrap_or(64);
        h.update(&[bits_b, self.num_inputs, self.num_nodes]);
        let n = usize::from(self.num_nodes).min(MAX_DAG_OPS);
        for i in 0..n {
            if let Some(inst) = self.nodes.get(i) {
                h.update(&[inst.op.to_byte(), inst.a, inst.b]);
                h.update(&inst.imm.to_le_bytes());
            }
        }
        h.finish().0
    }

    /// Evaluates this DAG on canonical inputs `inputs[0..num_inputs]` at bit width `eval_bits`.
    #[inline]
    fn eval(&self, inputs: &[u64; MAX_DAG_INPUTS], eval_bits: u32) -> u64 {
        let mut vals = [0u64; MAX_DAG_INPUTS + MAX_DAG_OPS];
        let ni = usize::from(self.num_inputs).min(MAX_DAG_INPUTS);
        for i in 0..ni {
            if let (Some(dst), Some(&src)) = (vals.get_mut(i), inputs.get(i)) {
                *dst = src & mask_of(eval_bits);
            }
        }
        let n = usize::from(self.num_nodes).min(MAX_DAG_OPS);
        for i in 0..n {
            if let Some(inst) = self.nodes.get(i) {
                let va = vals.get(usize::from(inst.a)).copied().unwrap_or(0);
                let vb = vals.get(usize::from(inst.b)).copied().unwrap_or(0);
                let r = eval_synth_inst(*inst, va, vb, self.bits, eval_bits);
                if let Some(dst) = vals.get_mut(ni + i) {
                    *dst = r;
                }
            }
        }
        if n == 0 {
            0
        } else {
            vals.get(ni + n - 1).copied().unwrap_or(0)
        }
    }

    /// Returns `true` if every operation and constant in this DAG belongs to the decidable
    /// LSB-to-MSB carry-automaton fragment (`And`, `Or`, `Xor`, `Not`, `Bic`, `Orn`, `Eon`,
    /// `Add`, `Sub`, `Neg`, `Copy`, and constants `{0, 1, !0}`), where finite-state BFS proves
    /// 100% exact bitvector equivalence across ALL bit widths and ALL `2^(W * num_inputs)` inputs.
    fn is_carry_automaton_eligible(&self) -> bool {
        let orig_mask = mask_of(self.bits);
        let n = usize::from(self.num_nodes).min(MAX_DAG_OPS);
        for i in 0..n {
            let Some(inst) = self.nodes.get(i) else {
                return false;
            };
            if !inst_in_carry_automaton_fragment(*inst, orig_mask) {
                return false;
            }
        }
        true
    }
}

#[inline]
const fn inst_in_carry_automaton_fragment(inst: SynthInst, orig_mask: u64) -> bool {
    match inst.op {
        SynthOp::Add
        | SynthOp::Sub
        | SynthOp::Neg
        | SynthOp::And
        | SynthOp::Or
        | SynthOp::Xor
        | SynthOp::Not
        | SynthOp::Bic
        | SynthOp::Orn
        | SynthOp::Eon
        | SynthOp::Copy => true,
        SynthOp::Const => inst.imm == 0 || inst.imm == 1 || inst.imm == orig_mask,
        SynthOp::Mul
        | SynthOp::Shl
        | SynthOp::Lshr
        | SynthOp::Ashr
        | SynthOp::Rotr
        | SynthOp::Smin
        | SynthOp::Smax
        | SynthOp::Umin
        | SynthOp::Umax => false,
    }
}

#[inline]
fn eval_synth_inst(inst: SynthInst, va: u64, vb: u64, orig_bits: u32, eval_bits: u32) -> u64 {
    let m = mask_of(eval_bits);
    let a = va & m;
    let b = vb & m;
    match inst.op {
        SynthOp::Add => a.wrapping_add(b) & m,
        SynthOp::Sub => a.wrapping_sub(b) & m,
        SynthOp::Mul => a.wrapping_mul(b) & m,
        SynthOp::And => (a & b) & m,
        SynthOp::Or => (a | b) & m,
        SynthOp::Xor => (a ^ b) & m,
        SynthOp::Shl => {
            let sh = trunc_u32(b % u64::from(eval_bits));
            a.wrapping_shl(sh) & m
        }
        SynthOp::Lshr => {
            let sh = trunc_u32(b % u64::from(eval_bits));
            a.wrapping_shr(sh) & m
        }
        SynthOp::Ashr => {
            let sh = trunc_u32(b % u64::from(eval_bits));
            let sa = sext(u128::from(a), eval_bits);
            trunc_u64(u128::from_le_bytes((sa >> sh).to_le_bytes())) & m
        }
        SynthOp::Rotr => {
            let sh = trunc_u32(b % u64::from(eval_bits));
            if sh == 0 {
                a
            } else {
                let lsh = eval_bits.saturating_sub(sh);
                ((a >> sh) | (a.wrapping_shl(lsh))) & m
            }
        }
        SynthOp::Smin => {
            let sa = sext(u128::from(a), eval_bits);
            let sb = sext(u128::from(b), eval_bits);
            if sa <= sb { a } else { b }
        }
        SynthOp::Smax => {
            let sa = sext(u128::from(a), eval_bits);
            let sb = sext(u128::from(b), eval_bits);
            if sa >= sb { a } else { b }
        }
        SynthOp::Umin => a.min(b),
        SynthOp::Umax => a.max(b),
        SynthOp::Neg => 0u64.wrapping_sub(a) & m,
        SynthOp::Not => (!a) & m,
        SynthOp::Bic => (a & !b) & m,
        SynthOp::Orn => (a | !b) & m,
        SynthOp::Eon => (a ^ !b) & m,
        SynthOp::Copy => a,
        SynthOp::Const => {
            let orig_mask = mask_of(orig_bits);
            if inst.imm == orig_mask { m } else { inst.imm & m }
        }
    }
}

#[inline]
fn eval_synth_prog(prog: &SynthProg, inputs: &[u64; MAX_DAG_INPUTS], eval_bits: u32) -> u64 {
    let orig_bits = u32::from(prog.bits);
    let mut vals = [0u64; MAX_DAG_INPUTS + MAX_SYNTH_LEN];
    let ni = usize::from(prog.num_inputs).min(MAX_DAG_INPUTS);
    for i in 0..ni {
        if let (Some(dst), Some(&src)) = (vals.get_mut(i), inputs.get(i)) {
            *dst = src & mask_of(eval_bits);
        }
    }
    let n = usize::from(prog.len).min(MAX_SYNTH_LEN);
    for i in 0..n {
        if let Some(inst) = prog.insts.get(i) {
            let va = vals.get(usize::from(inst.a)).copied().unwrap_or(0);
            let vb = vals.get(usize::from(inst.b)).copied().unwrap_or(0);
            let r = eval_synth_inst(*inst, va, vb, orig_bits, eval_bits);
            if let Some(dst) = vals.get_mut(ni + i) {
                *dst = r;
            }
        }
    }
    if n == 0 {
        0
    } else {
        vals.get(ni + n - 1).copied().unwrap_or(0)
    }
}

#[inline]
fn prog_is_carry_automaton_eligible(prog: &SynthProg) -> bool {
    let orig_mask = mask_of(u32::from(prog.bits));
    let n = usize::from(prog.len);
    if n == 0 || n > MAX_SYNTH_LEN {
        return false;
    }
    for i in 0..n {
        let Some(inst) = prog.insts.get(i) else {
            return false;
        };
        if !inst.valid_operands(usize::from(prog.num_inputs) + i)
            || !inst_in_carry_automaton_fragment(*inst, orig_mask)
        {
            return false;
        }
    }
    true
}

#[inline]
fn lir_op_to_synth(op: Op) -> Option<SynthOp> {
    match machine_op(op) {
        MachineOp::Add => Some(SynthOp::Add),
        MachineOp::Sub => Some(SynthOp::Sub),
        MachineOp::Mul => Some(SynthOp::Mul),
        MachineOp::And => Some(SynthOp::And),
        MachineOp::Or => Some(SynthOp::Or),
        MachineOp::Xor => Some(SynthOp::Xor),
        MachineOp::Shl => Some(SynthOp::Shl),
        MachineOp::Lshr => Some(SynthOp::Lshr),
        MachineOp::Ashr => Some(SynthOp::Ashr),
        MachineOp::Rotr => Some(SynthOp::Rotr),
        MachineOp::Smin => Some(SynthOp::Smin),
        MachineOp::Smax => Some(SynthOp::Smax),
        MachineOp::Umin => Some(SynthOp::Umin),
        MachineOp::Umax => Some(SynthOp::Umax),
        MachineOp::Neg => Some(SynthOp::Neg),
        MachineOp::Not => Some(SynthOp::Not),
        MachineOp::Iconst | MachineOp::IconstWide | MachineOp::Udiv | MachineOp::Sdiv | MachineOp::Urem | MachineOp::Srem | MachineOp::Rotl
        | MachineOp::Umulhi | MachineOp::Smulhi | MachineOp::Clz | MachineOp::Ctz | MachineOp::Popcnt | MachineOp::Bswap | MachineOp::Bitrev
        | MachineOp::Icmp | MachineOp::Select | MachineOp::Zext | MachineOp::Other => None,
    }
}

enum Frame {
    Enter(EId),
    FinishUnary { cid: EId, op: SynthOp },
    FinishBinary { cid: EId, op: SynthOp },
}

/// Iterative post-order extraction of a small canonical pure bitvector DAG rooted at `root_cid`.
/// Returns `None` if the DAG exceeds `MAX_DAG_OPS` ops or `MAX_DAG_INPUTS` inputs, or is trivial.
fn extract_canonical_dag<A: Allocator + Copy>(
    eg: &MachEGraph<'_, A>,
    best: &[Option<BestChoice>],
    root_cid: EId,
    alloc: A,
) -> Option<CanonicalDag> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let (root_ty, bits) = eg.class_ty_bits(root_cid)?;
    if root_ty != Ty::I32 && root_ty != Ty::I64 {
        return None;
    }

    // Two-phase iterative traversal:
    // 1. Collect distinct leaves (`leaf_eids`) and internal nodes (`raw_nodes`) in post-order.
    //    Nodes reference either `Leaf(idx)` or `Internal(idx)` tagged in high bit (`0x80`).

    let mut stack = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(16) },
        move |v: blaze_own::cap::Vec<Frame>| with alloc = wave_alloc { v.free() },
    );
    let mut results = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(16) },
        move |v: blaze_own::cap::Vec<u8>| with alloc = wave_alloc { v.free() },
    );
    let mut visited_eids: [EId; MAX_DAG_INPUTS + MAX_DAG_OPS] = [NONE; MAX_DAG_INPUTS + MAX_DAG_OPS];
    let mut visited_refs: [u8; MAX_DAG_INPUTS + MAX_DAG_OPS] = [0; MAX_DAG_INPUTS + MAX_DAG_OPS];
    let mut visited_len = 0usize;

    let mut leaf_eids = [NONE; MAX_DAG_INPUTS];
    let mut num_leaves = 0usize;

    let mut raw_nodes = [SynthInst::NOP; MAX_DAG_OPS];
    let mut num_nodes = 0usize;

    let mut const_hints = [0u64; 4];
    let mut num_hints = 0usize;

    let mut active: [EId; MAX_DAG_OPS + 2] = [NONE; MAX_DAG_OPS + 2];
    let mut active_len = 0usize;

    with alloc = wave_alloc { stack.push(Frame::Enter(root_cid)) };

    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Enter(cur) => {
                let r = eg.uf.find_ro(cur);
                // Check memo table first.
                let mut found = None;
                for i in 0..visited_len {
                    if visited_eids.get(i).copied() == Some(r) {
                        found = visited_refs.get(i).copied();
                        break;
                    }
                }
                if let Some(tag) = found {
                    with alloc = wave_alloc { results.push(tag) };
                    continue;
                }
                // Guard against cycles.
                for i in 0..active_len {
                    if active.get(i).copied() == Some(r) {
                        return None;
                    }
                }

                let choice = best.get(to_idx(r)).copied().flatten()?;
                let (c_ty, _) = eg.class_ty_bits(r)?;
                if c_ty != root_ty {
                    return None;
                }

                match choice.node {
                    MachENode::Const(c) => {
                        if num_nodes >= MAX_DAG_OPS || visited_len >= MAX_DAG_INPUTS + MAX_DAG_OPS {
                            return None;
                        }
                        if num_hints < 4
                            && c > 0
                            && c < u64::from(bits)
                            && !const_hints.get(0..num_hints).is_some_and(|s| s.contains(&c))
                        {
                            set_at(&mut const_hints, num_hints, c);
                            num_hints += 1;
                        }
                        let idx_u8 = u8::try_from(num_nodes).ok()?;
                        set_at(&mut raw_nodes, num_nodes, SynthInst { op: SynthOp::Const, a: 0, b: 0, imm: c });
                        num_nodes += 1;
                        let tag = 0x80 | idx_u8;
                        set_at(&mut visited_eids, visited_len, r);
                        set_at(&mut visited_refs, visited_len, tag);
                        visited_len += 1;
                        with alloc = wave_alloc { results.push(tag) };
                    }
                    MachENode::Unary(op, a) if lir_op_to_synth(op).is_some() => {
                        let sop = lir_op_to_synth(op)?;
                        if active_len >= active.len() {
                            return None;
                        }
                        set_at(&mut active, active_len, r);
                        active_len += 1;
                        with alloc = wave_alloc { stack.push(Frame::FinishUnary { cid: r, op: sop }) };
                        with alloc = wave_alloc { stack.push(Frame::Enter(a)) };
                    }
                    MachENode::Binary(op, a, b) if lir_op_to_synth(op).is_some() => {
                        let sop = lir_op_to_synth(op)?;
                        if active_len >= active.len() {
                            return None;
                        }
                        set_at(&mut active, active_len, r);
                        active_len += 1;
                        with alloc = wave_alloc { stack.push(Frame::FinishBinary { cid: r, op: sop }) };
                        with alloc = wave_alloc { stack.push(Frame::Enter(b)) };
                        with alloc = wave_alloc { stack.push(Frame::Enter(a)) };
                    }
                    // Treat `Var`, `Select`, `Zext`, or unsupported ops as opaque external leaf inputs.
                    MachENode::Var(..) | MachENode::Unary(..) | MachENode::Zext(..)
                    | MachENode::Binary(..) | MachENode::Icmp(..) | MachENode::Select(..) => {
                        if num_leaves >= MAX_DAG_INPUTS || visited_len >= MAX_DAG_INPUTS + MAX_DAG_OPS
                        {
                            return None;
                        }
                        let leaf_idx = u8::try_from(num_leaves).ok()?;
                        set_at(&mut leaf_eids, num_leaves, r);
                        num_leaves += 1;
                        set_at(&mut visited_eids, visited_len, r);
                        set_at(&mut visited_refs, visited_len, leaf_idx);
                        visited_len += 1;
                        with alloc = wave_alloc { results.push(leaf_idx) };
                    }
                }
            }
            Frame::FinishUnary { cid, op } => {
                let a_tag = results.pop()?;
                active_len = active_len.saturating_sub(1);
                if num_nodes >= MAX_DAG_OPS || visited_len >= MAX_DAG_INPUTS + MAX_DAG_OPS {
                    return None;
                }
                let idx_u8 = u8::try_from(num_nodes).ok()?;
                set_at(&mut raw_nodes, num_nodes, SynthInst { op, a: a_tag, b: 0, imm: 0 });
                num_nodes += 1;
                let tag = 0x80 | idx_u8;
                set_at(&mut visited_eids, visited_len, cid);
                set_at(&mut visited_refs, visited_len, tag);
                visited_len += 1;
                with alloc = wave_alloc { results.push(tag) };
            }
            Frame::FinishBinary { cid, op } => {
                let b_tag = results.pop()?;
                let a_tag = results.pop()?;
                active_len = active_len.saturating_sub(1);
                if num_nodes >= MAX_DAG_OPS || visited_len >= MAX_DAG_INPUTS + MAX_DAG_OPS {
                    return None;
                }
                let idx_u8 = u8::try_from(num_nodes).ok()?;
                set_at(&mut raw_nodes, num_nodes, SynthInst { op, a: a_tag, b: b_tag, imm: 0 });
                num_nodes += 1;
                let tag = 0x80 | idx_u8;
                set_at(&mut visited_eids, visited_len, cid);
                set_at(&mut visited_refs, visited_len, tag);
                visited_len += 1;
                with alloc = wave_alloc { results.push(tag) };
            }
        }
    }

    if num_nodes < 2 || num_leaves == 0 {
        return None;
    }

    // Resolve tagged operand indices: leaf `k` -> `k`, internal `0x80 | j` -> `num_leaves + j`.
    let ni_u8 = u8::try_from(num_leaves).ok()?;
    let nn_u8 = u8::try_from(num_nodes).ok()?;
    let mut resolved = [SynthInst::NOP; MAX_DAG_OPS];
    for i in 0..num_nodes {
        let raw = raw_nodes.get(i).copied()?;
        let resolve_op = |tag: u8| -> u8 {
            if (tag & 0x80) != 0 {
                ni_u8.saturating_add(tag & 0x7f)
            } else {
                tag
            }
        };
        let inst = match raw.op.arity() {
            0 => raw,
            1 => SynthInst { op: raw.op, a: resolve_op(raw.a), b: 0, imm: 0 },
            _ => SynthInst { op: raw.op, a: resolve_op(raw.a), b: resolve_op(raw.b), imm: 0 },
        };
        set_at(&mut resolved, i, inst);
    }

    Some(CanonicalDag {
        bits,
        num_inputs: ni_u8,
        num_nodes: nn_u8,
        leaf_eids,
        nodes: resolved,
        const_hints,
        num_hints: u8::try_from(num_hints).unwrap_or(0),
    })
}

/// Deterministic SplitMix64 step for bitvector oracle vectors (Rule 25: fixed seed).
#[inline]
const fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Builds the 64-vector deterministic bitvector oracle suite (edge cases + SplitMix64 vectors).
fn build_oracle_vectors(bits: u32) -> [[u64; MAX_DAG_INPUTS]; ORACLE_VECTORS] {
    let m = mask_of(bits);
    let sign = if bits >= 64 { 1u64 << 63 } else { 1u64 << (bits - 1) };
    let smax = sign.wrapping_sub(1);
    let alt5 = 0x5555_5555_5555_5555u64 & m;
    let alta = 0xAAAA_AAAA_AAAA_AAAAu64 & m;
    let lowf = 0x0F0F_0F0F_0F0F_0F0Fu64 & m;
    let hif = 0xF0F0_F0F0_F0F0_F0F0u64 & m;

    let mut vecs = [[0u64; MAX_DAG_INPUTS]; ORACLE_VECTORS];
    let fixed: [[u64; 3]; 16] = [
        [0, 0, 0],
        [1, m, alt5],
        [alta, sign, smax],
        [0x1234_5678_9ABC_DEF0 & m, 0xFEDC_BA98_7654_3210 & m, 0x00FF_00FF_00FF_00FF & m],
        [m, m, m],
        [sign, sign, 1],
        [smax, 1, m],
        [alt5, alta, lowf],
        [lowf, hif, alt5],
        [0, 1, 2],
        [2, 3, 4],
        [7, 13, 29],
        [m.wrapping_sub(1), 1, sign],
        [0x8000_0001u64 & m, 0x7FFF_FFFFu64 & m, 0xFFFF_0000u64 & m],
        [0x0123_4567_89AB_CDEF & m, 0x0123_4567_89AB_CDEF & m, 0],
        [1 << 4, 1 << 7, 1 << 15],
    ];
    for (i, &row) in fixed.iter().enumerate() {
        set_at(&mut vecs, i, row);
    }
    let mut rng = 0x243F_6A88_85A3_08D3u64 ^ u64::from(bits);
    for i in fixed.len()..ORACLE_VECTORS {
        let a = splitmix64(&mut rng) & m;
        let b = splitmix64(&mut rng) & m;
        let c = splitmix64(&mut rng) & m;
        set_at(&mut vecs, i, [a, b, c]);
    }
    vecs
}

/// Steps a single carry-automaton instruction by one bit from LSB to MSB, returning
/// `(output_bit, next_carry_bit)`.
#[inline]
const fn step_carry_bit(
    inst: SynthInst,
    va: u8,
    vb: u8,
    carry_in: u8,
    is_bit0: bool,
    orig_mask: u64,
) -> (u8, u8) {
    match inst.op {
        SynthOp::Add => {
            let sum = va + vb + carry_in;
            (sum & 1, sum >> 1)
        }
        SynthOp::Sub => {
            // `a - b = a + !b + 1` (initial carry = 1 at bit 0).
            let sum = va + (vb ^ 1) + carry_in;
            (sum & 1, sum >> 1)
        }
        SynthOp::Neg => {
            // `0 - a = !a + 1` (initial carry = 1 at bit 0).
            let sum = (va ^ 1) + carry_in;
            (sum & 1, sum >> 1)
        }
        SynthOp::And => (va & vb, 0),
        SynthOp::Or => (va | vb, 0),
        SynthOp::Xor => (va ^ vb, 0),
        SynthOp::Not => (va ^ 1, 0),
        SynthOp::Bic => (va & (vb ^ 1), 0),
        SynthOp::Orn => (va | (vb ^ 1), 0),
        SynthOp::Eon => (va ^ (vb ^ 1), 0),
        SynthOp::Copy => (va, 0),
        SynthOp::Const => {
            let bit = if inst.imm == orig_mask {
                1
            } else if inst.imm == 1 && is_bit0 {
                1
            } else {
                0
            };
            (bit, 0)
        }
        SynthOp::Mul | SynthOp::Shl | SynthOp::Lshr | SynthOp::Ashr | SynthOp::Rotr
        | SynthOp::Smin | SynthOp::Smax | SynthOp::Umin | SynthOp::Umax => (0, 0),
    }
}

/// Exact finite-state carry-automaton BFS equivalence prover.
///
/// For any `dag` (`<= MAX_DAG_OPS = 6` ops) and `cand` (`<= MAX_SYNTH_LEN = 3` ops) in the
/// carry-automaton fragment (`{Add, Sub, Neg, And, Or, Xor, Not, Bic, Orn, Eon, Copy}` and
/// constants `{0, 1, !0}`), every `Add`/`Sub`/`Neg` carries 1 bit of state from bit `k` to
/// bit `k + 1` (at most `6 + 3 = 9` carry bits = `512` carry states, times `2` for `is_bit0` =
/// `1024` states total). Exhaustive BFS over all reachable states and all `2^num_inputs` (`<= 8`)
/// bit inputs is a **100% mathematically complete proof** of equivalence for every bit width
/// `W >= 1` and all `2^(W * num_inputs)` concrete inputs!
fn prove_carry_automaton_equiv(dag: &CanonicalDag, cand: &SynthProg) -> bool {
    if u32::from(cand.bits) != dag.bits
        || !dag.is_carry_automaton_eligible()
        || !prog_is_carry_automaton_eligible(cand)
    {
        return false;
    }
    let ni = usize::from(dag.num_inputs);
    if ni == 0 || ni > MAX_DAG_INPUTS || usize::from(cand.num_inputs) != ni {
        return false;
    }
    let d_len = usize::from(dag.num_nodes).min(MAX_DAG_OPS);
    let c_len = usize::from(cand.len);
    if d_len == 0 {
        return false;
    }
    let orig_mask = mask_of(dag.bits);

    // Assign each carry-propagating instruction in `dag` and `cand` a bit slot `0..num_carries`.
    let mut dag_carry_slot = [u8::MAX; MAX_DAG_OPS];
    let mut cand_carry_slot = [u8::MAX; MAX_SYNTH_LEN];
    let mut init_carry = 0u16;
    let mut num_carries = 0u8;

    for i in 0..d_len {
        let Some(inst) = dag.nodes.get(i) else { return false };
        if matches!(inst.op, SynthOp::Add | SynthOp::Sub | SynthOp::Neg) {
            if num_carries >= 9 {
                return false;
            }
            set_at(&mut dag_carry_slot, i, num_carries);
            if matches!(inst.op, SynthOp::Sub | SynthOp::Neg) {
                init_carry |= 1u16 << num_carries;
            }
            num_carries += 1;
        }
    }
    for i in 0..c_len {
        let Some(inst) = cand.insts.get(i) else { return false };
        if matches!(inst.op, SynthOp::Add | SynthOp::Sub | SynthOp::Neg) {
            if num_carries >= 9 {
                return false;
            }
            set_at(&mut cand_carry_slot, i, num_carries);
            if matches!(inst.op, SynthOp::Sub | SynthOp::Neg) {
                init_carry |= 1u16 << num_carries;
            }
            num_carries += 1;
        }
    }

    // State encoding: `state = (carry_bits << 1) | u16::from(is_bit0)`, strictly `< 1024`.
    let mut visited = [false; 1024];
    let mut queue = [0u16; 1024];
    let mut q_head = 0usize;
    let mut q_tail = 0usize;

    let start_state = (init_carry << 1) | 1u16;
    set_at(&mut visited, usize::from(start_state), true);
    set_at(&mut queue, q_tail, start_state);
    q_tail += 1;

    let input_combos = 1u8 << ni;
    while q_head < q_tail {
        let state = at(&queue, q_head);
        q_head += 1;
        let carry_bits = state >> 1;
        let is_bit0 = (state & 1) != 0;

        for bits_in in 0..input_combos {
            let mut next_carry = 0u16;

            // Evaluate `dag` for this 1-bit slice.
            let mut d_vals = [0u8; MAX_DAG_INPUTS + MAX_DAG_OPS];
            for k in 0..ni {
                set_at(&mut d_vals, k, (bits_in >> k) & 1);
            }
            for i in 0..d_len {
                let Some(inst) = dag.nodes.get(i) else { return false };
                let va = at(&d_vals, usize::from(inst.a));
                let vb = at(&d_vals, usize::from(inst.b));
                let slot = at(&dag_carry_slot, i);
                let cin = if slot == u8::MAX { 0 } else { u8::from((carry_bits >> slot) & 1 != 0) };
                let (out_b, cout) = step_carry_bit(*inst, va, vb, cin, is_bit0, orig_mask);
                set_at(&mut d_vals, ni + i, out_b);
                if slot != u8::MAX && cout != 0 {
                    next_carry |= 1u16 << slot;
                }
            }
            let dag_out = at(&d_vals, ni + d_len - 1);

            // Evaluate `cand` for this 1-bit slice.
            let mut c_vals = [0u8; MAX_DAG_INPUTS + MAX_SYNTH_LEN];
            for k in 0..ni {
                set_at(&mut c_vals, k, (bits_in >> k) & 1);
            }
            for i in 0..c_len {
                let Some(inst) = cand.insts.get(i) else { return false };
                let va = at(&c_vals, usize::from(inst.a));
                let vb = at(&c_vals, usize::from(inst.b));
                let slot = at(&cand_carry_slot, i);
                let cin = if slot == u8::MAX { 0 } else { u8::from((carry_bits >> slot) & 1 != 0) };
                let (out_b, cout) = step_carry_bit(*inst, va, vb, cin, is_bit0, orig_mask);
                set_at(&mut c_vals, ni + i, out_b);
                if slot != u8::MAX && cout != 0 {
                    next_carry |= 1u16 << slot;
                }
            }
            let cand_out = at(&c_vals, ni + c_len - 1);

            if dag_out != cand_out {
                return false;
            }

            let next_state = next_carry << 1; // `is_bit0 = false` for all higher bit positions
            let ns_idx = usize::from(next_state);
            if !visited.get(ns_idx).copied().unwrap_or(true) {
                set_at(&mut visited, ns_idx, true);
                set_at(&mut queue, q_tail, next_state);
                q_tail += 1;
            }
        }
    }

    true
}

/// Soundly verifies a candidate [`SynthProg`] against `dag`:
/// 1. Fast rejection via the 64-vector oracle at `dag.bits`.
/// 2. Complete mathematical proof via [`prove_carry_automaton_equiv`] over all reachable carry
///    states and input bit combinations. Any DAG or candidate outside the decidable fragment
///    (e.g., `Mul`, `Umin`/`Smin`, shifts, or arbitrary constants) is soundly rejected rather
///    than accepted on finite test vectors.
fn verify_candidate_exact(
    dag: &CanonicalDag,
    cand: &SynthProg,
    vecs: &[[u64; MAX_DAG_INPUTS]; ORACLE_VECTORS],
    targets: &[u64; ORACLE_VECTORS],
) -> bool {
    // 1. Fast 64-vector filter at target width.
    for i in 0..ORACLE_VECTORS {
        let Some(inp) = vecs.get(i) else {
            return false;
        };
        let expected = targets.get(i).copied().unwrap_or(0);
        if eval_synth_prog(cand, inp, dag.bits) != expected {
            return false;
        }
    }

    // 2. Complete finite-state carry-automaton equivalence proof (never accept on sampling alone!).
    prove_carry_automaton_equiv(dag, cand)
}

/// 4-vector fast fingerprint for O(1) rejection and meet-in-the-middle lookup.
type FastSig = [u64; 4];

#[derive(Clone, Copy)]
struct MitmEntry {
    sig: FastSig,
    inst: SynthInst,
    cost: u32,
}

#[inline]
fn eval_sig_1op(
    inst: SynthInst,
    vecs: &[[u64; MAX_DAG_INPUTS]; ORACLE_VECTORS],
    bits: u32,
) -> FastSig {
    let mut out = [0u64; 4];
    for k in 0..4 {
        if let Some(inp) = vecs.get(k) {
            let va = inp.get(usize::from(inst.a)).copied().unwrap_or(0);
            let vb = inp.get(usize::from(inst.b)).copied().unwrap_or(0);
            let r = eval_synth_inst(inst, va, vb, bits, bits);
            set_at(&mut out, k, r);
        }
    }
    out
}

/// Bounded cost-ordered + meet-in-the-middle enumerative bitvector synthesizer.
///
/// Searches strictly lower-M5-cost programs (`cost < orig_cost`) within `budget` evaluations,
/// accepting a candidate ONLY when it passes 100% of [`verify_candidate_exact`].
/// `None` means the search was incomplete and must not populate the cache.
fn synthesize_dag(
    dag: &CanonicalDag,
    orig_cost: u32,
    budget: u32,
    model: &AppleM5PortModel,
) -> Option<CachedRewrite> {
    if budget == 0 || orig_cost == 0 {
        return None;
    }

    let bits = dag.bits;
    let bits_u8 = u8::try_from(bits).ok()?;
    let mask = mask_of(bits);
    let ni = usize::from(dag.num_inputs).min(MAX_DAG_INPUTS);
    let ni_u8 = dag.num_inputs;
    let vecs = build_oracle_vectors(bits);

    let mut targets = [0u64; ORACLE_VECTORS];
    for i in 0..ORACLE_VECTORS {
        if let Some(inp) = vecs.get(i) {
            set_at(&mut targets, i, dag.eval(inp, bits));
        }
    }
    let target_sig: FastSig = [
        at(&targets, 0),
        at(&targets, 1),
        at(&targets, 2),
        at(&targets, 3),
    ];

    let mut rem = budget;

    let make_prog_1 = |inst: SynthInst, cost: u32| -> SynthProg {
        SynthProg {
            num_inputs: ni_u8,
            len: 1,
            bits: bits_u8,
            cost,
            insts: [inst, SynthInst::NOP, SynthInst::NOP],
        }
    };
    let make_prog_2 = |i0: SynthInst, i1: SynthInst, cost: u32| -> SynthProg {
        SynthProg {
            num_inputs: ni_u8,
            len: 2,
            bits: bits_u8,
            cost,
            insts: [i0, i1, SynthInst::NOP],
        }
    };

    // ---- Tier 0: 0-cost Identity (`Copy(v_i)`) and small constants (`0`, `1`, `-1`). ----
    for i in 0..ni {
        if rem == 0 {
            return None;
        }
        rem -= 1;
        let iu = u8::try_from(i).unwrap_or(0);
        let inst = SynthInst { op: SynthOp::Copy, a: iu, b: 0, imm: 0 };
        if eval_sig_1op(inst, &vecs, bits) == target_sig {
            let cand = make_prog_1(inst, 0);
            if verify_candidate_exact(dag, &cand, &vecs, &targets) {
                return Some(CachedRewrite::Better(cand));
            }
        }
    }
    for &cval in &[0u64, 1u64, mask] {
        let ccost = model.const_cost(cval);
        if ccost >= orig_cost {
            continue;
        }
        if rem == 0 {
            return None;
        }
        rem -= 1;
        let inst = SynthInst { op: SynthOp::Const, a: 0, b: 0, imm: cval };
        if eval_sig_1op(inst, &vecs, bits) == target_sig {
            let cand = make_prog_1(inst, ccost);
            if verify_candidate_exact(dag, &cand, &vecs, &targets) {
                return Some(CachedRewrite::Better(cand));
            }
        }
    }

    // ---- Tier 1: Single-cycle 1-op candidates (cost = 100) + populate MITM table `S_1`. ----
    if model.simple_alu >= orig_cost {
        return Some(CachedRewrite::NoImprovement);
    }

    let mut mitm = [MitmEntry { sig: [0; 4], inst: SynthInst::NOP, cost: INF_COST }; MAX_MITM_STATES];
    let mut mitm_len = 0usize;

    let push_mitm = |mitm: &mut [MitmEntry; MAX_MITM_STATES],
                     mitm_len: &mut usize,
                     sig: FastSig,
                     inst: SynthInst,
                     cost: u32| {
        if *mitm_len >= MAX_MITM_STATES {
            return;
        }
        for k in 0..*mitm_len {
            if mitm.get(k).is_some_and(|e| e.sig == sig) {
                return;
            }
        }
        set_at(mitm, *mitm_len, MitmEntry { sig, inst, cost });
        *mitm_len += 1;
    };

    // 1a. Unary ops (`Neg`, `Not`) on inputs.
    for &uop in &[SynthOp::Not, SynthOp::Neg] {
        for i in 0..ni {
            if rem == 0 {
                return None;
            }
            rem -= 1;
            let iu = u8::try_from(i).unwrap_or(0);
            let inst = SynthInst { op: uop, a: iu, b: 0, imm: 0 };
            let sig = eval_sig_1op(inst, &vecs, bits);
            if sig == target_sig {
                let cand = make_prog_1(inst, model.simple_alu);
                if verify_candidate_exact(dag, &cand, &vecs, &targets) {
                    return Some(CachedRewrite::Better(cand));
                }
            }
            push_mitm(&mut mitm, &mut mitm_len, sig, inst, model.simple_alu);
        }
    }

    // 1b. Commutative 1-op binary ops (`Xor`, `Add`, `And`, `Or`, `Smin`, `Smax`, `Umin`, `Umax`).
    let comm_ops: [SynthOp; 8] = [
        SynthOp::Xor,
        SynthOp::Add,
        SynthOp::And,
        SynthOp::Or,
        SynthOp::Smin,
        SynthOp::Smax,
        SynthOp::Umin,
        SynthOp::Umax,
    ];
    for &bop in &comm_ops {
        for i in 0..ni {
            for j in i..ni {
                if rem == 0 {
                    return None;
                }
                rem -= 1;
                let iu = u8::try_from(i).unwrap_or(0);
                let ju = u8::try_from(j).unwrap_or(0);
                let inst = SynthInst { op: bop, a: iu, b: ju, imm: 0 };
                let sig = eval_sig_1op(inst, &vecs, bits);
                if sig == target_sig {
                    let cand = make_prog_1(inst, model.simple_alu);
                    if verify_candidate_exact(dag, &cand, &vecs, &targets) {
                        return Some(CachedRewrite::Better(cand));
                    }
                }
                push_mitm(&mut mitm, &mut mitm_len, sig, inst, model.simple_alu);
            }
        }
    }

    // 1c. Non-commutative 1-op binary ops (including fused AArch64 `bic`/`orn`/`eon` = 100!).
    let noncomm_ops: [SynthOp; 4] = [SynthOp::Sub, SynthOp::Bic, SynthOp::Orn, SynthOp::Eon];
    for &bop in &noncomm_ops {
        for i in 0..ni {
            for j in 0..ni {
                if i == j {
                    continue;
                }
                if rem == 0 {
                    return None;
                }
                rem -= 1;
                let iu = u8::try_from(i).unwrap_or(0);
                let ju = u8::try_from(j).unwrap_or(0);
                let inst = SynthInst { op: bop, a: iu, b: ju, imm: 0 };
                let sig = eval_sig_1op(inst, &vecs, bits);
                if sig == target_sig {
                    let cand = make_prog_1(inst, model.fused_alu);
                    if verify_candidate_exact(dag, &cand, &vecs, &targets) {
                        return Some(CachedRewrite::Better(cand));
                    }
                }
                push_mitm(&mut mitm, &mut mitm_len, sig, inst, model.fused_alu);
            }
        }
    }

    // ---- Tier 2: 2-op Meet-in-the-Middle synthesis (cost = 200). ----
    let two_op_cost = model.simple_alu.saturating_add(model.simple_alu);
    if two_op_cost >= orig_cost {
        return Some(CachedRewrite::NoImprovement);
    }

    // 2a. Direct MITM inversion for reversible outer ops (`Xor`, `Add`, `Sub`) against `S_1`:
    //     Given target `T` and input `v_j`, compute exact required `S_1` signature in O(1)!
    for j in 0..ni {
        let ju = u8::try_from(j).unwrap_or(0);
        let mut vj_sig = [0u64; 4];
        for k in 0..4 {
            let v = vecs.get(k).and_then(|r| r.get(j).copied()).unwrap_or(0);
            set_at(&mut vj_sig, k, v);
        }
        // Check `s1 ^ vj == T` => `s1 == T ^ vj`,
        //       `s1 + vj == T` => `s1 == T - vj`,
        //       `s1 - vj == T` => `s1 == T + vj`,
        //       `vj - s1 == T` => `s1 == vj - T`.
        let mut need_xor = [0u64; 4];
        let mut need_add = [0u64; 4];
        let mut need_sub_l = [0u64; 4];
        let mut need_sub_r = [0u64; 4];
        for k in 0..4 {
            let t = at(&target_sig, k);
            let v = at(&vj_sig, k);
            set_at(&mut need_xor, k, (t ^ v) & mask);
            set_at(&mut need_add, k, t.wrapping_sub(v) & mask);
            set_at(&mut need_sub_l, k, t.wrapping_add(v) & mask);
            set_at(&mut need_sub_r, k, v.wrapping_sub(t) & mask);
        }

        let probes: [(FastSig, SynthOp, bool); 4] = [
            (need_xor, SynthOp::Xor, true),
            (need_add, SynthOp::Add, true),
            (need_sub_l, SynthOp::Sub, true),
            (need_sub_r, SynthOp::Sub, false),
        ];
        for &(need, outer_op, s1_is_lhs) in &probes {
            for m_idx in 0..mitm_len {
                if rem == 0 {
                    return None;
                }
                let Some(entry) = mitm.get(m_idx) else {
                    continue;
                };
                if entry.sig == need {
                    rem -= 1;
                    let (a, b) = if s1_is_lhs { (ni_u8, ju) } else { (ju, ni_u8) };
                    let i1 = SynthInst { op: outer_op, a, b, imm: 0 };
                    let cand = make_prog_2(entry.inst, i1, two_op_cost);
                    if verify_candidate_exact(dag, &cand, &vecs, &targets) {
                        return Some(CachedRewrite::Better(cand));
                    }
                }
            }
        }
    }

    // 2b. Unary on `S_1` (`Not(s1)`, `Neg(s1)`) and constant-shift of `S_1` (`s1 << k`, `s1 >> k`).
    for m_idx in 0..mitm_len {
        let Some(entry) = mitm.get(m_idx) else {
            continue;
        };
        for &uop in &[SynthOp::Not, SynthOp::Neg] {
            if rem == 0 {
                return None;
            }
            rem -= 1;
            let mut sig = [0u64; 4];
            for k in 0..4 {
                let s = at(&entry.sig, k);
                let r = match uop {
                    SynthOp::Not => (!s) & mask,
                    SynthOp::Neg => 0u64.wrapping_sub(s) & mask,
                    SynthOp::Add | SynthOp::Sub | SynthOp::Mul | SynthOp::And | SynthOp::Or
                    | SynthOp::Xor | SynthOp::Shl | SynthOp::Lshr | SynthOp::Ashr
                    | SynthOp::Rotr | SynthOp::Smin | SynthOp::Smax | SynthOp::Umin
                    | SynthOp::Umax | SynthOp::Bic | SynthOp::Orn | SynthOp::Eon | SynthOp::Copy
                    | SynthOp::Const => return None,
                };
                set_at(&mut sig, k, r);
            }
            if sig == target_sig {
                let i1 = SynthInst { op: uop, a: ni_u8, b: 0, imm: 0 };
                let cand = make_prog_2(entry.inst, i1, two_op_cost);
                if verify_candidate_exact(dag, &cand, &vecs, &targets) {
                    return Some(CachedRewrite::Better(cand));
                }
            }
        }
    }

    // 2c. Non-reversible 2-op combinations `(s1 op v_j)` for `And`/`Or`/`Bic`/`Orn`/`Eon`/`Smin`/`Smax`/`Umin`/`Umax`.
    let nonrev_ops: [SynthOp; 9] = [
        SynthOp::And,
        SynthOp::Or,
        SynthOp::Bic,
        SynthOp::Orn,
        SynthOp::Eon,
        SynthOp::Smin,
        SynthOp::Smax,
        SynthOp::Umin,
        SynthOp::Umax,
    ];
    for &outer_op in &nonrev_ops {
        for m_idx in 0..mitm_len {
            let Some(entry) = mitm.get(m_idx) else {
                continue;
            };
            for j in 0..ni {
                if rem == 0 {
                    return None;
                }
                rem -= 1;
                let ju = u8::try_from(j).unwrap_or(0);
                let mut sig = [0u64; 4];
                let i1 = SynthInst { op: outer_op, a: ni_u8, b: ju, imm: 0 };
                for k in 0..4 {
                    let va = at(&entry.sig, k);
                    let vb = vecs.get(k).and_then(|r| r.get(j).copied()).unwrap_or(0);
                    set_at(&mut sig, k, eval_synth_inst(i1, va, vb, bits, bits));
                }
                if sig == target_sig {
                    let cand = make_prog_2(entry.inst, i1, two_op_cost);
                    if verify_candidate_exact(dag, &cand, &vecs, &targets) {
                        return Some(CachedRewrite::Better(cand));
                    }
                }
            }
        }
    }

    // 2d. Shift by small constant (`1` or hint from DAG) on `S_1`: e.g. `(x & y) << 1`.
    let mut shifts = [1u64, 2, 3, 0];
    let mut n_shifts = 1usize;
    let nh = usize::from(dag.num_hints).min(4);
    for h_i in 0..nh {
        let hv = at(&dag.const_hints, h_i);
        if hv > 0 && hv < u64::from(bits) && n_shifts < 4 && !shifts.get(0..n_shifts).is_some_and(|s| s.contains(&hv)) {
            set_at(&mut shifts, n_shifts, hv);
            n_shifts += 1;
        }
    }
    if two_op_cost < orig_cost && MAX_SYNTH_LEN >= 3 {
        for s_i in 0..n_shifts {
            let sh = at(&shifts, s_i);
            let sh_u32 = trunc_u32(sh);
            for &sop in &[SynthOp::Shl, SynthOp::Lshr, SynthOp::Rotr] {
                for m_idx in 0..mitm_len {
                    if rem == 0 {
                        return None;
                    }
                    rem -= 1;
                    let Some(entry) = mitm.get(m_idx) else {
                        continue;
                    };
                    let mut sig = [0u64; 4];
                    for k in 0..4 {
                        let s = at(&entry.sig, k);
                        let r = match sop {
                            SynthOp::Shl => s.wrapping_shl(sh_u32) & mask,
                            SynthOp::Lshr => s.wrapping_shr(sh_u32) & mask,
                            SynthOp::Rotr => {
                                let lsh = bits.saturating_sub(sh_u32);
                                ((s >> sh_u32) | s.wrapping_shl(lsh)) & mask
                            }
                            SynthOp::Add | SynthOp::Sub | SynthOp::Mul | SynthOp::And
                            | SynthOp::Or | SynthOp::Xor | SynthOp::Ashr | SynthOp::Smin
                            | SynthOp::Smax | SynthOp::Umin | SynthOp::Umax | SynthOp::Neg
                            | SynthOp::Not | SynthOp::Bic | SynthOp::Orn | SynthOp::Eon
                            | SynthOp::Copy | SynthOp::Const => return None,
                        };
                        set_at(&mut sig, k, r);
                    }
                    if sig == target_sig {
                        // Emit `[s1, Const(sh), sop(s1, c)]` (immediate shift folds const -> 200 cost!).
                        let c_inst = SynthInst { op: SynthOp::Const, a: 0, b: 0, imm: sh };
                        let s_inst = SynthInst {
                            op: sop,
                            a: ni_u8,
                            b: ni_u8.saturating_add(1),
                            imm: 0,
                        };
                        let cand = SynthProg {
                            num_inputs: ni_u8,
                            len: 3,
                            bits: bits_u8,
                            cost: two_op_cost,
                            insts: [entry.inst, c_inst, s_inst],
                        };
                        if verify_candidate_exact(dag, &cand, &vecs, &targets) {
                            return Some(CachedRewrite::Better(cand));
                        }
                    }
                }
            }
        }
    }

    Some(CachedRewrite::NoImprovement)
}

/// Injects a verified [`SynthProg`] into `eg`, binding `v0..` to `leaf_eids`, and returns the root
/// `EId` of the synthesized expression.
fn inject_synth_prog<A: Allocator + Copy>(
    eg: &mut MachEGraph<'_, A>,
    prog: &SynthProg,
    leaf_eids: &[EId; MAX_DAG_INPUTS],
    ty: Ty,
    bits: u32,
) -> Option<EId> {
    let ni = usize::from(prog.num_inputs).min(MAX_DAG_INPUTS);
    let n = usize::from(prog.len).min(MAX_SYNTH_LEN);
    let mut vals = [NONE; MAX_DAG_INPUTS + MAX_SYNTH_LEN];
    for i in 0..ni {
        let leaf = leaf_eids.get(i).copied()?;
        if leaf == NONE {
            return None;
        }
        set_at(&mut vals, i, eg.uf.find(leaf));
    }

    for i in 0..n {
        let inst = prog.insts.get(i).copied()?;
        let get_val = |idx: u8, vals: &[EId]| -> Option<EId> {
            let v = vals.get(usize::from(idx)).copied()?;
            if v == NONE { None } else { Some(v) }
        };
        let eid = match inst.op {
            SynthOp::Copy => get_val(inst.a, &vals)?,
            SynthOp::Const => eg.add(MachENode::Const(inst.imm & mask_of(bits)), ty, bits)?,
            SynthOp::Neg => {
                let a = get_val(inst.a, &vals)?;
                eg.add(MachENode::Unary(Op::Neg, a), ty, bits)?
            }
            SynthOp::Not => {
                let a = get_val(inst.a, &vals)?;
                eg.add(MachENode::Unary(Op::Not, a), ty, bits)?
            }
            SynthOp::Bic => {
                let a = get_val(inst.a, &vals)?;
                let b = get_val(inst.b, &vals)?;
                let nb = eg.add(MachENode::Unary(Op::Not, b), ty, bits)?;
                eg.add(MachENode::Binary(Op::And, a, nb), ty, bits)?
            }
            SynthOp::Orn => {
                let a = get_val(inst.a, &vals)?;
                let b = get_val(inst.b, &vals)?;
                let nb = eg.add(MachENode::Unary(Op::Not, b), ty, bits)?;
                eg.add(MachENode::Binary(Op::Or, a, nb), ty, bits)?
            }
            SynthOp::Eon => {
                let a = get_val(inst.a, &vals)?;
                let b = get_val(inst.b, &vals)?;
                let nb = eg.add(MachENode::Unary(Op::Not, b), ty, bits)?;
                eg.add(MachENode::Binary(Op::Xor, a, nb), ty, bits)?
            }
            SynthOp::Add | SynthOp::Sub | SynthOp::Mul | SynthOp::And | SynthOp::Or
            | SynthOp::Xor | SynthOp::Shl | SynthOp::Lshr | SynthOp::Ashr | SynthOp::Rotr
            | SynthOp::Smin | SynthOp::Smax | SynthOp::Umin | SynthOp::Umax => {
                let a = get_val(inst.a, &vals)?;
                let b = get_val(inst.b, &vals)?;
                let lir_op = match inst.op {
                    SynthOp::Add => Op::Add,
                    SynthOp::Sub => Op::Sub,
                    SynthOp::Mul => Op::Mul,
                    SynthOp::And => Op::And,
                    SynthOp::Or => Op::Or,
                    SynthOp::Xor => Op::Xor,
                    SynthOp::Shl => Op::Shl,
                    SynthOp::Lshr => Op::Lshr,
                    SynthOp::Ashr => Op::Ashr,
                    SynthOp::Rotr => Op::Rotr,
                    SynthOp::Smin => Op::Smin,
                    SynthOp::Smax => Op::Smax,
                    SynthOp::Umin => Op::Umin,
                    SynthOp::Umax => Op::Umax,
                    SynthOp::Neg | SynthOp::Not | SynthOp::Bic | SynthOp::Orn | SynthOp::Eon
                    | SynthOp::Copy | SynthOp::Const => return None,
                };
                eg.add(MachENode::Binary(lir_op, a, b), ty, bits)?
            }
        };
        set_at(&mut vals, ni + i, eid);
    }

    if n == 0 {
        None
    } else {
        let out = vals.get(ni + n - 1).copied()?;
        if out == NONE { None } else { Some(out) }
    }
}

// ============================================================================
// LIR Classification, Copy & Iterative Materialization
// ============================================================================

#[inline]
fn is_egraph_scalar_ty(ty: Ty, ptr_bits: u32) -> Option<u32> {
    if !(ty.is_scalar() && ty.is_int()) {
        return None;
    }
    let bits = ty.bits(ptr_bits);
    if bits == 1 || bits == 32 || bits == 64 {
        Some(bits)
    } else {
        None
    }
}

#[inline]
fn is_egraph_op(op: Op, ty: Ty, flags: Flags, ptr_bits: u32) -> Option<u32> {
    if op.info().flags.meanings_only(flags).0 != 0 {
        return None;
    }
    let bits = is_egraph_scalar_ty(ty, ptr_bits)?;
    match machine_op(op) {
        MachineOp::Iconst | MachineOp::IconstWide => Some(bits),
        MachineOp::Icmp if bits == 1 => Some(1),
        MachineOp::Select if bits == 32 || bits == 64 => Some(bits),
        MachineOp::Zext if bits == 32 || bits == 64 => Some(bits),
        MachineOp::Neg
        | MachineOp::Not
        | MachineOp::Add
        | MachineOp::Sub
        | MachineOp::Mul
        | MachineOp::And
        | MachineOp::Or
        | MachineOp::Xor
        | MachineOp::Shl
        | MachineOp::Lshr
        | MachineOp::Ashr
        | MachineOp::Rotl
        | MachineOp::Rotr
        | MachineOp::Smin
        | MachineOp::Smax
        | MachineOp::Umin
        | MachineOp::Umax
        | MachineOp::Umulhi
        | MachineOp::Smulhi
        | MachineOp::Udiv
        | MachineOp::Urem
        | MachineOp::Sdiv
        | MachineOp::Srem
            if bits == 32 || bits == 64 =>
        {
            Some(bits)
        }
        MachineOp::Not | MachineOp::And | MachineOp::Or | MachineOp::Xor if bits == 1 => Some(1),
        MachineOp::Add | MachineOp::Sub | MachineOp::Mul | MachineOp::Neg | MachineOp::Udiv | MachineOp::Sdiv | MachineOp::Urem | MachineOp::Srem
        | MachineOp::And | MachineOp::Or | MachineOp::Xor | MachineOp::Not | MachineOp::Shl | MachineOp::Lshr | MachineOp::Ashr | MachineOp::Rotl
        | MachineOp::Rotr | MachineOp::Umulhi | MachineOp::Smulhi | MachineOp::Umin | MachineOp::Umax | MachineOp::Smin | MachineOp::Smax
        | MachineOp::Clz | MachineOp::Ctz | MachineOp::Popcnt | MachineOp::Bswap | MachineOp::Bitrev | MachineOp::Icmp | MachineOp::Select
        | MachineOp::Zext | MachineOp::Other => None,
    }
}

fn push_const<A: Allocator + Copy>(
    func: &mut Func<A>,
    ty: Ty,
    ptr_bits: u32,
    raw_value: u64,
    loc: u32,
) -> u32 {
    let bits = ty.bits(ptr_bits);
    let value = raw_value & mask_of(bits);
    let idx = to_u32(func.ops.len());
    if bits <= 32 {
        func.ops.push(Op::Iconst.to_byte());
        func.flags.push(0);
        func.tys.push(ty.0);
        func.data.push(trunc_u32(value));
        func.attrs.push(0);
        func.locs.push(loc);
        return idx;
    }
    match i32::try_from(sext(u128::from(value), bits)) {
        Ok(small) => {
            func.ops.push(Op::Iconst.to_byte());
            func.flags.push(0);
            func.tys.push(ty.0);
            func.data.push(u32::from_le_bytes(small.to_le_bytes()));
            func.attrs.push(0);
            func.locs.push(loc);
        }
        Err(_) => {
            let start = to_u32(func.extra.len());
            func.extra.push(trunc_u32(value));
            func.extra.push(trunc_u32(value >> 32));
            func.ops.push(Op::IconstWide.to_byte());
            func.flags.push(0);
            func.tys.push(ty.0);
            func.data.push(start);
            func.attrs.push(0);
            func.locs.push(loc);
        }
    }
    idx
}

enum MatFrame {
    EnterClass(EId),
    EnterInline { node: MachENode, ty: Ty },
    FinishUnary { memo: Option<EId>, op: Op, ty: Ty },
    FinishZext { memo: Option<EId>, ty: Ty },
    FinishBinary { memo: Option<EId>, op: Op, ty: Ty },
    FinishIcmp { memo: Option<EId>, cond: IntCond },
    FinishSelect { memo: Option<EId>, ty: Ty },
}

/// Iteratively materializes the optimal extracted [`BestChoice`] (including fused inline children)
/// for e-class `cid` into `func`, memoizing non-inline e-classes in `class_emitted`.
fn materialize_class<A: Allocator + Copy>(
    cid: EId,
    eg: &mut MachEGraph<'_, A>,
    best: &[Option<BestChoice>],
    class_emitted: &mut [u32],
    visiting: &mut [bool],
    val_map: &[u32],
    func: &mut Func<A>,
    ptr_bits: u32,
    loc: u32,
    alloc: A,
) -> Option<u32> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut frames = scratch_vec(32, wave_alloc);
    let mut results = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(32) },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    let mut active = scratch_vec(32, wave_alloc);

    let cleanup = |visiting: &mut [bool], active: &[EId]| {
        for &v in active {
            set_at(visiting, to_idx(v), false);
        }
    };

    frames.push(MatFrame::EnterClass(cid));

    while let Some(frame) = frames.pop() {
        match frame {
            MatFrame::EnterClass(cur) => {
                let root = eg.uf.find(cur);
                let ri = to_idx(root);
                let existing = class_emitted.get(ri).copied().unwrap_or(NONE);
                if existing != NONE {
                    with alloc = wave_alloc { results.push(existing) };
                    continue;
                }
                if at(visiting, ri) {
                    cleanup(visiting, active.as_slice());
                    return None;
                }
                let Some(choice) = best.get(ri).copied().flatten() else {
                    cleanup(visiting, active.as_slice());
                    return None;
                };
                let Some(ty) = eg.classes.get(ri).map(|c| c.ty) else {
                    cleanup(visiting, active.as_slice());
                    return None;
                };
                let push_child = |slot: u8,
                                  child_id: EId,
                                  fused: FusedPattern,
                                  eg: &MachEGraph<'_, A>,
                                  frames: &mut GuardedVec<'_, MatFrame>| {
                    match fused {
                        FusedPattern::One { slot: fs, node: fnode } if fs == slot => {
                            let cty = eg.class_ty_bits(child_id).map_or(ty, |(t, _)| t);
                            frames.push(MatFrame::EnterInline { node: fnode, ty: cty });
                        }
                        FusedPattern::Two { left, right } if slot == 0 || slot == 1 => {
                            let cty = eg.class_ty_bits(child_id).map_or(ty, |(t, _)| t);
                            let fnode = if slot == 0 { left } else { right };
                            frames.push(MatFrame::EnterInline { node: fnode, ty: cty });
                        }
                        FusedPattern::None | FusedPattern::One { .. } | FusedPattern::Two { .. } => frames.push(MatFrame::EnterClass(child_id)),
                    }
                };
                match choice.node {
                    MachENode::Var(orig_v) => {
                        let mapped = val_map.get(to_idx(orig_v)).copied().unwrap_or(NONE);
                        if mapped == NONE {
                            cleanup(visiting, active.as_slice());
                            return None;
                        }
                        set_at(class_emitted, ri, mapped);
                        with alloc = wave_alloc { results.push(mapped) };
                    }
                    MachENode::Const(c) => {
                        let id = push_const(func, ty, ptr_bits, c, loc);
                        set_at(class_emitted, ri, id);
                        with alloc = wave_alloc { results.push(id) };
                    }
                    MachENode::Unary(op, a) => {
                        set_at(visiting, ri, true);
                        active.push(root);
                        frames.push(MatFrame::FinishUnary { memo: Some(root), op, ty });
                        push_child(0, a, choice.fused, eg, &mut frames);
                    }
                    MachENode::Zext(a) => {
                        set_at(visiting, ri, true);
                        active.push(root);
                        frames.push(MatFrame::FinishZext { memo: Some(root), ty });
                        push_child(0, a, choice.fused, eg, &mut frames);
                    }
                    MachENode::Binary(op, a, b) => {
                        set_at(visiting, ri, true);
                        active.push(root);
                        frames.push(MatFrame::FinishBinary { memo: Some(root), op, ty });
                        push_child(1, b, choice.fused, eg, &mut frames);
                        push_child(0, a, choice.fused, eg, &mut frames);
                    }
                    MachENode::Icmp(cond, a, b) => {
                        set_at(visiting, ri, true);
                        active.push(root);
                        frames.push(MatFrame::FinishIcmp { memo: Some(root), cond });
                        push_child(1, b, choice.fused, eg, &mut frames);
                        push_child(0, a, choice.fused, eg, &mut frames);
                    }
                    MachENode::Select(c_id, t_id, f_id) => {
                        set_at(visiting, ri, true);
                        active.push(root);
                        frames.push(MatFrame::FinishSelect { memo: Some(root), ty });
                        push_child(2, f_id, choice.fused, eg, &mut frames);
                        push_child(1, t_id, choice.fused, eg, &mut frames);
                        push_child(0, c_id, choice.fused, eg, &mut frames);
                    }
                }
            }
            MatFrame::EnterInline { node, ty } => match node {
                MachENode::Var(orig_v) => {
                    let mapped = val_map.get(to_idx(orig_v)).copied().unwrap_or(NONE);
                    if mapped == NONE {
                        cleanup(visiting, active.as_slice());
                        return None;
                    }
                    with alloc = wave_alloc { results.push(mapped) };
                }
                MachENode::Const(c) => {
                    let id = push_const(func, ty, ptr_bits, c, loc);
                    with alloc = wave_alloc { results.push(id) };
                }
                MachENode::Unary(op, a) => {
                    frames.push(MatFrame::FinishUnary { memo: None, op, ty });
                    frames.push(MatFrame::EnterClass(a));
                }
                MachENode::Zext(a) => {
                    frames.push(MatFrame::FinishZext { memo: None, ty });
                    frames.push(MatFrame::EnterClass(a));
                }
                MachENode::Binary(op, a, b) => {
                    frames.push(MatFrame::FinishBinary { memo: None, op, ty });
                    frames.push(MatFrame::EnterClass(b));
                    frames.push(MatFrame::EnterClass(a));
                }
                MachENode::Icmp(cond, a, b) => {
                    frames.push(MatFrame::FinishIcmp { memo: None, cond });
                    frames.push(MatFrame::EnterClass(b));
                    frames.push(MatFrame::EnterClass(a));
                }
                MachENode::Select(c_id, t_id, f_id) => {
                    frames.push(MatFrame::FinishSelect { memo: None, ty });
                    frames.push(MatFrame::EnterClass(f_id));
                    frames.push(MatFrame::EnterClass(t_id));
                    frames.push(MatFrame::EnterClass(c_id));
                }
            },
            MatFrame::FinishUnary { memo, op, ty } => {
                let Some(ma) = results.pop() else {
                    cleanup(visiting, active.as_slice());
                    return None;
                };
                let idx = to_u32(func.ops.len());
                func.ops.push(op.to_byte());
                func.flags.push(0);
                func.tys.push(ty.0);
                func.data.push(ma);
                func.attrs.push(0);
                func.locs.push(loc);
                if let Some(root) = memo {
                    let ri = to_idx(root);
                    set_at(visiting, ri, false);
                    let _ = active.pop();
                    set_at(class_emitted, ri, idx);
                }
                with alloc = wave_alloc { results.push(idx) };
            }
            MatFrame::FinishZext { memo, ty } => {
                let Some(ma) = results.pop() else {
                    cleanup(visiting, active.as_slice());
                    return None;
                };
                let idx = to_u32(func.ops.len());
                func.ops.push(Op::Zext.to_byte());
                func.flags.push(0);
                func.tys.push(ty.0);
                func.data.push(ma);
                func.attrs.push(0);
                func.locs.push(loc);
                if let Some(root) = memo {
                    let ri = to_idx(root);
                    set_at(visiting, ri, false);
                    let _ = active.pop();
                    set_at(class_emitted, ri, idx);
                }
                with alloc = wave_alloc { results.push(idx) };
            }
            MatFrame::FinishBinary { memo, op, ty } => {
                let (Some(mb), Some(ma)) = (results.pop(), results.pop()) else {
                    cleanup(visiting, active.as_slice());
                    return None;
                };
                let start = to_u32(func.extra.len());
                func.extra.push(ma);
                func.extra.push(mb);
                let idx = to_u32(func.ops.len());
                func.ops.push(op.to_byte());
                func.flags.push(0);
                func.tys.push(ty.0);
                func.data.push(start);
                func.attrs.push(0);
                func.locs.push(loc);
                if let Some(root) = memo {
                    let ri = to_idx(root);
                    set_at(visiting, ri, false);
                    let _ = active.pop();
                    set_at(class_emitted, ri, idx);
                }
                with alloc = wave_alloc { results.push(idx) };
            }
            MatFrame::FinishIcmp { memo, cond } => {
                let (Some(mb), Some(ma)) = (results.pop(), results.pop()) else {
                    cleanup(visiting, active.as_slice());
                    return None;
                };
                let start = to_u32(func.extra.len());
                func.extra.push(cond.word());
                func.extra.push(ma);
                func.extra.push(mb);
                let idx = to_u32(func.ops.len());
                func.ops.push(Op::Icmp.to_byte());
                func.flags.push(0);
                func.tys.push(Ty::I1.0);
                func.data.push(start);
                func.attrs.push(0);
                func.locs.push(loc);
                if let Some(root) = memo {
                    let ri = to_idx(root);
                    set_at(visiting, ri, false);
                    let _ = active.pop();
                    set_at(class_emitted, ri, idx);
                }
                with alloc = wave_alloc { results.push(idx) };
            }
            MatFrame::FinishSelect { memo, ty } => {
                let (Some(mf), Some(mt), Some(mc)) = (results.pop(), results.pop(), results.pop())
                else {
                    cleanup(visiting, active.as_slice());
                    return None;
                };
                let start = to_u32(func.extra.len());
                func.extra.push(mc);
                func.extra.push(mt);
                func.extra.push(mf);
                let idx = to_u32(func.ops.len());
                func.ops.push(Op::Select.to_byte());
                func.flags.push(0);
                func.tys.push(ty.0);
                func.data.push(start);
                func.attrs.push(0);
                func.locs.push(loc);
                if let Some(root) = memo {
                    let ri = to_idx(root);
                    set_at(visiting, ri, false);
                    let _ = active.pop();
                    set_at(class_emitted, ri, idx);
                }
                with alloc = wave_alloc { results.push(idx) };
            }
        }
    }

    results.pop()
}

// ============================================================================
// Public Entry Point (`optimize_mach_egraph`)
// ============================================================================

/// Runs joint AArch64 machine-op equality saturation + bounded enumerative bitvector
/// superoptimization (with optional persistent BLAKE3 [`SuperoptCache`]) over `view`.
///
/// Rewrites are only emitted when they strictly lower execution-port cost under
/// [`AppleM5PortModel::apple_m5`], and the output is verified with [`verify`] and cleaned with
/// dead-code elimination before returning.
pub fn optimize_mach_egraph<A: Allocator + Copy>(
    view: View<'_>,
    opts: MachEGraphOpts,
    cache: Option<&mut SuperoptCache<A>>,
    alloc: A,
) -> Result<MachEGraphOutput<A>, SimplifyError> {
    optimize_mach_egraph_hot(view, opts, cache, |_| true, alloc)
}

/// Runs joint AArch64 machine-op equality saturation + bounded enumerative bitvector
/// superoptimization over `view`, restricting optimization to blocks selected by `is_hot(block_idx)`
/// whenever `opts.hot_only` is `true` (e.g. loop blocks or PGO-hot blocks).
pub fn optimize_mach_egraph_hot<A: Allocator + Copy>(
    view: View<'_>,
    opts: MachEGraphOpts,
    mut cache: Option<&mut SuperoptCache<A>>,
    mut is_hot: impl FnMut(u32) -> bool,
    alloc: A,
) -> Result<MachEGraphOutput<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let len = view.len();
    let ptr_bits = view.head.ptr_bits;
    // Hash-consing and extraction require repeated uses of a value to agree.
    if view.blocks() == 0 || super::aegraph::unstable_values(&view) {
        return Ok(MachEGraphOutput {
            func: view.to_func_in(alloc),
            stats: MachEGraphStats::default(),
        });
    }

    let mut hot_blocks = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<bool>| with alloc = wave_alloc { v.free() },
    );
    if opts.hot_only {
        with alloc = wave_alloc { hot_blocks.reserve(view.blocks()) };
        let mut any_hot = false;
        for b in 0..view.blocks() {
            let h = is_hot(to_u32(b));
            if h {
                any_hot = true;
            }
            with alloc = wave_alloc { hot_blocks.push(h) };
        }
        if !any_hot {
            return Ok(MachEGraphOutput {
                func: view.to_func_in(alloc),
                stats: MachEGraphStats::default(),
            });
        }
    }

    let model = AppleM5PortModel::apple_m5();
    let mut func = view.to_func_in(alloc);
    func.ops.clear();
    func.flags.clear();
    func.tys.clear();
    func.data.clear();
    func.extra.clear();
    func.attrs.clear();
    func.locs.clear();
    func.block_starts.clear();
    func.block_kinds.clear();

    let mut val_map = scratch_filled(len, NONE, wave_alloc);
    let mut fixups = scratch_vec(0, wave_alloc);
    let mut stats = MachEGraphStats::default();
    let mut any_rewritten = false;

    for b in 0..view.blocks() {
        let b_u32 = to_u32(b);
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b));
        let range = view.block(Block(b_u32));

        let run_block = !opts.hot_only || hot_blocks.get(b).copied().unwrap_or(false);
        if !run_block {
            for inst in range.start..range.end {
                let copied = copy_with_source_fixups(&view, inst, &val_map, &mut func, &mut fixups);
                set_at(&mut val_map, inst, copied);
            }
            continue;
        }

        // Count pure non-constant integer/cmp/select ops in this block.
        let mut pure_ops = 0u32;
        for inst in range.start..range.end {
            let op = view.op(inst);
            let ty = Ty(at(view.tys, inst));
            if is_egraph_op(op, ty, Flags(at(view.flags, inst)), ptr_bits).is_some()
                && !matches!(op, Op::Iconst | Op::IconstWide)
            {
                pure_ops = pure_ops.saturating_add(1);
            }
        }
        if pure_ops == 0 {
            for inst in range.start..range.end {
                let copied = copy_with_source_fixups(&view, inst, &val_map, &mut func, &mut fixups);
                set_at(&mut val_map, inst, copied);
            }
            continue;
        }

        stats.blocks_optimized = stats.blocks_optimized.saturating_add(1);

        // 1. Build bounded machine-aware E-Graph for all pure scalar integer/cmp/select ops.
        let mut eg = MachEGraph::new(opts.max_enodes.max(64), alloc, wave_alloc);
        let mut inst_eid = scratch_filled(range.len(), NONE, wave_alloc);

        let resolve_operand =
            |eg: &mut MachEGraph<'_, A>, inst_eid: &[u32], v: u32, expected_ty: Ty, expected_bits: u32| -> Option<EId> {
                let vi = to_idx(v);
                if vi >= range.start && vi < range.end {
                    let eid = inst_eid.get(vi - range.start).copied().unwrap_or(NONE);
                    if eid != NONE {
                        let root = eg.uf.find(eid);
                        if eg.class_ty_bits(root) == Some((expected_ty, expected_bits)) {
                            return Some(root);
                        }
                    }
                } else if val_map.get(vi).copied().unwrap_or(NONE) == NONE {
                    // Operand defined in a dominating block with a higher block index: skip
                    // entering it into the e-graph so the copier can defer the operand.
                    return None;
                }
                eg.add(MachENode::Var(v), expected_ty, expected_bits)
            };

        for inst in range.start..range.end {
            let rel = inst - range.start;
            let op = view.op(inst);
            let ty = Ty(at(view.tys, inst));
            let Some(bits) = is_egraph_op(op, ty, Flags(at(view.flags, inst)), ptr_bits) else {
                continue;
            };
            let mask = mask_of(bits);

            let node_opt = match machine_op(op) {
                MachineOp::Iconst => {
                    let v = trunc_u64(iconst_value(at(view.data, inst), bits)) & mask;
                    Some(MachENode::Const(v))
                }
                MachineOp::IconstWide => {
                    let idx = to_idx(at(view.data, inst));
                    let w = to_idx(ty.const_words());
                    let v = trunc_u64(wide_value(view.extra.get(idx..idx + w).unwrap_or(&[]), bits))
                        & mask;
                    Some(MachENode::Const(v))
                }
                MachineOp::Neg | MachineOp::Not => {
                    let src = at(view.data, inst);
                    resolve_operand(&mut eg, inst_eid.as_slice(), src, ty, bits)
                        .map(|a| MachENode::Unary(op, a))
                }
                MachineOp::Zext => {
                    let src = at(view.data, inst);
                    let src_ty = Ty(at(view.tys, to_idx(src)));
                    if src_ty == Ty::I1 {
                        resolve_operand(&mut eg, inst_eid.as_slice(), src, Ty::I1, 1)
                            .map(MachENode::Zext)
                    } else {
                        None
                    }
                }
                MachineOp::Icmp => {
                    let idx = to_idx(at(view.data, inst));
                    let cond_w = at(view.extra, idx);
                    let lhs = at(view.extra, idx + 1);
                    let rhs = at(view.extra, idx + 2);
                    let op_ty = Ty(at(view.tys, to_idx(lhs)));
                    let op_bits = is_egraph_scalar_ty(op_ty, ptr_bits);
                    let valid_bits = op_bits.filter(|&ob| {
                        (ob == 32 || ob == 64) && Ty(at(view.tys, to_idx(rhs))) == op_ty
                    });
                    if let (Some(cond), Some(ob)) = (IntCond::from_word(cond_w), valid_bits)
                    {
                        match (
                            resolve_operand(&mut eg, inst_eid.as_slice(), lhs, op_ty, ob),
                            resolve_operand(&mut eg, inst_eid.as_slice(), rhs, op_ty, ob),
                        ) {
                            (Some(a), Some(bv)) => Some(MachENode::Icmp(cond, a, bv)),
                            (None, None | Some(_)) | (Some(_), None) => None,
                        }
                    } else {
                        None
                    }
                }
                MachineOp::Select => {
                    let idx = to_idx(at(view.data, inst));
                    let c_v = at(view.extra, idx);
                    let t_v = at(view.extra, idx + 1);
                    let f_v = at(view.extra, idx + 2);
                    if Ty(at(view.tys, to_idx(c_v))) == Ty::I1 {
                        match (
                            resolve_operand(&mut eg, inst_eid.as_slice(), c_v, Ty::I1, 1),
                            resolve_operand(&mut eg, inst_eid.as_slice(), t_v, ty, bits),
                            resolve_operand(&mut eg, inst_eid.as_slice(), f_v, ty, bits),
                        ) {
                            (Some(ce), Some(te), Some(fe)) => Some(MachENode::Select(ce, te, fe)),
                            (None, None | Some(_), None | Some(_))
                            | (Some(_), None, None | Some(_)) | (Some(_), Some(_), None) => None,
                        }
                    } else {
                        None
                    }
                }
                MachineOp::Udiv | MachineOp::Urem | MachineOp::Sdiv | MachineOp::Srem => {
                    // Only enter div/rem into the e-graph when the divisor is a proven non-trapping
                    // constant so we NEVER eliminate a potentially trapping division!
                    let idx = to_idx(at(view.data, inst));
                    let lhs = at(view.extra, idx);
                    let rhs = at(view.extra, idx + 1);
                    match (
                        resolve_operand(&mut eg, inst_eid.as_slice(), lhs, ty, bits),
                        resolve_operand(&mut eg, inst_eid.as_slice(), rhs, ty, bits),
                    ) {
                        (Some(a), Some(bv)) => {
                            let safe_const = eg.class_const(bv).is_some_and(|c| {
                                c != 0 && (!matches!(op, Op::Sdiv | Op::Srem) || c != mask)
                            });
                            if safe_const {
                                Some(MachENode::Binary(op, a, bv))
                            } else {
                                None
                            }
                        }
                        (None, None | Some(_)) | (Some(_), None) => None,
                    }
                }
                MachineOp::Add
                | MachineOp::Sub
                | MachineOp::Mul
                | MachineOp::And
                | MachineOp::Or
                | MachineOp::Xor
                | MachineOp::Shl
                | MachineOp::Lshr
                | MachineOp::Ashr
                | MachineOp::Rotl
                | MachineOp::Rotr
                | MachineOp::Smin
                | MachineOp::Smax
                | MachineOp::Umin
                | MachineOp::Umax
                | MachineOp::Umulhi
                | MachineOp::Smulhi => {
                    let idx = to_idx(at(view.data, inst));
                    let lhs = at(view.extra, idx);
                    let rhs = at(view.extra, idx + 1);
                    match (
                        resolve_operand(&mut eg, inst_eid.as_slice(), lhs, ty, bits),
                        resolve_operand(&mut eg, inst_eid.as_slice(), rhs, ty, bits),
                    ) {
                        (Some(a), Some(bv)) => Some(MachENode::Binary(op, a, bv)),
                        (None, None | Some(_)) | (Some(_), None) => None,
                    }
                }
                MachineOp::Clz | MachineOp::Ctz | MachineOp::Popcnt | MachineOp::Bswap | MachineOp::Bitrev | MachineOp::Other => None,
            };

            if let Some(n) = node_opt {
                if let Some(eid) = eg.add(n, ty, bits) {
                    set_at(&mut inst_eid, rel, eid);
                }
            }
        }

        // Compute pre-saturation baseline M5 port cost for every initial e-class.
        let pre_classes = eg.classes.len();
        let orig_best = extract_best(&eg, pre_classes, &model, wave_alloc);

        // 2. Bounded multi-round AArch64-aware equality saturation.
        for _ in 0..opts.max_iters {
            let applied = saturate_round(&mut eg);
            stats.rewrites_applied = stats.rewrites_applied.saturating_add(applied);
            if applied == 0 || eg.at_budget() {
                break;
            }
        }

        // 3. Initial M5-port-cost extraction.
        let mut best = extract_best(&eg, eg.classes.len(), &model, wave_alloc);

        // 4. Bounded enumerative / MITM bitvector superoptimizer + persistent BLAKE3 cache lookup
        //    on multi-op pure integer sub-DAGs (`<= 6` ops, `<= 3` inputs, `i32`/`i64`).
        //    Skipped completely when synthesis is disabled and no cache is attached.
        if opts.enable_synth || cache.is_some() {
            let mut synth_unions = scratch_vec(0, wave_alloc);
            let check_classes = eg.classes.len();
            for cid in 0..check_classes {
                if eg.at_budget() {
                    break;
                }
                let cid_e = to_u32(cid);
                if eg.uf.find_ro(cid_e) != cid_e {
                    continue;
                }
                let Some(cur_choice) = best.get(cid).copied().flatten() else {
                    continue;
                };
                if cur_choice.cost <= model.simple_alu {
                    continue;
                }
                let Some((ty, bits)) = eg.class_ty_bits(cid_e) else {
                    continue;
                };
                let Some(dag) = extract_canonical_dag(&eg, best.as_slice(), cid_e, alloc) else {
                    continue;
                };
                let digest = dag.digest(cur_choice.cost);
                // A cache entry is only a hint. Replay the same exact proof as synthesis
                // against this DAG, even when synthesis itself is disabled.
                let cached = cache.as_deref().and_then(|c| c.get(&digest)).filter(|entry| {
                    match entry {
                        CachedRewrite::NoImprovement => true,
                        CachedRewrite::Better(prog) => {
                            prog.cost < cur_choice.cost && prove_carry_automaton_equiv(&dag, prog)
                        }
                    }
                });
                let outcome = match cached {
                    Some(entry) => {
                        stats.cache_hits = stats.cache_hits.saturating_add(1);
                        Some(entry)
                    }
                    None if opts.enable_synth => {
                        let result = synthesize_dag(&dag, cur_choice.cost, opts.synth_budget, &model);
                        if let (Some(c), Some(entry)) = (cache.as_deref_mut(), result) {
                            c.insert(digest, entry);
                        }
                        if let Some(CachedRewrite::Better(_)) = result {
                            stats.synth_wins = stats.synth_wins.saturating_add(1);
                            stats.rewrites_applied = stats.rewrites_applied.saturating_add(1);
                        }
                        result
                    }
                    None => None,
                };
                if let Some(CachedRewrite::Better(prog)) = outcome {
                    if let Some(new_eid) = inject_synth_prog(&mut eg, &prog, &dag.leaf_eids, ty, bits) {
                        synth_unions.push((cid_e, new_eid));
                    }
                }
            }

            if !synth_unions.is_empty() {
                let mut merged = false;
                for &(a, b) in synth_unions.as_slice() {
                    if eg.union(a, b) {
                        merged = true;
                    }
                }
                if merged {
                    eg.rebuild();
                    best = extract_best(&eg, eg.classes.len(), &model, wave_alloc);
                }
            }
        }

        // 5. Materialize strictly lower-M5-cost roots; memoize per e-class so shared DAG nodes emit once.
        let n_classes = eg.classes.len();
        let mut class_emitted = scratch_filled(n_classes, NONE, wave_alloc);
        let mut visiting = scratch_filled(n_classes, false, wave_alloc);

        for inst in range.start..range.end {
            let rel = inst - range.start;
            let eid = inst_eid.get(rel).copied().unwrap_or(NONE);
            if eid != NONE && !matches!(view.op(inst), Op::Iconst | Op::IconstWide) {
                let root = eg.uf.find(eid);
                let eid_idx = to_idx(eid);
                let before = if eid_idx < pre_classes {
                    class_cost(orig_best.as_slice(), eid)
                } else {
                    INF_COST
                };
                let after = class_cost(best.as_slice(), root);
                if after < before {
                    if let Some(new_val) = materialize_class(
                        root,
                        &mut eg,
                        best.as_slice(),
                        class_emitted.as_mut_slice(),
                        visiting.as_mut_slice(),
                        val_map.as_slice(),
                        &mut func,
                        ptr_bits,
                        at(view.locs, inst),
                        alloc,
                    )
                    {
                        set_at(&mut val_map, inst, new_val);
                        stats.cost_before = stats.cost_before.saturating_add(u64::from(before));
                        stats.cost_after = stats.cost_after.saturating_add(u64::from(after));
                        any_rewritten = true;
                        continue;
                    }
                }
            }
            let copied = copy_with_source_fixups(&view, inst, &val_map, &mut func, &mut fixups);
            set_at(&mut val_map, inst, copied);
            if eid != NONE {
                let root = eg.uf.find(eid);
                let ri = to_idx(root);
                if class_emitted.get(ri).copied().unwrap_or(NONE) == NONE {
                    set_at(class_emitted.as_mut_slice(), ri, copied);
                }
            }
        }
    }

    apply_source_fixups(&mut func, &val_map, &fixups, "unmapped operand in mach_egraph")?;
    if !any_rewritten {
        return Ok(MachEGraphOutput { func: view.to_func_in(alloc), stats });
    }
    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    let cleaned = dead(func.view(), alloc)?;
    Ok(MachEGraphOutput { func: cleaned, stats })
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::{
        Alloc, CacheDecodeError, CacheEncodeError, CachedRewrite, Flags, GuardedVec, IntCond,
        MAX_SYNTH_LEN, MachEGraphOpts, Op, SuperoptCache, SynthInst, SynthProg, Ty, View,
        optimize_mach_egraph, scratch_vec,
    };
    use crate::{
        builder::{Builder, Full, Param, Variadic},
        eval::{self, Outcome, Val},
        func::{BlockKind, Conv},
        tests::{must_err, must_ok},
    };

    fn collect_ops<'a>(view: View<'_>, alloc: Alloc<'a>) -> GuardedVec<'a, Op> {
        let mut ops = scratch_vec(view.len(), alloc);
        for i in 0..view.len() {
            ops.push(view.op(i));
        }
        ops
    }

    #[test]
    fn mach_egraph_discovers_cssc_smin_smax_umin_umax() {
        let alloc = TestHeap;
        let cases: [(IntCond, bool, Op); 4] = [
            (IntCond::Slt, true, Op::Smin),
            (IntCond::Sge, true, Op::Smax),
            (IntCond::Ult, true, Op::Umin),
            (IntCond::Ugt, true, Op::Umax),
        ];

        for &(cond, direct, expect_op) in &cases {
            let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(Ty::I64);
            let bv = b.param(Ty::I64);
            let cmp = b.icmp(cond, a, bv);
            let sel = if direct {
                b.select(Flags::NONE, cmp, a, bv)
            } else {
                b.select(Flags::NONE, cmp, bv, a)
            };
            b.ret(&[sel]);

            let func = must_ok(b.finish_checked());
            let out =
                must_ok(optimize_mach_egraph(func.view(), MachEGraphOpts::apple_m5(), None, alloc));

            assert!(
                out.stats.cost_after < out.stats.cost_before,
                "expected strict M5 cost drop for {cond:?}: {:?}",
                out.stats
            );
            let heap = blaze_own::Erased::new(alloc);
            let ops = collect_ops(out.func.view(), heap.handle());
            assert!(
                ops.as_slice().contains(&expect_op),
                "expected {expect_op:?} in {:?}", ops.as_slice()
            );
            assert!(
                !ops.as_slice().contains(&Op::Select),
                "expected Select eliminated into {expect_op:?}: {:?}", ops.as_slice()
            );

            for &(x, y) in &[
                (0u64, 0u64),
                (1, 2),
                (2, 1),
                (u64::MAX, 0),
                (0, u64::MAX),
                (u64::from_ne_bytes(i64::MIN.to_ne_bytes()), u64::from_ne_bytes(i64::MAX.to_ne_bytes())),
                (u64::from_ne_bytes(i64::MAX.to_ne_bytes()), u64::from_ne_bytes(i64::MIN.to_ne_bytes())),
                (42, 42),
            ] {
                let args = [Val::Int(x.into()), Val::Int(y.into())];
                let r_before = must_ok(eval::run_in(func.view(), &args, 10_000, alloc));
                let r_after = must_ok(eval::run_in(out.func.view(), &args, 10_000, alloc));
                assert_eq!(r_before, r_after, "min/max diverged on ({x:#x}, {y:#x}) for {cond:?}");
            }
        }
    }

    #[test]
    fn mach_egraph_discovers_rotr_bic_and_shift_add_mul9() {
        let alloc = TestHeap;

        // 1. `(x >> 13) | (x << 51)` -> `Rotr(x, 13)`
        {
            let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let c13 = b.iconst(Ty::I64, 13);
            let c51 = b.iconst(Ty::I64, 51);
            let hi = b.binary(Op::Lshr, Flags::NONE, x, c13);
            let lo = b.binary(Op::Shl, Flags::NONE, x, c51);
            let rot = b.binary(Op::Or, Flags::NONE, hi, lo);
            b.ret(&[rot]);

            let func = must_ok(b.finish_checked());
            let out =
                must_ok(optimize_mach_egraph(func.view(), MachEGraphOpts::apple_m5(), None, alloc));
            assert!(out.stats.cost_after < out.stats.cost_before, "{:?}", out.stats);
            let heap = blaze_own::Erased::new(alloc);
            let ops = collect_ops(out.func.view(), heap.handle());
            assert!(ops.as_slice().contains(&Op::Rotr), "expected Op::Rotr in {:?}", ops.as_slice());

            for &xv in &[0u64, 1, u64::MAX, 0x0123_4567_89AB_CDEF, 0x8000_0000_0000_0001] {
                let args = [Val::Int(xv.into())];
                let r0 = must_ok(eval::run_in(func.view(), &args, 10_000, alloc));
                let r1 = must_ok(eval::run_in(out.func.view(), &args, 10_000, alloc));
                assert_eq!(r0, r1, "rotr diverged on {xv:#x}");
                match r1 {
                    Outcome::Returned(vals) => {
                        assert_eq!(vals.as_slice(), &[Val::Int(xv.rotate_right(13).into())]);
                    }
                    other => panic!("unexpected {other:?}"),
                }
            }
        }

        // 2. `a & (b ^ -1)` -> `And(a, Not(b))` (fused AArch64 `bic`)
        {
            let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(Ty::I64);
            let bv = b.param(Ty::I64);
            let all_ones = b.iconst(Ty::I64, u128::from(u64::MAX));
            let inv = b.binary(Op::Xor, Flags::NONE, bv, all_ones);
            let bic = b.binary(Op::And, Flags::NONE, a, inv);
            b.ret(&[bic]);

            let func = must_ok(b.finish_checked());
            let out =
                must_ok(optimize_mach_egraph(func.view(), MachEGraphOpts::apple_m5(), None, alloc));
            assert!(out.stats.cost_after < out.stats.cost_before, "{:?}", out.stats);
            let heap = blaze_own::Erased::new(alloc);
            let ops = collect_ops(out.func.view(), heap.handle());
            assert!(ops.as_slice().contains(&Op::Not), "expected Op::Not (bic) in {:?}", ops.as_slice());
            assert!(ops.as_slice().contains(&Op::And), "expected Op::And (bic) in {:?}", ops.as_slice());
            assert!(!ops.as_slice().contains(&Op::Xor), "expected Xor(-1) eliminated: {:?}", ops.as_slice());

            for &(av, bval) in &[(0u64, 0u64), (u64::MAX, 0x0F0F), (0xCAFE_BABE, 0xDEAD_BEEF)] {
                let args = [Val::Int(av.into()), Val::Int(bval.into())];
                let r0 = must_ok(eval::run_in(func.view(), &args, 10_000, alloc));
                let r1 = must_ok(eval::run_in(out.func.view(), &args, 10_000, alloc));
                assert_eq!(r0, r1, "bic diverged on ({av:#x}, {bval:#x})");
            }
        }

        // 3. `x * 9` -> `Add(x, Shl(x, 3))` (fused AArch64 `add x, x, x, lsl #3` = 100 units!)
        {
            let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let nine = b.iconst(Ty::I64, 9);
            let prod = b.binary(Op::Mul, Flags::NONE, x, nine);
            b.ret(&[prod]);

            let func = must_ok(b.finish_checked());
            let out =
                must_ok(optimize_mach_egraph(func.view(), MachEGraphOpts::apple_m5(), None, alloc));
            assert!(out.stats.cost_after < out.stats.cost_before, "{:?}", out.stats);
            let heap = blaze_own::Erased::new(alloc);
            let ops = collect_ops(out.func.view(), heap.handle());
            assert!(!ops.as_slice().contains(&Op::Mul), "expected Mul eliminated: {:?}", ops.as_slice());
            assert!(ops.as_slice().contains(&Op::Shl), "expected Shl in {:?}", ops.as_slice());
            assert!(ops.as_slice().contains(&Op::Add), "expected Add in {:?}", ops.as_slice());

            for &xv in &[0u64, 1, 7, 123_456_789, u64::MAX] {
                let args = [Val::Int(xv.into())];
                let r0 = must_ok(eval::run_in(func.view(), &args, 10_000, alloc));
                let r1 = must_ok(eval::run_in(out.func.view(), &args, 10_000, alloc));
                assert_eq!(r0, r1, "mul9 diverged on {xv}");
            }
        }
    }

    #[test]
    fn enumerative_synthesizer_discovers_bitvector_identities_and_populates_cache() {
        let alloc = TestHeap;
        let mut cache = SuperoptCache::new_in(alloc);

        // 1. `(x | y) - (x & y)` -> synthesized to `Xor(x, y)` (300 -> 100)!
        let build_or_minus_and = || {
            let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let o = b.binary(Op::Or, Flags::NONE, x, y);
            let a = b.binary(Op::And, Flags::NONE, x, y);
            let d = b.binary(Op::Sub, Flags::NONE, o, a);
            b.ret(&[d]);
            must_ok(b.finish_checked())
        };

        let f1 = build_or_minus_and();
        let out1 =
            must_ok(optimize_mach_egraph(f1.view(), MachEGraphOpts::apple_m5(), Some(&mut cache), alloc));
        assert!(out1.stats.synth_wins >= 1, "expected synthesizer win: {:?}", out1.stats);
        assert_eq!(out1.stats.cache_hits, 0);
        assert!(out1.stats.cost_after < out1.stats.cost_before, "{:?}", out1.stats);
        let heap = blaze_own::Erased::new(alloc);
        let ops1 = collect_ops(out1.func.view(), heap.handle());
        assert!(ops1.as_slice().contains(&Op::Xor), "expected synthesized Xor in {:?}", ops1.as_slice());
        assert!(!ops1.as_slice().contains(&Op::Sub), "expected Sub eliminated: {:?}", ops1.as_slice());

        // Second run with the same cache MUST hit O(1) cache without re-running synthesis!
        let f1_again = build_or_minus_and();
        let out2 = must_ok(optimize_mach_egraph(
            f1_again.view(),
            MachEGraphOpts::apple_m5(),
            Some(&mut cache),
            alloc,
        ));
        assert!(out2.stats.cache_hits >= 1, "expected O(1) cache hit: {:?}", out2.stats);
        assert_eq!(out2.stats.synth_wins, 0, "should not re-synthesize on cache hit");

        for &(xv, yv) in &[
            (0u64, 0u64),
            (1, 2),
            (0xFFFF_0000, 0x00FF_FF00),
            (u64::MAX, 0x5555_5555_5555_5555),
            (0xDEAD_BEEF_CAFE_BABE, 0x0123_4567_89AB_CDEF),
        ] {
            let args = [Val::Int(xv.into()), Val::Int(yv.into())];
            let r0 = must_ok(eval::run_in(f1.view(), &args, 10_000, alloc));
            let r1 = must_ok(eval::run_in(out1.func.view(), &args, 10_000, alloc));
            let r2 = must_ok(eval::run_in(out2.func.view(), &args, 10_000, alloc));
            assert_eq!(r0, r1);
            assert_eq!(r0, r2);
        }

        // 2. `(x & y) + (x | y)` -> synthesized to `Add(x, y)` (300 -> 100)!
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I32), Param::of(Ty::I32)],
            &[Param::of(Ty::I32)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I32);
        let y = b.param(Ty::I32);
        let a = b.binary(Op::And, Flags::NONE, x, y);
        let o = b.binary(Op::Or, Flags::NONE, x, y);
        let s = b.binary(Op::Add, Flags::NONE, a, o);
        b.ret(&[s]);
        let f_add = must_ok(b.finish_checked());

        let out_add = must_ok(optimize_mach_egraph(
            f_add.view(),
            MachEGraphOpts::apple_m5(),
            Some(&mut cache),
            alloc,
        ));
        assert!(out_add.stats.synth_wins >= 1, "expected Add synthesis win: {:?}", out_add.stats);
        let heap = blaze_own::Erased::new(alloc);
        let ops_add = collect_ops(out_add.func.view(), heap.handle());
        assert!(ops_add.as_slice().contains(&Op::Add), "expected Add in {:?}", ops_add.as_slice());
        assert!(!ops_add.as_slice().contains(&Op::And), "expected And eliminated: {:?}", ops_add.as_slice());
        assert!(!ops_add.as_slice().contains(&Op::Or), "expected Or eliminated: {:?}", ops_add.as_slice());

        for &(xv, yv) in &[(0u32, 0u32), (1, u32::MAX), (0x1234_5678, 0x9ABC_DEF0), (u32::MAX, u32::MAX)] {
            let args = [Val::Int(u128::from(xv)), Val::Int(u128::from(yv))];
            let r0 = must_ok(eval::run_in(f_add.view(), &args, 10_000, alloc));
            let r1 = must_ok(eval::run_in(out_add.func.view(), &args, 10_000, alloc));
            assert_eq!(r0, r1);
        }
    }

    #[test]
    fn superopt_cache_round_trips_byte_for_byte_and_rejects_corruption() {
        let alloc = TestHeap;
        let mut cache = SuperoptCache::new_in(alloc);

        // Populate cache via real synthesis + negative cache entry.
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let o = b.binary(Op::Or, Flags::NONE, x, y);
        let a = b.binary(Op::And, Flags::NONE, x, y);
        let d = b.binary(Op::Sub, Flags::NONE, o, a);
        b.ret(&[d]);
        let func = must_ok(b.finish_checked());

        must_ok(optimize_mach_egraph(
            func.view(),
            MachEGraphOpts::apple_m5(),
            Some(&mut cache),
            alloc,
        ));
        cache.insert([0x42u8; 32], CachedRewrite::NoImprovement);
        assert!(cache.len() >= 2);

        // Encode -> Decode -> Re-encode must be byte-for-byte identical (Rule 26).
        let heap = blaze_own::Erased::new(alloc);
        let scratch = heap.handle();
        let bytes1 = crate::guard_vec(must_ok(cache.encode_bytes(scratch)), scratch);
        let mut decoded = must_ok(SuperoptCache::decode_bytes(bytes1.as_slice(), alloc));
        assert_eq!(decoded.len(), cache.len());
        let bytes2 = crate::guard_vec(must_ok(decoded.encode_bytes(scratch)), scratch);
        assert_eq!(bytes1.as_slice(), bytes2.as_slice(), "cache bytes must round-trip deterministically");

        // Decoded cache must serve O(1) cache hit with synthesis disabled.
        let opts_cache_only = MachEGraphOpts { enable_synth: false, ..MachEGraphOpts::apple_m5() };
        let out = must_ok(optimize_mach_egraph(func.view(), opts_cache_only, Some(&mut decoded), alloc));
        assert!(out.stats.cache_hits >= 1, "decoded cache should hit: {:?}", out.stats);
        assert!(out.stats.cost_after < out.stats.cost_before);

        // Reject corrupted magic.
        let mut bad_magic = crate::guard_vec(with alloc = scratch { bytes1.clone_in() }, scratch);
        bad_magic.as_mut_slice()[0] = b'X';
        assert_eq!(
            must_err(SuperoptCache::decode_bytes(bad_magic.as_slice(), alloc)),
            CacheDecodeError::BadMagic
        );

        // Reject corrupted payload (BLAKE3 integrity seal mismatch).
        let mut bad_payload = crate::guard_vec(with alloc = scratch { bytes1.clone_in() }, scratch);
        let mid = bad_payload.len() / 2;
        bad_payload.as_mut_slice()[mid] ^= 0x01;
        assert_eq!(
            must_err(SuperoptCache::decode_bytes(bad_payload.as_slice(), alloc)),
            CacheDecodeError::BadDigest
        );

        // Reject corrupted digest byte.
        let mut bad_digest = crate::guard_vec(with alloc = scratch { bytes1.clone_in() }, scratch);
        let last = bad_digest.len() - 1;
        bad_digest.as_mut_slice()[last] ^= 0x80;
        assert_eq!(
            must_err(SuperoptCache::decode_bytes(bad_digest.as_slice(), alloc)),
            CacheDecodeError::BadDigest
        );

        // Reject truncated buffer.
        assert_eq!(
            must_err(SuperoptCache::decode_bytes(&bytes1.as_slice()[..16], alloc)),
            CacheDecodeError::Truncated
        );

        // Public insertion can supply a program longer than the fixed instruction array.
        cache.insert([0x42; 32], CachedRewrite::Better(SynthProg {
            num_inputs: 1,
            len: u8::MAX,
            bits: 64,
            cost: 1,
            insts: [SynthInst::NOP; MAX_SYNTH_LEN],
        }));
        let encoded = cache.encode_bytes(scratch).map(|bytes| crate::guard_vec(bytes, scratch));
        assert!(matches!(encoded, Err(CacheEncodeError::InvalidEntry)));
    }
}
