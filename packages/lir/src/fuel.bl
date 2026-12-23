//! Deterministic LIR fuel-accounting & cooperative-preemption pass (`blaze_lir::fuel`).
//!
//! Instruments a verified LIR [`Func`] so that untrusted multi-tenant serverless state machines
//! cannot execute unbounded CPU instructions without yielding or trapping:
//!
//! 1. **Entry accounting:** every function entry charges its configured entry cost before
//!    executing the function body, bounding non-looping calls and recursion.
//! 2. **Backedge accounting:** every DFS cycle-closing backedge `(src -> dst)` in the reachable
//!    CFG (covering both reducible natural loops and irreducible multi-entry loops) is split
//!    through a deterministic fuel guard block that decrements the remaining fuel counter and
//!    branches to a cold exhaustion block when `fuel < cost` (preventing unsigned underflow
//!    wraparound).
//! 3. **Zero overhead when disabled:** [`FuelPolicy::Disabled`] returns immediately without
//!    mutating a single byte of the function.
//!
//! Every instrumented output is checked by [`crate::verify::verify_in`] before replacing the
//! input function, and is verified graph-theoretically by [`crate::tenant_cert::verify_fuel_coverage`].

use core::{alloc::Allocator, fmt};

use blaze_own::{Alloc, Erased, cap};
use crate::{GuardedVec, guard_filled, guard_vec};

use crate::{
    Block, Flags, Func, IntCond, Op, Ty, Value, View,
    cfg::CfgAnalysis,
    func::{BlockKind, Conv, Ext, NONE, ParamKind, ParamRec, RefId, RefKind, SigId, SigRec},
    op::{Field, RewriteSink, Target, rewrite_fields},
    simplify::dce::{ValFixup, copy_remapped_with_fixups, push_mapped_extra},
    verify::{self, VerifyError},
};

/// Default LIR `Op::Trap` code emitted when a tenant exhausts its fuel budget.
///
/// Placed at `0xfe12` immediately after `coroutine::RESUMED_TRAP` (`0xfe10`) and
/// `coroutine::TAG_TRAP` (`0xfe11`), strictly below the emitter's own `BRK_DIV_ZERO` (`0xff00`)
/// so every backend lowers it directly to AArch64 `brk #0xfe12`.
pub const FUEL_EXHAUSTED_TRAP: u32 = 0xfe12;

/// AArch64 callee-saved register pinned for the tenant fuel pointer / remaining budget across
/// internal SCC call chains (`blaze_emit::opt::abi::PINNED_SCC_GPRS = [28, 27, 26, 25]`:
/// `x28` carries the task/state arena pointer and `x27` carries the tenant fuel pointer with
/// zero argument moves or spills on the hot path).
pub const A64_FUEL_PINNED_REG: u8 = 27;

/// Deterministic static per-instruction fuel weights (`OpCost`).
///
/// Straight-line / acyclic basic-block weights are coalesced into ONE charge per superblock
/// entry and ONE charge per loop backedge (see [`FuelCostModel::WeightedSuperblock`]).
pub struct OpCost;

impl OpCost {
    /// Zero-cost SSA parameters and storage-lifetime / proof markers.
    pub const ZERO: u64 = 0;
    /// Scalar ALU, bitwise, shifts, comparisons, constants, conversions, and control flow.
    pub const ALU: u64 = 1;
    /// SIMD / vector lane & collective arithmetic operations.
    pub const SIMD: u64 = 2;
    /// Memory loads, stores, bulk copies, and masked/gather/scatter accesses.
    pub const MEM: u64 = 3;
    /// Integer/float multiplication, division, remainder, sqrt, and FMA operations.
    pub const MUL_DIV: u64 = 4;
    /// Calls, invokes, tail calls, opaque target intrinsics, and inline assembly.
    pub const CALL: u64 = 5;
}

/// Returns the deterministic static fuel weight ([`OpCost`]) of a single LIR instruction `(op, ty)`.
/// Without the intrinsic identity, this conservatively charges the full call cost.
/// [`block_weighted_cost`] resolves names to charge register-only intrinsics less.
pub fn op_cost(op: Op, ty: Ty) -> u64 {
    match op {
        Op::Param | Op::SlotLive | Op::SlotDead | Op::Assume => OpCost::ZERO,

        Op::Call
        | Op::CallIndirect
        | Op::Invoke
        | Op::InvokeIndirect
        | Op::TailCall
        | Op::TailCallIndirect
        | Op::Asm
        | Op::AsmBr
        | Op::TargetIntrinsic => OpCost::CALL,

        Op::Mul
        | Op::Umulhi
        | Op::Smulhi
        | Op::UmulOverflow
        | Op::SmulOverflow
        | Op::Udiv
        | Op::Sdiv
        | Op::Urem
        | Op::Srem
        | Op::Fmul
        | Op::Fdiv
        | Op::Frem
        | Op::Sqrt
        | Op::Fma
        | Op::Fmuladd
        | Op::ReduceMul
        | Op::ReduceFmul => OpCost::MUL_DIV,

        Op::Load
        | Op::Store
        | Op::Memcpy
        | Op::Memmove
        | Op::Memset
        | Op::Memcmp
        | Op::AtomicLoad
        | Op::AtomicStore
        | Op::AtomicRmw
        | Op::Cmpxchg
        | Op::Fence
        | Op::MaskedLoad
        | Op::MaskedStore
        | Op::Gather
        | Op::Scatter => OpCost::MEM,

        Op::Splat
        | Op::Extract
        | Op::Insert
        | Op::Shuffle
        | Op::Swizzle
        | Op::ReduceAdd
        | Op::ReduceAnd
        | Op::ReduceOr
        | Op::ReduceXor
        | Op::ReduceUmin
        | Op::ReduceUmax
        | Op::ReduceSmin
        | Op::ReduceSmax
        | Op::ReduceFadd
        | Op::ReduceFmin
        | Op::ReduceFmax
        | Op::Bitmask => OpCost::SIMD,

        Op::Iconst
        | Op::IconstWide
        | Op::Fconst
        | Op::FconstWide
        | Op::Vconst
        | Op::Null
        | Op::Uninit
        | Op::Add
        | Op::Sub
        | Op::Neg
        | Op::And
        | Op::Or
        | Op::Xor
        | Op::Not
        | Op::Shl
        | Op::Lshr
        | Op::Ashr
        | Op::Rotl
        | Op::Rotr
        | Op::UaddSat
        | Op::SaddSat
        | Op::UsubSat
        | Op::SsubSat
        | Op::Umin
        | Op::Umax
        | Op::Smin
        | Op::Smax
        | Op::UaddOverflow
        | Op::SaddOverflow
        | Op::UsubOverflow
        | Op::SsubOverflow
        | Op::Clz
        | Op::Ctz
        | Op::Popcnt
        | Op::Bswap
        | Op::Bitrev
        | Op::Icmp
        | Op::Fcmp
        | Op::Select
        | Op::Zext
        | Op::Sext
        | Op::Trunc
        | Op::Fpext
        | Op::Fptrunc
        | Op::FptoUi
        | Op::FptoSi
        | Op::UitoFp
        | Op::SitoFp
        | Op::Bitcast
        | Op::Fadd
        | Op::Fsub
        | Op::FminNum
        | Op::FmaxNum
        | Op::Fminimum
        | Op::Fmaximum
        | Op::Fcopysign
        | Op::Fneg
        | Op::Fabs
        | Op::Floor
        | Op::Ceil
        | Op::Ftrunc
        | Op::Nearest
        | Op::Fround
        | Op::Freeze
        | Op::PtrAdd
        | Op::PtrAddr
        | Op::Expose
        | Op::FromExposed
        | Op::PtrWithAddr
        | Op::FuncAddr
        | Op::DataAddr
        | Op::TlsAddr
        | Op::SlotAddr
        | Op::Project
        | Op::FrameAddress
        | Op::ReturnAddress
        | Op::StackPointer
        | Op::Jump
        | Op::Br
        | Op::Switch
        | Op::Return
        | Op::Unreachable
        | Op::Trap
        | Op::Resume
        | Op::Suspend
        | Op::Cancelled
        | Op::AddrSpaceCast
        | Op::GpuBarrier
        | Op::SubgroupOp
        | Op::GpuBuiltin
        | Op::GpuDiscard
        | Op::GpuDeriv
        | Op::TexSample
        | Op::RayQuery
        | Op::DynAlloca
        | Op::StackSave
        | Op::StackRestore => {
            if ty.lanes() > 1 {
                OpCost::SIMD
            } else {
                OpCost::ALU
            }
        }
    }
}

/// Computes the deterministic static [`OpCost`] sum of all instructions in `block` (clamped to
/// at least `1` so every block drains fuel strictly). Charge the maximum for a
/// missing instruction type or an undecodable opcode in an unchecked view.
pub fn block_weighted_cost(view: &View<'_>, block: u32) -> u64 {
    let mut total = 0u64;
    for inst in view.block(Block(block)) {
        let (Some(op), Some(&ty)) = (view.checked_op(inst), view.tys.get(inst)) else {
            return u64::MAX;
        };
        let cost = if op == Op::TargetIntrinsic && view.is_pure_target_intrinsic(inst) {
            OpCost::SIMD
        } else {
            op_cost(op, Ty(ty))
        };
        total = total.saturating_add(cost);
    }
    total.max(1)
}

/// Computes the worst-case (maximum) acyclic forward-path [`OpCost`] sum starting at each block
/// `b` in the DAG formed by removing `backedges` from `view`'s reachable CFG.
///
/// This coalesces straight-line and acyclic diamond regions into a single conservative charge
/// at superblock entry (`max_acyclic[0]`) and a single charge per loop backedge targeting `dst`
/// (`max_acyclic[dst]`), eliminating per-basic-block fuel checks inside acyclic code.
fn compute_superblock_weights<'s, A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &CfgAnalysis<A>,
    backedges: &[(u32, u32)],
    scratch: Alloc<'s>,
) -> Result<GuardedVec<'s, u64>, FuelError> {
    let blocks = view.blocks();
    let mut own_cost = crate::scratch_vec(blocks, scratch);
    for b in 0..blocks {
        own_cost.push(block_weighted_cost(view, to_u32(b)?));
    }
    let mut max_path = guard_vec(with alloc = scratch { cap::Vec::from_slice(&own_cost) }, scratch);

    // Traverse reachable blocks in reverse RPO (topological order of the DAG with backedges
    // removed; bounded fixpoint guarantees convergence even on non-tree cross-edges).
    let max_rounds = blocks.saturating_add(1);
    for _ in 0..max_rounds {
        let mut changed = false;
        for &b in cfg.rpo.iter().rev() {
            let mut best_succ = 0u64;
            for &succ in cfg.succs(b) {
                if !contains_edge(backedges, b, succ) {
                    let s_cost = max_path.get(crate::index(succ)).copied().ok_or(FuelError::TooLarge)?;
                    if s_cost > best_succ {
                        best_succ = s_cost;
                    }
                }
            }
            let cand = own_cost.get(crate::index(b)).ok_or(FuelError::TooLarge)?.saturating_add(best_succ);
            let path = max_path.get_mut(crate::index(b)).ok_or(FuelError::TooLarge)?;
            if cand > *path {
                *path = cand;
                changed = true;
            }
        }
        if !changed {
            return Ok(max_path);
        }
    }
    Err(FuelError::TooLarge)
}

/// Exclusive upper bound on valid LIR trap codes (matches `blaze_code::trap::DIV_ZERO`).
const MAX_LIR_TRAP_CODE: u32 = 0xff00;

/// Where the instrumented function obtains its `*mut u64` fuel counter pointer.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FuelSource {
    /// Use an existing `Ty::PTR` entry parameter at 0-based index `param`.
    Param(u32),
    /// Append a hidden trailing `fuel_ptr: ptr` parameter to the function's entry block and
    /// signature (`head.sig`), leaving any existing callee signatures untouched.
    AppendHiddenParam,
    /// Load the fuel counter's address via `Op::DataAddr(ref_id)` (`RefKind::Static` or `Data`).
    StaticRef(RefId),
}

/// How the instrumented function reacts when `remaining_fuel < cost`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FuelExhaustedAction {
    /// Store `0` into `*fuel_ptr` and execute `Op::Trap(code)` in a cold block.
    Trap { code: u32 },
    /// Store `0` into `*fuel_ptr` and invoke a host hook `callee(fuel_ptr: ptr)` (e.g.
    /// `__blaze_fuel_exhausted`).
    ///
    /// When `resume_after_refill` is `false`, a defensive `Op::Trap(FUEL_EXHAUSTED_TRAP)`
    /// follows the call so a misbehaving hook cannot resume execution. When `true`, the hook
    /// cooperatively yields and refills `*fuel_ptr` before returning, and control resumes cleanly.
    CallHook {
        callee: RefId,
        conv: Conv,
        resume_after_refill: bool,
    },
}

/// How fuel costs are charged at function entry and each loop backedge.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FuelCostModel {
    /// Deterministic static [`OpCost`]-weighted superblock accounting (`ALU=1`, `SIMD=2`,
    /// `MEM=3`, `MUL_DIV=4`, `CALL=5`), coalescing straight-line / acyclic basic-block weights
    /// into ONE charge at function entry and ONE charge per loop backedge (targeting the loop's
    /// superblock).
    WeightedSuperblock,
    /// Charge a fixed cost (`>= 1`) at function entry and at every backedge.
    Fixed { entry: u64, backedge: u64 },
    /// Charge `base + per_inst * non_param_insts` (clamped to `>= 1`) for the entry block and
    /// each backedge's source block.
    BlockWeighted { base: u64, per_inst: u64 },
}

impl FuelCostModel {
    /// Computes the entry fuel cost for entry block `0`, given precomputed `superblock_weights`.
    pub fn entry_cost(&self, view: &View<'_>, superblock_weights: &[u64]) -> u64 {
        match *self {
            FuelCostModel::WeightedSuperblock => {
                superblock_weights.first().copied().unwrap_or(1).max(1)
            }
            FuelCostModel::Fixed { entry, .. } => entry,
            FuelCostModel::BlockWeighted { base, per_inst } => {
                let body_insts = block_body_insts(view, 0);
                base.saturating_add(per_inst.saturating_mul(body_insts))
            }
        }
    }

    /// Computes the backedge fuel cost for a cycle-closing edge `(src_block -> dst_block)`,
    /// given precomputed `superblock_weights`.
    pub fn backedge_cost(
        &self,
        view: &View<'_>,
        src_block: u32,
        dst_block: u32,
        superblock_weights: &[u64],
    ) -> u64 {
        match *self {
            FuelCostModel::WeightedSuperblock => superblock_weights
                .get(crate::index(dst_block))
                .copied()
                .unwrap_or(1)
                .max(1),
            FuelCostModel::Fixed { backedge, .. } => backedge,
            FuelCostModel::BlockWeighted { base, per_inst } => {
                let body_insts = block_body_insts(view, src_block);
                base.saturating_add(per_inst.saturating_mul(body_insts))
            }
        }
    }

    /// Minimum charge guaranteed by this model at any single guard site.
    pub const fn min_possible_charge(&self) -> u64 {
        match *self {
            FuelCostModel::WeightedSuperblock => 1,
            FuelCostModel::Fixed { entry, backedge } => {
                if entry < backedge { entry } else { backedge }
            }
            FuelCostModel::BlockWeighted { base, per_inst } => {
                // Every valid LIR block has at least 1 non-param instruction (its terminator).
                base.saturating_add(per_inst)
            }
        }
    }
}

/// Configuration for [`FuelPolicy::Enabled`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FuelConfig {
    pub source: FuelSource,
    pub on_exhausted: FuelExhaustedAction,
    pub cost: FuelCostModel,
}

impl FuelConfig {
    /// Standard trap-on-exhaustion policy reading `*mut u64` from an existing `Ty::PTR` entry param
    /// with [`FuelCostModel::WeightedSuperblock`] static instruction-weighted accounting.
    pub const fn trap_on_param(param: u32) -> Self {
        Self {
            source: FuelSource::Param(param),
            on_exhausted: FuelExhaustedAction::Trap { code: FUEL_EXHAUSTED_TRAP },
            cost: FuelCostModel::WeightedSuperblock,
        }
    }

    /// Standard trap-on-exhaustion policy appending a hidden trailing `fuel_ptr: ptr` param
    /// (lowered in AArch64 opt PinnedScc to callee-saved `x27`) with
    /// [`FuelCostModel::WeightedSuperblock`] static instruction-weighted accounting.
    pub const fn trap_with_hidden_param() -> Self {
        Self {
            source: FuelSource::AppendHiddenParam,
            on_exhausted: FuelExhaustedAction::Trap { code: FUEL_EXHAUSTED_TRAP },
            cost: FuelCostModel::WeightedSuperblock,
        }
    }
}

/// Opt-in policy controlling whether [`instrument_fuel`] transforms a function.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FuelPolicy {
    /// Leave the function 100% bit-for-bit untouched (zero overhead on non-tenant code).
    Disabled,
    /// Instrument function entry and every cycle-closing backedge with deterministic fuel checks.
    Enabled(FuelConfig),
}

/// Deterministic summary returned by [`instrument_fuel`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct FuelReport {
    /// Whether instrumentation ran (`false` for [`FuelPolicy::Disabled`]).
    pub instrumented: bool,
    /// Number of entry fuel guards inserted (`0` when disabled, `1` when enabled).
    pub entry_checks: u32,
    /// Number of backedge trampoline fuel guards inserted.
    pub backedge_checks: u32,
    /// Number of non-plain backedge header guards inserted (e.g. unwind/label backedges).
    pub header_checks: u32,
    /// Minimum fuel cost charged at any inserted guard site (`0` when disabled).
    pub min_charge: u64,
    /// Entry parameter index of `fuel_ptr`, if sourced from a parameter.
    pub fuel_param: Option<u32>,
}

impl FuelReport {
    pub const DISABLED: Self = Self {
        instrumented: false,
        entry_checks: 0,
        backedge_checks: 0,
        header_checks: 0,
        min_charge: 0,
        fuel_param: None,
    };

    /// Total number of fuel guard sites inserted into the function.
    #[inline]
    pub const fn total_checks(&self) -> u32 {
        self.entry_checks
            .saturating_add(self.backedge_checks)
            .saturating_add(self.header_checks)
    }
}

/// Typed refusal returned by [`instrument_fuel`] (rule 3 `no-fallback`, rule 19 `errors-name-the-thing`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FuelError {
    /// The input function has zero basic blocks.
    EmptyFunction,
    /// The input function failed LIR verification before instrumentation.
    InputVerify(VerifyError),
    /// The instrumented function failed LIR verification (internal pass bug).
    OutputVerify(VerifyError),
    /// Configured fuel cost is zero (would allow unbounded execution without draining fuel).
    ZeroFuelCost,
    /// Trap code collides with emitter-reserved codes (`>= 0xff00`).
    InvalidTrapCode { code: u32 },
    /// `FuelSource::Param(param)` does not name a `Ty::PTR` entry parameter.
    InvalidFuelParam { param: u32 },
    /// `FuelSource::StaticRef(ref_id)` does not name a `Static` or `Data` row in `refs`.
    InvalidStaticRef { ref_id: RefId },
    /// `FuelExhaustedAction::CallHook` callee does not name a `Func` row in `refs`.
    InvalidHookCallee { callee: RefId },
    /// Function has a variadic signature, which cannot append a hidden trailing parameter.
    VariadicCannotAppendParam,
    /// Instrumented function exceeds LIR's `u32` block/instruction/table index limits.
    TooLarge,
}

impl fmt::Display for FuelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            FuelError::EmptyFunction => f.write_str("cannot instrument fuel on an empty LIR function"),
            FuelError::InputVerify(e) => write!(f, "input LIR failed verification before fuel pass: {e}"),
            FuelError::OutputVerify(e) => write!(f, "fuel-instrumented LIR failed verification: {e}"),
            FuelError::ZeroFuelCost => f.write_str("fuel cost model must charge at least 1 unit per check"),
            FuelError::InvalidTrapCode { code } => {
                write!(f, "fuel trap code {code:#x} must be strictly below {MAX_LIR_TRAP_CODE:#x}")
            }
            FuelError::InvalidFuelParam { param } => {
                write!(f, "fuel parameter index {param} is not a valid `ptr` entry parameter")
            }
            FuelError::InvalidStaticRef { ref_id } => {
                write!(f, "fuel static reference {ref_id} does not name a Static or Data ref")
            }
            FuelError::InvalidHookCallee { callee } => {
                write!(f, "fuel exhaustion hook {callee} does not name a Func ref")
            }
            FuelError::VariadicCannotAppendParam => {
                f.write_str("cannot append hidden fuel_ptr parameter to a C-variadic function")
            }
            FuelError::TooLarge => f.write_str("fuel-instrumented function exceeds u32 LIR table limits"),
        }
    }
}

impl core::error::Error for FuelError {}

/// Instruments `func` in place according to `policy`.
///
/// - When `policy == FuelPolicy::Disabled`, returns `Ok(FuelReport::DISABLED)` immediately with
///   zero allocations and zero mutations.
/// - When `policy == FuelPolicy::Enabled(cfg)`, verifies the input LIR, inserts an entry fuel
///   check and a fuel check on every DFS cycle-closing backedge, verifies the resulting LIR with
///   [`verify::verify_in`], and atomically replaces `*func`.
pub fn instrument_fuel<A: Allocator + Copy>(
    func: &mut Func<A>,
    policy: FuelPolicy,
) -> Result<FuelReport, FuelError> {
    let FuelPolicy::Enabled(config) = policy else {
        return Ok(FuelReport::DISABLED);
    };
    let alloc = *func.allocator();
    let (rebuilt, report) = instrument_fuel_view(func.view(), config, alloc)?;
    *func = rebuilt;
    Ok(report)
}

/// Functional (pure) entry point: returns a newly allocated, verified, fuel-instrumented
/// [`Func`] from `view` in `alloc` without mutating the input.
pub fn instrument_fuel_view<A: Allocator + Copy>(
    view: View<'_>,
    config: FuelConfig,
    alloc: A,
) -> Result<(Func<A>, FuelReport), FuelError> {
    if view.blocks() == 0 {
        return Err(FuelError::EmptyFunction);
    }
    verify::verify_in(view, alloc).map_err(FuelError::InputVerify)?;
    validate_config(&view, config)?;

    let orig_blocks = view.blocks();
    let orig_insts = view.len();

    let arena = Erased::new(alloc);
    let scratch = arena.handle();
    // 1. Identify all DFS cycle-closing backedges `(src -> dst)` in the reachable CFG.
    //    By the White-Path Theorem, every directed cycle in ANY CFG (reducible or irreducible)
    //    traverses at least one edge targeting a Gray ancestor on the DFS stack.
    let (backedges, superblock_weights) = {
        let cfg = CfgAnalysis::build(&view, alloc);
        // An incomplete CFG could hide a cycle or underestimate the cost of a path.
        if !cfg.dom_settled {
            return Err(FuelError::TooLarge);
        }
        let edges = find_dfs_backedges(&cfg, scratch)?;
        let weights = compute_superblock_weights(&view, &cfg, &edges, scratch)?;
        (edges, weights)
    };

    // 2. Partition backedges into:
    //    - Plain (`Jump`/`Br`/`Switch`) target slots -> split via edge trampoline blocks.
    //    - Non-plain (`Invoke`/`AsmBr`/`Suspend`) edges -> split at target block head after params.
    let mut header_check = guard_filled(orig_blocks, false, scratch);
    let mut trampolines = guard_vec(cap::Vec::<TrampolineSpec<'_>>::new(), scratch);
    // Index the contiguous targets of each source block. Within each slice the
    // rewrite consumes split edges in operand order, including duplicate destinations.
    let mut starts = crate::scratch_vec(orig_blocks.checked_add(1).ok_or(FuelError::TooLarge)?, scratch);
    for b in 0..orig_blocks {
        starts.push(trampolines.len());
        let src = to_u32(b)?;
        let term = view.terminator(Block(src));
        let fields = view.op(term).info().layout.fields();
        if fields.contains(&Field::Target) {
            let mut ordinal = 0;
            let complete = view.each_plain_target(term, |target| {
                let dst = target.block.0;
                if contains_edge(&backedges, src, dst) {
                    trampolines.push(TrampolineSpec {
                        ordinal,
                        target,
                        cost: config.cost.backedge_cost(&view, src, dst, &superblock_weights),
                        check_blk: NONE,
                        debit_blk: NONE,
                        exhausted_blk: NONE,
                    });
                }
                ordinal += 1;
            });
            if !complete {
                return Err(FuelError::InputVerify(verify::inst(
                    &view, term, "invalid plain branch layout",
                )));
            }
        } else if fields.contains(&Field::Block) || fields.contains(&Field::Blocks) {
            let mut valid = true;
            crate::cfg::for_each_succ(&view, src, |dst| {
                if contains_edge(&backedges, src, dst) {
                    match header_check.get_mut(crate::index(dst)) {
                        Some(flag) => *flag = true,
                        None => valid = false,
                    }
                }
            });
            if !valid {
                return Err(FuelError::InputVerify(verify::inst(&view, term, "invalid fuel successor")));
            }
        }
    }
    starts.push(trampolines.len());

    // 3. Assign exact output block numbers upfront so every branch/jump target is known on emit.
    let mut next_blk: u32 = 0;
    let alloc_blk = |next: &mut u32| -> Result<u32, FuelError> {
        let id = *next;
        *next = next.checked_add(1).ok_or(FuelError::TooLarge)?;
        Ok(id)
    };

    // Entry block 0 splits into: [0: params + entry check] -> [entry_debit] -> [entry_body]
    //                                                      -> [entry_exhausted]
    let entry_check_blk = alloc_blk(&mut next_blk)?;
    let entry_debit_blk = alloc_blk(&mut next_blk)?;
    let entry_exhausted_blk = alloc_blk(&mut next_blk)?;
    let entry_body_blk = alloc_blk(&mut next_blk)?;

    let mut blk_map = guard_filled(orig_blocks, NONE, scratch);
    let mut hdr_debit = guard_filled(orig_blocks, NONE, scratch);
    let mut hdr_exhausted = guard_filled(orig_blocks, NONE, scratch);
    let mut hdr_body = guard_filled(orig_blocks, NONE, scratch);
    *blk_map.first_mut().ok_or(FuelError::EmptyFunction)? = entry_check_blk;

    for b in 1..orig_blocks {
        *blk_map.get_mut(b).ok_or(FuelError::TooLarge)? = alloc_blk(&mut next_blk)?;
        if *header_check.get(b).ok_or(FuelError::TooLarge)? {
            *hdr_debit.get_mut(b).ok_or(FuelError::TooLarge)? = alloc_blk(&mut next_blk)?;
            *hdr_exhausted.get_mut(b).ok_or(FuelError::TooLarge)? = alloc_blk(&mut next_blk)?;
            *hdr_body.get_mut(b).ok_or(FuelError::TooLarge)? = alloc_blk(&mut next_blk)?;
        }
    }

    for t in trampolines.iter_mut() {
        t.check_blk = alloc_blk(&mut next_blk)?;
        t.debit_blk = alloc_blk(&mut next_blk)?;
        t.exhausted_blk = alloc_blk(&mut next_blk)?;
    }

    let splits = |b: usize| {
        let start = *starts.get(b).ok_or(FuelError::TooLarge)?;
        let end = *starts.get(b + 1).ok_or(FuelError::TooLarge)?;
        trampolines.get(start..end).ok_or(FuelError::TooLarge)
    };

    // 4. Clone function metadata tables and prepare any added signature rows.
    let mut out = copy_tables_empty_code(&view, alloc);
    let fuel_param_idx = match config.source {
        FuelSource::Param(p) => Some(p),
        FuelSource::AppendHiddenParam => {
            let own = view.sig(SigId(view.head.sig));
            if own.bits & SigRec::VARIADIC != 0 {
                return Err(FuelError::VariadicCannotAppendParam);
            }
            let first = to_u32(out.sig_params.len())?;
            out.sig_params.extend_from_slice(own.params);
            out.sig_params.push(ParamRec {
                facts: 0,
                ty: Ty::PTR.0,
                ext: Ext::None.to_byte(),
                kind: ParamKind::Value.to_byte(),
            });
            out.sig_params.extend_from_slice(own.rets);
            let new_params = own.params.len().checked_add(1).ok_or(FuelError::TooLarge)?;
            let Ok(params_u16) = u16::try_from(new_params) else { return Err(FuelError::TooLarge); };
            let Ok(rets_u16) = u16::try_from(own.rets.len()) else { return Err(FuelError::TooLarge); };
            let new_sig = to_u32(out.sigs.len())?;
            out.sigs.push(SigRec {
                first,
                params: params_u16,
                rets: rets_u16,
                conv: own.conv,
                bits: own.bits,
                pad: [0; 2],
            });
            out.head.sig = new_sig;
            Some(to_u32(own.params.len())?)
        }
        FuelSource::StaticRef(_) => None,
    };

    let hook_sig: Option<SigId> = match config.on_exhausted {
        FuelExhaustedAction::Trap { .. } => None,
        FuelExhaustedAction::CallHook { conv, .. } => {
            let first = to_u32(out.sig_params.len())?;
            out.sig_params.push(ParamRec {
                facts: 0,
                ty: Ty::PTR.0,
                ext: Ext::None.to_byte(),
                kind: ParamKind::Value.to_byte(),
            });
            let id = to_u32(out.sigs.len())?;
            out.sigs.push(SigRec {
                first,
                params: 1,
                rets: 0,
                conv: conv.to_byte(),
                bits: 0,
                pad: [0; 2],
            });
            Some(SigId(id))
        }
    };

    let mut val_map = guard_filled(orig_insts, NONE, scratch);
    let mut fixups: crate::GuardedVec<'_, ValFixup> = crate::scratch_vec(0, scratch);
    let mut min_charge = u64::MAX;

    // 5. Emit output block 0 (entry params + entry fuel guard), entry_debit, entry_exhausted,
    //    and entry_body.
    let entry_range = view.block(Block(0));
    let entry_params = view.params(Block(0));
    let entry_cost = config.cost.entry_cost(&view, &superblock_weights);
    if entry_cost == 0 {
        return Err(FuelError::ZeroFuelCost);
    }
    min_charge = min_charge.min(entry_cost);

    begin_block(&mut out, view.block_kind(Block(0)))?;
    for old_p in entry_params.start..entry_params.end {
        let new_p = copy_remapped_with_fixups(&view, old_p, &val_map, Some(&blk_map), &mut out, &mut fixups);
        *val_map.get_mut(old_p).ok_or(FuelError::TooLarge)? = new_p;
    }
    let fuel_ptr_val: u32 = match config.source {
        FuelSource::Param(p) => *val_map.get(crate::index(p)).ok_or(FuelError::TooLarge)?,
        FuelSource::AppendHiddenParam => emit_param(&mut out, Ty::PTR)?,
        FuelSource::StaticRef(ref_id) => emit_data_addr(&mut out, ref_id)?,
    };

    let (v_cur_e, v_cost_e) =
        emit_guard_check(&mut out, fuel_ptr_val, entry_cost, entry_exhausted_blk, entry_debit_blk)?;

    // entry_debit_blk
    begin_block(&mut out, BlockKind::Normal)?;
    emit_guard_debit(&mut out, fuel_ptr_val, v_cur_e, v_cost_e, entry_body_blk, &[])?;

    // entry_exhausted_blk (Cold)
    begin_block(&mut out, BlockKind::Cold)?;
    emit_guard_exhausted(&mut out, fuel_ptr_val, config.on_exhausted, hook_sig, entry_body_blk, &[])?;

    // entry_body_blk (all non-param instructions of original block 0)
    begin_block(&mut out, view.block_kind(Block(0)))?;
    emit_block_body(
        &view,
        entry_params.end..entry_range.end,
        splits(0)?,
        &mut val_map,
        &blk_map,
        &mut out,
        &mut fixups,
    )?;

    // 6. Emit original blocks `1..orig_blocks`.
    let mut header_checks: u32 = 0;
    for b in 1..orig_blocks {
        let b_u32 = to_u32(b)?;
        let range = view.block(Block(b_u32));
        let kind = view.block_kind(Block(b_u32));
        if *header_check.get(b).ok_or(FuelError::TooLarge)? {
            let params = view.params(Block(b_u32));
            let cost = config
                .cost
                .backedge_cost(&view, b_u32, b_u32, &superblock_weights);
            if cost == 0 {
                return Err(FuelError::ZeroFuelCost);
            }
            min_charge = min_charge.min(cost);
            header_checks = header_checks.saturating_add(1);

            begin_block(&mut out, kind)?;
            for old_p in params.start..params.end {
                let new_p = copy_remapped_with_fixups(&view, old_p, &val_map, Some(&blk_map), &mut out, &mut fixups);
                *val_map.get_mut(old_p).ok_or(FuelError::TooLarge)? = new_p;
            }
            let exhausted = *hdr_exhausted.get(b).ok_or(FuelError::TooLarge)?;
            let debit = *hdr_debit.get(b).ok_or(FuelError::TooLarge)?;
            let body = *hdr_body.get(b).ok_or(FuelError::TooLarge)?;
            let (vc, vcost) = emit_guard_check(&mut out, fuel_ptr_val, cost, exhausted, debit)?;

            begin_block(&mut out, BlockKind::Normal)?;
            emit_guard_debit(&mut out, fuel_ptr_val, vc, vcost, body, &[])?;

            begin_block(&mut out, BlockKind::Cold)?;
            emit_guard_exhausted(&mut out, fuel_ptr_val, config.on_exhausted, hook_sig, body, &[])?;

            begin_block(&mut out, BlockKind::Normal)?;
            emit_block_body(
                &view,
                params.end..range.end,
                splits(b)?,
                &mut val_map,
                &blk_map,
                &mut out,
                &mut fixups,
            )?;
        } else {
            begin_block(&mut out, kind)?;
            emit_block_body(
                &view,
                range,
                splits(b)?,
                &mut val_map,
                &blk_map,
                &mut out,
                &mut fixups,
            )?;
        }
    }

    // 7. Emit trampoline blocks for every split plain backedge.
    let mut mapped_args = guard_vec(cap::Vec::<u32>::new(), scratch);
    for t in trampolines.iter() {
        if t.cost == 0 {
            return Err(FuelError::ZeroFuelCost);
        }
        min_charge = min_charge.min(t.cost);
        let dst_blk = *blk_map.get(crate::index(t.target.block.0)).ok_or(FuelError::TooLarge)?;

        begin_block(&mut out, BlockKind::Normal)?;
        let (vc, vcost) = emit_guard_check(&mut out, fuel_ptr_val, t.cost, t.exhausted_blk, t.debit_blk)?;

        // Every original block has now been copied, so even forward definitions
        // have mappings. Both the debit and refill paths pass these same values.
        mapped_args.clear();
        for &arg in t.target.args.0 {
            mapped_args.push(*val_map.get(crate::index(arg)).ok_or(FuelError::TooLarge)?);
        }
        begin_block(&mut out, BlockKind::Normal)?;
        emit_guard_debit(&mut out, fuel_ptr_val, vc, vcost, dst_blk, &mapped_args)?;

        begin_block(&mut out, BlockKind::Cold)?;
        emit_guard_exhausted(&mut out, fuel_ptr_val, config.on_exhausted, hook_sig, dst_blk, &mapped_args)?;
    }

    // 8. Patch all deferred forward value references.
    for fx in fixups.iter() {
        match *fx {
            ValFixup::Data { inst, old_val } => {
                let mapped = *val_map.get(crate::index(old_val)).ok_or(FuelError::TooLarge)?;
                *out.data.get_mut(inst).ok_or(FuelError::TooLarge)? = mapped;
            }
            ValFixup::Extra { pos, old_val } => {
                let mapped = *val_map.get(crate::index(old_val)).ok_or(FuelError::TooLarge)?;
                *out.extra.get_mut(pos).ok_or(FuelError::TooLarge)? = mapped;
            }
        }
    }

    // 9. Verify the instrumented LIR before returning (Rule 74: never emit unchecked LIR).
    verify::verify_in(out.view(), alloc).map_err(FuelError::OutputVerify)?;

    let report = FuelReport {
        instrumented: true,
        entry_checks: 1,
        backedge_checks: to_u32(trampolines.len())?,
        header_checks,
        min_charge,
        fuel_param: fuel_param_idx,
    };
    Ok((out, report))
}

#[derive(Clone, Copy, Debug)]
struct TrampolineSpec<'a> {
    ordinal: usize,
    target: Target<'a>,
    cost: u64,
    check_blk: u32,
    debit_blk: u32,
    exhausted_blk: u32,
}

fn validate_config(view: &View<'_>, config: FuelConfig) -> Result<(), FuelError> {
    if config.cost.min_possible_charge() == 0 {
        return Err(FuelError::ZeroFuelCost);
    }
    match config.on_exhausted {
        FuelExhaustedAction::Trap { code } => {
            if code >= MAX_LIR_TRAP_CODE {
                return Err(FuelError::InvalidTrapCode { code });
            }
        }
        FuelExhaustedAction::CallHook { callee, .. } => {
            let Some(rec) = view.refs.get(callee.index()) else {
                return Err(FuelError::InvalidHookCallee { callee });
            };
            if RefKind::from_word(rec.kind) != Some(RefKind::Func) {
                return Err(FuelError::InvalidHookCallee { callee });
            }
        }
    }
    match config.source {
        FuelSource::Param(p) => {
            let entry_params = view.params(Block(0)).len();
            if crate::index(p) >= entry_params || view.ty(Value(p)) != Ty::PTR {
                return Err(FuelError::InvalidFuelParam { param: p });
            }
        }
        FuelSource::AppendHiddenParam => {}
        FuelSource::StaticRef(ref_id) => {
            let Some(rec) = view.refs.get(ref_id.index()) else {
                return Err(FuelError::InvalidStaticRef { ref_id });
            };
            if !matches!(RefKind::from_word(rec.kind), Some(RefKind::Static | RefKind::Data)) {
                return Err(FuelError::InvalidStaticRef { ref_id });
            }
        }
    }
    Ok(())
}

fn block_body_insts(view: &View<'_>, block: u32) -> u64 {
    let range = view.block(Block(block));
    let params = view.params(Block(block));
    let count = range.end.saturating_sub(params.end);
    u64::try_from(count).unwrap_or(u64::MAX).max(1)
}

#[inline]
fn to_u32(v: usize) -> Result<u32, FuelError> {
    let Ok(value) = u32::try_from(v) else { return Err(FuelError::TooLarge); };
    Ok(value)
}

/// Iterative 3-color DFS from entry block `0` collecting all cycle-closing backedges `(src, dst)`.
///
/// Deterministic, zero recursion, bounded to `O(V + E)` work (rule 18 `bounded-progress`).
fn find_dfs_backedges<'s, A: Allocator + Copy>(
    cfg: &CfgAnalysis<A>,
    scratch: Alloc<'s>,
) -> Result<GuardedVec<'s, (u32, u32)>, FuelError> {
    #[derive(Clone, Copy)]
    enum Color {
        White,
        Gray,
        Black,
    }

    let blocks = cfg.blocks;
    let mut color = guard_filled(blocks, Color::White, scratch);
    let mut stack = crate::scratch_vec::<(u32, usize)>(blocks, scratch);
    let mut backedges = guard_vec(cap::Vec::<(u32, u32)>::new(), scratch);

    if let Some(first) = color.first_mut() {
        *first = Color::Gray;
        stack.push((0, 0));
    }

    while let Some((u, next_i)) = stack.pop() {
        let succs = cfg.succs(u);
        if let Some(&v) = succs.get(next_i) {
            stack.push((u, next_i.saturating_add(1)));
            let vi = crate::index(v);
            let state = color.get_mut(vi).ok_or(FuelError::TooLarge)?;
            match *state {
                Color::White => {
                    *state = Color::Gray;
                    stack.push((v, 0));
                }
                Color::Gray => {
                    backedges.push((u, v));
                }
                Color::Black => {}
            }
        } else {
            *color.get_mut(crate::index(u)).ok_or(FuelError::TooLarge)? = Color::Black;
        }
    }

    backedges.sort_unstable();
    backedges.dedup();
    Ok(backedges)
}

#[inline]
fn contains_edge(edges: &[(u32, u32)], src: u32, dst: u32) -> bool {
    edges.binary_search(&(src, dst)).is_ok()
}

impl<'a> View<'a> {
    /// Visits every `Field::Target` of a `Jump`, `Br`, or `Switch` terminator in operand order.
    /// Returns false if the instruction or its layout cannot be decoded.
    #[must_use]
    pub(crate) fn each_plain_target(&self, term: usize, mut f: impl FnMut(Target<'a>)) -> bool {
        let Some(op) = self.checked_op(term) else { return false };
        let fields = op.info().layout.fields();
        if !fields.contains(&Field::Target) {
            return true;
        }
        let Some(mut operands) = self.try_operands(term) else { return false };
        let mut scrutinee = None;
        for &field in fields {
            match field {
                Field::Value => {
                    let Some(value) = operands.try_value() else { return false };
                    if value.index() >= self.len() { return false; }
                    scrutinee = Some(value);
                }
                Field::Target => {
                    let Some(target) = operands.try_target() else { return false };
                    if target.block.index() >= self.blocks() { return false; }
                    f(target);
                }
                Field::Cases => {
                    let Some(value) = scrutinee else { return false };
                    let Some(cases) = operands.try_cases(value) else { return false };
                    for (_, target) in cases {
                        if target.block.index() >= self.blocks() { return false; }
                        f(target);
                    }
                }
                Field::Imm | Field::Offset | Field::IntCond | Field::FloatCond | Field::Rmw
                | Field::Ref | Field::Sig | Field::Slot | Field::Intrinsic | Field::Asm
                | Field::Block | Field::Values | Field::Blocks | Field::Mask | Field::Const => return false,
            }
        }
        true
    }
}

/// Copies all non-instruction metadata tables from `view` into a fresh `Func` with empty code.
fn copy_tables_empty_code<A: Allocator + Copy>(view: &View<'_>, alloc: A) -> Func<A> {
    let mut out = Func::new_in(view.head, alloc);
    out.compounds.extend_from_slice(view.compounds);
    out.compound_tys.extend_from_slice(view.compound_tys);
    out.sigs.extend_from_slice(view.sigs);
    out.sig_params.extend_from_slice(view.sig_params);
    out.param_facts.extend_from_slice(view.param_facts);
    out.mem_attrs.extend_from_slice(view.mem_attrs);
    out.ranges.extend_from_slice(view.ranges);
    out.refs.extend_from_slice(view.refs);
    out.datas.extend_from_slice(view.datas);
    out.data_bytes.extend_from_slice(view.data_bytes);
    out.data_relocs.extend_from_slice(view.data_relocs);
    out.data_positions.extend_from_slice(view.data_positions);
    out.intrinsics.extend_from_slice(view.intrinsics);
    out.slots.extend_from_slice(view.slots);
    out.asms.extend_from_slice(view.asms);
    out.asm_pieces.extend_from_slice(view.asm_pieces);
    out.asm_operands.extend_from_slice(view.asm_operands);
    out.names.extend_from_slice(view.names);
    out.asm_text.extend_from_slice(view.asm_text);
    out.spans.extend_from_slice(view.spans);
    out.span_scopes.extend_from_slice(view.span_scopes);
    out.span_inlined.extend_from_slice(view.span_inlined);
    out.variables.extend_from_slice(view.variables);
    out.scope_parents.extend_from_slice(view.scope_parents);
    out.inlined.extend_from_slice(view.inlined);
    out.features.extend_from_slice(view.features);
    out
}

fn begin_block<A: Allocator>(out: &mut Func<A>, kind: BlockKind) -> Result<u32, FuelError> {
    let start = to_u32(out.ops.len())?;
    let id = to_u32(out.block_starts.len())?;
    out.block_starts.push(start);
    out.block_kinds.push(kind.to_byte());
    Ok(id)
}

fn push_inst<A: Allocator>(
    out: &mut Func<A>,
    op: Op,
    flags: Flags,
    ty: Ty,
    data: u32,
) -> Result<u32, FuelError> {
    let id = to_u32(out.ops.len())?;
    out.ops.push(op.to_byte());
    out.flags.push(flags.0);
    out.tys.push(ty.0);
    out.data.push(data);
    out.attrs.push(0);
    out.locs.push(0);
    Ok(id)
}

fn emit_param<A: Allocator>(out: &mut Func<A>, ty: Ty) -> Result<u32, FuelError> {
    push_inst(out, Op::Param, Flags::NONE, ty, 0)
}

fn emit_data_addr<A: Allocator>(out: &mut Func<A>, ref_id: RefId) -> Result<u32, FuelError> {
    push_inst(out, Op::DataAddr, Flags::NONE, Ty::PTR, ref_id.0)
}

fn emit_iconst_i64<A: Allocator>(out: &mut Func<A>, val: u64) -> Result<u32, FuelError> {
    let [a, b, c, d, e, f, g, h] = val.to_le_bytes();
    let low = u32::from_le_bytes([a, b, c, d]);
    if i32::try_from(i64::from_ne_bytes(val.to_ne_bytes())).is_ok() {
        push_inst(out, Op::Iconst, Flags::NONE, Ty::I64, low)
    } else {
        let extra = to_u32(out.extra.len())?;
        out.extra.push(low);
        out.extra.push(u32::from_le_bytes([e, f, g, h]));
        push_inst(out, Op::IconstWide, Flags::NONE, Ty::I64, extra)
    }
}

fn emit_load_i64<A: Allocator>(out: &mut Func<A>, ptr: u32) -> Result<u32, FuelError> {
    let extra = to_u32(out.extra.len())?;
    out.extra.push(ptr);
    out.extra.push(0); // byte offset 0
    push_inst(out, Op::Load, Flags::NONE, Ty::I64, extra)
}

fn emit_store<A: Allocator>(out: &mut Func<A>, val: u32, ptr: u32) -> Result<u32, FuelError> {
    let extra = to_u32(out.extra.len())?;
    out.extra.push(val);
    out.extra.push(ptr);
    out.extra.push(0); // byte offset 0
    push_inst(out, Op::Store, Flags::NONE, Ty::NONE, extra)
}

fn emit_sub_i64<A: Allocator>(out: &mut Func<A>, lhs: u32, rhs: u32) -> Result<u32, FuelError> {
    let extra = to_u32(out.extra.len())?;
    out.extra.push(lhs);
    out.extra.push(rhs);
    push_inst(out, Op::Sub, Flags::NONE, Ty::I64, extra)
}

fn emit_icmp_ult<A: Allocator>(out: &mut Func<A>, lhs: u32, rhs: u32) -> Result<u32, FuelError> {
    let extra = to_u32(out.extra.len())?;
    out.extra.push(IntCond::Ult.word());
    out.extra.push(lhs);
    out.extra.push(rhs);
    push_inst(out, Op::Icmp, Flags::NONE, Ty::I1, extra)
}

fn emit_br_no_args<A: Allocator>(
    out: &mut Func<A>,
    cond: u32,
    then_blk: u32,
    else_blk: u32,
) -> Result<u32, FuelError> {
    let extra = to_u32(out.extra.len())?;
    out.extra.push(cond);
    out.extra.push(then_blk);
    out.extra.push(0);
    out.extra.push(else_blk);
    out.extra.push(0);
    push_inst(out, Op::Br, Flags::EXPECT_FALSE, Ty::NONE, extra)
}

fn emit_jump<A: Allocator>(out: &mut Func<A>, target_blk: u32, args: &[u32]) -> Result<u32, FuelError> {
    let extra = to_u32(out.extra.len())?;
    out.extra.push(target_blk);
    out.extra.push(to_u32(args.len())?);
    out.extra.extend_from_slice(args);
    push_inst(out, Op::Jump, Flags::NONE, Ty::NONE, extra)
}

fn emit_call_hook<A: Allocator>(
    out: &mut Func<A>,
    callee: RefId,
    sig: SigId,
    fuel_ptr: u32,
) -> Result<u32, FuelError> {
    let extra = to_u32(out.extra.len())?;
    out.extra.push(callee.0);
    out.extra.push(sig.0);
    out.extra.push(1);
    out.extra.push(fuel_ptr);
    push_inst(out, Op::Call, Flags::COLD, Ty::NONE, extra)
}

fn emit_trap<A: Allocator>(out: &mut Func<A>, code: u32) -> Result<u32, FuelError> {
    push_inst(out, Op::Trap, Flags::NONE, Ty::NONE, code)
}

/// Emits the hot-path fuel check: `cur = *fuel_ptr; if cur < cost { goto exhausted } else { goto debit }`.
/// Returns `(v_cur, v_cost)` so `debit_blk` can compute `sub v_cur, v_cost` without reloading.
fn emit_guard_check<A: Allocator>(
    out: &mut Func<A>,
    fuel_ptr: u32,
    cost: u64,
    exhausted_blk: u32,
    debit_blk: u32,
) -> Result<(u32, u32), FuelError> {
    let v_cur = emit_load_i64(out, fuel_ptr)?;
    let v_cost = emit_iconst_i64(out, cost)?;
    let v_low = emit_icmp_ult(out, v_cur, v_cost)?;
    emit_br_no_args(out, v_low, exhausted_blk, debit_blk)?;
    Ok((v_cur, v_cost))
}

/// Emits the fast-path fuel debit: `*fuel_ptr = v_cur - v_cost; jump target(args...)`.
fn emit_guard_debit<A: Allocator>(
    out: &mut Func<A>,
    fuel_ptr: u32,
    v_cur: u32,
    v_cost: u32,
    target_blk: u32,
    args: &[u32],
) -> Result<(), FuelError> {
    let v_rem = emit_sub_i64(out, v_cur, v_cost)?;
    emit_store(out, v_rem, fuel_ptr)?;
    emit_jump(out, target_blk, args)?;
    Ok(())
}

/// Emits the cold fuel-exhausted path: `*fuel_ptr = 0; trap` or `call hook(fuel_ptr)`.
fn emit_guard_exhausted<A: Allocator>(
    out: &mut Func<A>,
    fuel_ptr: u32,
    action: FuelExhaustedAction,
    hook_sig: Option<SigId>,
    resume_blk: u32,
    resume_args: &[u32],
) -> Result<(), FuelError> {
    let v_zero = emit_iconst_i64(out, 0)?;
    emit_store(out, v_zero, fuel_ptr)?;
    match action {
        FuelExhaustedAction::Trap { code } => {
            emit_trap(out, code)?;
        }
        FuelExhaustedAction::CallHook { callee, resume_after_refill, .. } => {
            let sig = hook_sig.ok_or(FuelError::InvalidHookCallee { callee })?;
            emit_call_hook(out, callee, sig, fuel_ptr)?;
            if resume_after_refill {
                emit_jump(out, resume_blk, resume_args)?;
            } else {
                emit_trap(out, FUEL_EXHAUSTED_TRAP)?;
            }
        }
    }
    Ok(())
}

/// Remaps one plain branch, consuming its split edges in increasing target order.
struct TrampolineSink<'a, 'v, 's, A: Allocator> {
    remaining: &'a [TrampolineSpec<'v>],
    ordinal: usize,
    val_map: &'a [u32],
    blk_map: &'a [u32],
    out: &'a mut Func<A>,
    fixups: &'a mut crate::GuardedVec<'s, ValFixup>,
}

impl<A: Allocator> RewriteSink for TrampolineSink<'_, '_, '_, A> {
    type Error = FuelError;

    fn put_value(&mut self, value: u32) -> Result<(), FuelError> {
        push_mapped_extra(self.out, self.val_map, value, self.fixups);
        Ok(())
    }

    fn put_block(&mut self, block: u32) -> Result<(), FuelError> {
        self.out.extra.push(*self.blk_map.get(crate::index(block)).ok_or(FuelError::TooLarge)?);
        Ok(())
    }

    fn put_slot(&mut self, slot: u32) -> Result<(), FuelError> {
        self.push_word(slot);
        Ok(())
    }

    fn put_target(&mut self, block: u32, args: &[u32]) -> Result<(), FuelError> {
        let ordinal = self.ordinal;
        self.ordinal += 1;
        if let Some((split, rest)) = self.remaining.split_first() {
            if split.ordinal == ordinal {
                self.remaining = rest;
                self.push_word(split.check_blk);
                self.push_word(0);
                return Ok(());
            }
        }
        self.put_block(block)?;
        self.push_word(to_u32(args.len())?);
        for &arg in args {
            self.put_value(arg)?;
        }
        Ok(())
    }

    fn push_word(&mut self, word: u32) {
        self.out.extra.push(word);
    }

    fn push_words(&mut self, words: &[u32]) {
        self.out.extra.extend_from_slice(words);
    }
}

/// Copy a block, redirecting split targets to their argument-free checks.
fn emit_block_body<A: Allocator>(
    view: &View<'_>,
    range: core::ops::Range<usize>,
    splits: &[TrampolineSpec<'_>],
    val_map: &mut [u32],
    blk_map: &[u32],
    out: &mut Func<A>,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) -> Result<(), FuelError> {
    let mut body = range;
    let split_term = if splits.is_empty() { None } else { body.next_back() };
    for inst in body {
        let new_v = copy_remapped_with_fixups(view, inst, val_map, Some(blk_map), out, fixups);
        *val_map.get_mut(inst).ok_or(FuelError::TooLarge)? = new_v;
    }
    if let Some(term) = split_term {
        let dst_extra = to_u32(out.extra.len())?;
        let mut sink = TrampolineSink { remaining: splits, ordinal: 0, val_map, blk_map, out, fixups };
        rewrite_fields(
            view.extra.get(crate::index(*view.data.get(term).ok_or(FuelError::TooLarge)?)..).ok_or(FuelError::TooLarge)?,
            view.op(term).info().layout.fields(),
            Ty(*view.tys.get(term).ok_or(FuelError::TooLarge)?),
            view.tys,
            &mut sink,
        )?;
        if !sink.remaining.is_empty() {
            return Err(FuelError::InputVerify(verify::inst(
                view, term, "plain branch did not consume all split targets",
            )));
        }
        *val_map.get_mut(term).ok_or(FuelError::TooLarge)? = to_u32(out.ops.len())?;
        out.ops.push(*view.ops.get(term).ok_or(FuelError::TooLarge)?);
        out.flags.push(*view.flags.get(term).ok_or(FuelError::TooLarge)?);
        out.tys.push(*view.tys.get(term).ok_or(FuelError::TooLarge)?);
        out.data.push(dst_extra);
        out.attrs.push(*view.attrs.get(term).ok_or(FuelError::TooLarge)?);
        out.locs.push(*view.locs.get(term).ok_or(FuelError::TooLarge)?);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::{
        Block, BlockKind, Conv, FUEL_EXHAUSTED_TRAP, Flags, FuelConfig, FuelCostModel,
        FuelExhaustedAction, FuelPolicy, FuelReport, FuelSource, Func, IntCond, Op, OpCost,
        RefId, RefKind, Ty, Value, View, block_weighted_cost, instrument_fuel, op_cost, verify,
    };
    use crate::tests::must_ok_msg;
    use crate::{
        Builder, Full,
        builder::{MemAttrs, Param, Variadic},
        eval::{self, Bodies, BodyId, Outcome, Trap, Val},
        func::SlotKind,
    };

    /// Builds an acyclic function `f(fuel_ptr: ptr, x: i64) -> i64 { return x + 7 }`.
    fn build_acyclic(alloc: TestHeap) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let _fuel_ptr = b.param(Ty::PTR);
        let x = b.param(Ty::I64);
        let seven = b.iconst(Ty::I64, 7);
        let sum = b.binary(Op::Add, Flags::NONE, x, seven);
        b.ret(&[sum]);
        must_ok_msg(b.finish_checked(), "valid acyclic LIR")
    }

    /// Builds a counted loop `sum_to(fuel_ptr: ptr, n: i64) -> i64 { sum = 0..n }`.
    fn build_counted_loop(alloc: TestHeap) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let header = b.create_block(BlockKind::Normal);
        let body = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let _fuel_ptr = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        b.jump((header, &[zero, zero]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let cond = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, cond, (body, &[]), (exit, &[]));

        b.begin(body);
        let next_acc = b.binary(Op::Add, Flags::NONE, acc, i);
        let one = b.iconst(Ty::I64, 1);
        let next_i = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[next_i, next_acc]));

        b.begin(exit);
        b.ret(&[acc]);

        must_ok_msg(b.finish_checked(), "valid counted loop LIR")
    }

    /// Builds an infinite loop `spin(fuel_ptr: ptr) -> i64 { loop {} }`.
    fn build_infinite_loop(alloc: TestHeap) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let loop_blk = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let _fuel_ptr = b.param(Ty::PTR);
        b.jump((loop_blk, &[]));

        b.begin(loop_blk);
        b.jump((loop_blk, &[]));

        must_ok_msg(b.finish_checked(), "valid infinite loop LIR")
    }

    /// Builds an irreducible two-entry loop (`entry -> br -> A | B`, `A -> B`, `B -> A`).
    fn build_irreducible_loop(alloc: TestHeap) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I1)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let blk_a = b.create_block(BlockKind::Normal);
        let blk_b = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let _fuel_ptr = b.param(Ty::PTR);
        let go_a = b.param(Ty::I1);
        b.br(Flags::NONE, go_a, (blk_a, &[]), (blk_b, &[]));

        b.begin(blk_a);
        b.jump((blk_b, &[]));

        b.begin(blk_b);
        b.jump((blk_a, &[]));

        must_ok_msg(b.finish_checked(), "valid irreducible loop LIR")
    }

    /// Builds a tiny harness wrapper function in LIR that allocates an 8-byte stack slot for
    /// `fuel`, stores `initial_fuel`, calls the callee at `RefId(0)` with `(slot_addr, extra_arg)`,
    /// and returns `(callee_result, remaining_fuel)`.
    fn build_eval_harness(has_extra_arg: bool, alloc: TestHeap) -> Func<TestHeap> {
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let callee_ref = b.reference(RefKind::Func, 0);
        let (harness_params, callee_params) = if has_extra_arg {
            (
                &[Param::of(Ty::I64), Param::of(Ty::I64)][..],
                &[Param::of(Ty::PTR), Param::of(Ty::I64)][..],
            )
        } else {
            (&[Param::of(Ty::I64)][..], &[Param::of(Ty::PTR)][..])
        };
        let harness_sig = b.sig(
            Conv::C,
            Variadic::No,
            harness_params,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
        );
        let callee_sig = b.sig(Conv::C, Variadic::No, callee_params, &[Param::of(Ty::I64)]);
        b.set_signature(harness_sig);

        let slot = b.slot(8, 3, SlotKind::Temp);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let init_fuel = b.param(Ty::I64);
        let extra_arg = if has_extra_arg { Some(b.param(Ty::I64)) } else { None };
        let fuel_ptr = b.slot_addr(slot);
        b.store(Flags::NONE, init_fuel, fuel_ptr, 0, MemAttrs::default());
        let call_args: [Value; 2];
        let res = if let Some(arg) = extra_arg {
            call_args = [fuel_ptr, arg];
            b.call(Flags::NONE, callee_ref, callee_sig, &call_args)
        } else {
            b.call(Flags::NONE, callee_ref, callee_sig, &[fuel_ptr])
        };
        let rem_fuel = b.load(Ty::I64, Flags::NONE, fuel_ptr, 0, MemAttrs::default());
        b.ret(&[res, rem_fuel]);
        must_ok_msg(b.finish_checked(), "valid eval harness LIR")
    }

    struct OneCallee<'a> {
        target_id: BodyId,
        target: View<'a>,
    }

    impl<'a> Bodies for OneCallee<'a> {
        fn callee(&self, _from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
            (reference == RefId(0)).then_some((self.target_id, self.target))
        }
    }

    #[test]
    fn disabled_policy_is_bit_for_bit_noop() {
        let alloc = TestHeap;
        let mut func = build_counted_loop(alloc);
        let before = func.clone();

        let report = must_ok_msg(instrument_fuel(&mut func, FuelPolicy::Disabled), "disabled succeeds");
        assert_eq!(report, FuelReport::DISABLED);
        assert_eq!(before.view(), func.view(), "FuelPolicy::Disabled must not change a single byte");
    }

    #[test]
    fn acyclic_fn_gets_single_entry_check_and_charges_exact_fuel() {
        let alloc = TestHeap;
        let mut func = build_acyclic(alloc);
        let cfg = FuelConfig {
            source: FuelSource::Param(0),
            on_exhausted: FuelExhaustedAction::Trap { code: FUEL_EXHAUSTED_TRAP },
            cost: FuelCostModel::Fixed { entry: 5, backedge: 3 },
        };

        let report = must_ok_msg(instrument_fuel(&mut func, FuelPolicy::Enabled(cfg)), "instrument acyclic");
        assert!(report.instrumented);
        assert_eq!(report.entry_checks, 1);
        assert_eq!(report.backedge_checks, 0);
        assert_eq!(report.header_checks, 0);
        assert_eq!(report.min_charge, 5);
        must_ok_msg(verify::verify_in(func.view(), alloc), "verified acyclic");

        // Execute with sufficient fuel (12 -> 7 remaining, result 42 + 7 = 49).
        let harness = build_eval_harness(true, alloc);
        let bodies = OneCallee { target_id: BodyId([1; 32]), target: func.view() };
        let out = must_ok_msg(
            eval::run_calls_in(
                harness.view(),
                BodyId([0; 32]),
                &[Val::Int(12), Val::Int(42)],
                10_000,
                &bodies,
                alloc,
            ),
            "eval runs",
        );
        match out {
            Outcome::Returned(vals) => assert_eq!(vals.as_slice(), &[Val::Int(49), Val::Int(7)]),
            other @ (Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) => {
                panic!("expected Returned([49, 7]), got {other:?}")
            }
        }

        // Execute with insufficient fuel (4 < 5): must trap with FUEL_EXHAUSTED_TRAP (never underflow!).
        let trapped = must_ok_msg(
            eval::run_calls_in(
                harness.view(),
                BodyId([0; 32]),
                &[Val::Int(4), Val::Int(42)],
                10_000,
                &bodies,
                alloc,
            ),
            "eval runs",
        );
        assert_eq!(trapped, Outcome::<TestHeap>::Trapped(Trap::Code(FUEL_EXHAUSTED_TRAP)));
    }

    #[test]
    fn counted_loop_instruments_backedge_and_enforces_exact_budget() {
        let alloc = TestHeap;
        let mut func = build_counted_loop(alloc);
        let cfg = FuelConfig {
            source: FuelSource::Param(0),
            on_exhausted: FuelExhaustedAction::Trap { code: FUEL_EXHAUSTED_TRAP },
            cost: FuelCostModel::Fixed { entry: 1, backedge: 1 },
        };
        let report = must_ok_msg(instrument_fuel(&mut func, FuelPolicy::Enabled(cfg)), "instrument loop");
        assert_eq!(report.entry_checks, 1);
        assert_eq!(report.backedge_checks, 1);
        must_ok_msg(verify::verify_in(func.view(), alloc), "verified loop");

        let harness = build_eval_harness(true, alloc);
        let bodies = OneCallee { target_id: BodyId([2; 32]), target: func.view() };

        // n = 10 requires 1 (entry) + 10 (backedges) = 11 fuel; sum(0..10) = 45.
        let ok = must_ok_msg(
            eval::run_calls_in(
                harness.view(),
                BodyId([0; 32]),
                &[Val::Int(11), Val::Int(10)],
                100_000,
                &bodies,
                alloc,
            ),
            "eval runs",
        );
        match ok {
            Outcome::Returned(vals) => assert_eq!(vals.as_slice(), &[Val::Int(45), Val::Int(0)]),
            other @ (Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) => {
                panic!("expected Returned([45, 0]), got {other:?}")
            }
        }

        // With fuel = 10 (< 11), the 10th backedge must trap!
        let trapped = must_ok_msg(
            eval::run_calls_in(
                harness.view(),
                BodyId([0; 32]),
                &[Val::Int(10), Val::Int(10)],
                100_000,
                &bodies,
                alloc,
            ),
            "eval runs",
        );
        assert_eq!(trapped, Outcome::<TestHeap>::Trapped(Trap::Code(FUEL_EXHAUSTED_TRAP)));
    }

    #[test]
    fn infinite_loop_is_statically_guaranteed_to_trap_on_fuel_exhaustion() {
        let alloc = TestHeap;
        let mut func = build_infinite_loop(alloc);
        let cfg = FuelConfig {
            source: FuelSource::Param(0),
            on_exhausted: FuelExhaustedAction::Trap { code: FUEL_EXHAUSTED_TRAP },
            cost: FuelCostModel::Fixed { entry: 1, backedge: 1 },
        };
        let report = must_ok_msg(
            instrument_fuel(&mut func, FuelPolicy::Enabled(cfg)),
            "instrument infinite loop",
        );
        assert_eq!(report.entry_checks, 1);
        assert_eq!(report.backedge_checks, 1);
        must_ok_msg(verify::verify_in(func.view(), alloc), "verified infinite loop");

        let harness = build_eval_harness(false, alloc);
        let bodies = OneCallee { target_id: BodyId([3; 32]), target: func.view() };

        // Even with 100_000 evaluator steps, tenant fuel = 5 halts the infinite loop with FuelTrap.
        let trapped = must_ok_msg(
            eval::run_calls_in(
                harness.view(),
                BodyId([0; 32]),
                &[Val::Int(5)],
                100_000,
                &bodies,
                alloc,
            ),
            "eval runs",
        );
        assert_eq!(trapped, Outcome::<TestHeap>::Trapped(Trap::Code(FUEL_EXHAUSTED_TRAP)));
    }

    #[test]
    fn irreducible_loop_is_caught_by_dfs_backedge_and_traps() {
        let alloc = TestHeap;
        let mut func = build_irreducible_loop(alloc);
        let cfg = FuelConfig {
            source: FuelSource::Param(0),
            on_exhausted: FuelExhaustedAction::Trap { code: FUEL_EXHAUSTED_TRAP },
            cost: FuelCostModel::Fixed { entry: 1, backedge: 2 },
        };
        let report = must_ok_msg(
            instrument_fuel(&mut func, FuelPolicy::Enabled(cfg)),
            "instrument irreducible",
        );
        assert_eq!(report.entry_checks, 1);
        assert!(report.backedge_checks >= 1);
        must_ok_msg(verify::verify_in(func.view(), alloc), "verified irreducible");

        // Build harness for `(ptr, i1) -> i64`.
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let callee_ref = b.reference(RefKind::Func, 0);
        let h_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I1)], &[Param::of(Ty::I64)]);
        let c_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I1)], &[Param::of(Ty::I64)]);
        b.set_signature(h_sig);
        let slot = b.slot(8, 3, SlotKind::Temp);
        let e = b.create_block(BlockKind::Normal);
        b.begin(e);
        let f_init = b.param(Ty::I64);
        let go_a = b.param(Ty::I1);
        let fptr = b.slot_addr(slot);
        b.store(Flags::NONE, f_init, fptr, 0, MemAttrs::default());
        let r = b.call(Flags::NONE, callee_ref, c_sig, &[fptr, go_a]);
        b.ret(&[r]);
        let harness = must_ok_msg(b.finish_checked(), "harness");
        let bodies = OneCallee { target_id: BodyId([4; 32]), target: func.view() };

        for enter_a in [0u128, 1u128] {
            let out = must_ok_msg(
                eval::run_calls_in(
                    harness.view(),
                    BodyId([0; 32]),
                    &[Val::Int(7), Val::Int(enter_a)],
                    100_000,
                    &bodies,
                    alloc,
                ),
                "eval runs",
            );
            assert_eq!(out, Outcome::<TestHeap>::Trapped(Trap::Code(FUEL_EXHAUSTED_TRAP)));
        }
    }

    #[test]
    fn append_hidden_param_and_call_hook_pass_verifier() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let hook_ref = b.reference(RefKind::Func, 99);
        let entry = b.create_block(BlockKind::Normal);
        let lp = b.create_block(BlockKind::Normal);
        let done = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let n = b.param(Ty::I64);
        b.jump((lp, &[n]));

        b.begin(lp);
        let k = b.param(Ty::I64);
        let z = b.iconst(Ty::I64, 0);
        let is_z = b.icmp(IntCond::Eq, k, z);
        b.br(Flags::NONE, is_z, (done, &[]), (lp, &[k]));

        b.begin(done);
        b.ret(&[k]);
        let mut func = must_ok_msg(b.finish_checked(), "valid fn");

        let cfg = FuelConfig {
            source: FuelSource::AppendHiddenParam,
            on_exhausted: FuelExhaustedAction::CallHook {
                callee: hook_ref,
                conv: Conv::C,
                resume_after_refill: true,
            },
            cost: FuelCostModel::BlockWeighted { base: 1, per_inst: 1 },
        };
        let report = must_ok_msg(
            instrument_fuel(&mut func, FuelPolicy::Enabled(cfg)),
            "instrument hidden param",
        );
        assert_eq!(report.fuel_param, Some(1));
        assert_eq!(report.entry_checks, 1);
        assert_eq!(report.backedge_checks, 1);
        let v = func.view();
        assert_eq!(v.params(Block(0)).len(), 2);
        assert_eq!(v.ty(Value(1)), Ty::PTR);
        must_ok_msg(verify::verify_in(v, alloc), "verified hidden param + hook");
    }

    #[test]
    fn weighted_cost_distinguishes_register_intrinsics_from_opaque_operations() {
        assert_eq!(op_cost(Op::TargetIntrinsic, Ty::I32), OpCost::CALL);
        assert_eq!(op_cost(Op::Asm, Ty::NONE), OpCost::CALL);
        for (name, expected) in [
            ("blaze.a64.crc32b", OpCost::SIMD),
            ("unknown.intrinsic", OpCost::CALL),
        ] {
            let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I32), Param::of(Ty::I32)],
                &[Param::of(Ty::I32)],
            );
            let intrinsic = b.intrinsic(name, sig);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let crc = b.param(Ty::I32);
            let byte = b.param(Ty::I32);
            let result = b.target_intrinsic(intrinsic, &[crc, byte]);
            b.ret(&[result]);
            let func = must_ok_msg(b.finish_checked(), "valid intrinsic LIR");
            assert_eq!(block_weighted_cost(&func.view(), 0), expected + OpCost::ALU, "{name}");
        }
    }

    #[test]
    fn weighted_superblock_fuel_matches_exact_static_op_cost_sum() {
        let alloc = TestHeap;

        // Verify individual OpCost weights directly: ALU=1, SIMD=2, MEM=3, MUL_DIV=4, CALL=5.
        assert_eq!(op_cost(Op::Param, Ty::I64), OpCost::ZERO);
        assert_eq!(op_cost(Op::Add, Ty::I64), OpCost::ALU);
        assert_eq!(op_cost(Op::Splat, Ty::I64), OpCost::SIMD);
        assert_eq!(op_cost(Op::Load, Ty::I64), OpCost::MEM);
        assert_eq!(op_cost(Op::Store, Ty::NONE), OpCost::MEM);
        assert_eq!(op_cost(Op::Mul, Ty::I64), OpCost::MUL_DIV);
        assert_eq!(op_cost(Op::Udiv, Ty::I64), OpCost::MUL_DIV);
        assert_eq!(op_cost(Op::Call, Ty::I64), OpCost::CALL);

        // Build an acyclic diamond superblock with mixed ALU + MEM + MUL_DIV instructions:
        //   entry:  iconst(1) + icmp(1) + br(1) = 3
        //   heavy:  slot_addr(1) + store(3) + load(3) + mul(4) + jump(1) = 12
        //   light:  add(1) + jump(1) = 2
        //   merge:  ret(1) = 1
        // Coalesced superblock entry charge MUST equal 3 + max(12, 2) + 1 = 16 in ONE check!
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let scratch = b.slot(8, 3, SlotKind::Temp);
        let [entry, heavy, light, merge] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let _fuel_ptr = b.param(Ty::PTR);
        let x = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let cond = b.icmp(IntCond::Ne, x, zero);
        b.br(Flags::NONE, cond, (heavy, &[]), (light, &[]));

        b.begin(heavy);
        let sa = b.slot_addr(scratch);
        b.store(Flags::NONE, x, sa, 0, MemAttrs::default());
        let loaded = b.load(Ty::I64, Flags::NONE, sa, 0, MemAttrs::default());
        let prod = b.binary(Op::Mul, Flags::NONE, loaded, x);
        b.jump((merge, &[prod]));

        b.begin(light);
        let inc = b.binary(Op::Add, Flags::NONE, x, zero);
        b.jump((merge, &[inc]));

        b.begin(merge);
        let res = b.param(Ty::I64);
        b.ret(&[res]);

        let mut func = must_ok_msg(b.finish_checked(), "valid diamond superblock");
        let expected_cost = block_weighted_cost(&func.view(), 0)
            + block_weighted_cost(&func.view(), 1).max(block_weighted_cost(&func.view(), 2))
            + block_weighted_cost(&func.view(), 3);
        assert_eq!(expected_cost, 16);

        let cfg = FuelConfig::trap_on_param(0);
        assert_eq!(cfg.cost, FuelCostModel::WeightedSuperblock);
        let report = must_ok_msg(
            instrument_fuel(&mut func, FuelPolicy::Enabled(cfg)),
            "instrument superblock",
        );
        assert_eq!(report.entry_checks, 1);
        assert_eq!(report.backedge_checks, 0);
        assert_eq!(report.min_charge, 16);
        must_ok_msg(verify::verify_in(func.view(), alloc), "verified weighted superblock");

        // Evaluate via harness: initial fuel 20 -> 4 remaining (exact 16 debited), result 6*6 = 36.
        let harness = build_eval_harness(true, alloc);
        let bodies = OneCallee { target_id: BodyId([5; 32]), target: func.view() };
        let ok = must_ok_msg(
            eval::run_calls_in(
                harness.view(),
                BodyId([0; 32]),
                &[Val::Int(20), Val::Int(6)],
                10_000,
                &bodies,
                alloc,
            ),
            "eval runs",
        );
        match ok {
            Outcome::Returned(vals) => assert_eq!(vals.as_slice(), &[Val::Int(36), Val::Int(4)]),
            other @ (Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) => {
                panic!("expected Returned([36, 4]), got {other:?}")
            }
        }

        // Initial fuel 15 (< 16) traps immediately before running the superblock.
        let trapped = must_ok_msg(
            eval::run_calls_in(
                harness.view(),
                BodyId([0; 32]),
                &[Val::Int(15), Val::Int(6)],
                10_000,
                &bodies,
                alloc,
            ),
            "eval runs",
        );
        assert_eq!(trapped, Outcome::<TestHeap>::Trapped(Trap::Code(FUEL_EXHAUSTED_TRAP)));
    }
}
