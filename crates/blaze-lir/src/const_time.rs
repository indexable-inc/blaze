//! SSA Constant-Time Information-Flow Verifier for LIR (`docs/v2/plan/design/constant-time.md`).
//!
//! Checks that a LIR function's control flow, memory addresses, and variable-latency instructions
//! never depend on secret-tainted inputs:
//!
//! - Propagates secret taint to a monotone fixed point across all blocks, instructions, block
//!   parameters (phi nodes), and stack slots (`Op::SlotAddr` / `Op::Store` -> `Op::Load` and bulk
//!   copies, catching spilled secrets).
//! - Allows branchless [`Op::Select`] with a secret condition (taints the result, emits no
//!   violation): this is the blessed constant-time conditional primitive.
//! - Rejects secret-dependent branches/switches ([`CtViolationKind::SecretBranch`]), secret
//!   memory addresses or pointer offsets ([`CtViolationKind::SecretMemoryAddress`]), secret
//!   operands to variable-latency division/remainder/sqrt/short-circuiting `memcmp`
//!   ([`CtViolationKind::VariableLatencyOp`] — e.g. KyberSlash), and secret arguments passed to
//!   unverified callees ([`CtViolationKind::SecretCall`]).
//!
//! Sans-IO and explicit-allocator (`A: Allocator + Clone`, rule 11, rule 14, rule 75).

use alloc::alloc::Allocator;
use blaze_own::Vec;
use core::fmt;

use crate::{
    func::{Block, IntrinsicId, RefId, SlotId, Value, View},
    op::{Op, Target},
};

/// A constant-time security property violated by an instruction in a LIR function.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CtViolationKind {
    /// A secret-tainted value controls a conditional branch, switch scrutinee, or indirect call
    /// target (timing / branch-predictor side channel).
    SecretBranch { block: Block, inst: u32 },
    /// A secret-tainted value is used as a memory load/store address or pointer offset
    /// (cache-timing / memory-access side channel).
    SecretMemoryAddress { block: Block, inst: u32 },
    /// A secret-tainted value is passed to a variable-latency operation such as integer
    /// division/remainder (`udiv`, `sdiv`, `urem`, `srem` — KyberSlash), floating-point
    /// `fdiv`/`frem`/`sqrt`, short-circuiting `memcmp`, or secret-length bulk memory ops.
    VariableLatencyOp { block: Block, inst: u32, op_name: &'static str },
    /// A secret-tainted value (or pointer to a secret-tainted stack slot) is passed to a callee,
    /// intrinsic, or inline `asm!` block not listed in `allowed_callees` or `declassify_callees`.
    SecretCall { block: Block, inst: u32 },
}

/// One constant-time violation found in a LIR function, naming its kind and the secret-tainted
/// operand [`Value`] that caused it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CtViolation {
    pub kind: CtViolationKind,
    pub value: Value,
}

impl fmt::Display for CtViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind {
            CtViolationKind::SecretBranch { block, inst } => write!(
                f,
                "{block} v{inst}: secret value {} controls branch/jump target (use branchless `select`)",
                self.value
            ),
            CtViolationKind::SecretMemoryAddress { block, inst } => write!(
                f,
                "{block} v{inst}: secret value {} used in memory address or pointer offset (cache-timing leak)",
                self.value
            ),
            CtViolationKind::VariableLatencyOp { block, inst, op_name } => write!(
                f,
                "{block} v{inst}: secret value {} passed to variable-latency `{op_name}` (use constant-time arithmetic, e.g. Barrett multiplication)",
                self.value
            ),
            CtViolationKind::SecretCall { block, inst } => write!(
                f,
                "{block} v{inst}: secret value {} passed to unverified callee/intrinsic/asm",
                self.value
            ),
        }
    }
}

/// The result of constant-time verification for a single LIR function.
#[derive(Debug)]
pub struct CtReport<A: Allocator> {
    pub violations: Vec<CtViolation, A>,
}

impl<A: Allocator> CtReport<A> {
    /// True iff no constant-time violations were found.
    pub fn is_constant_time(&self) -> bool {
        self.violations.is_empty()
    }

    /// The violations found, in layout order.
    pub fn violations(&self) -> &[CtViolation] {
        &self.violations
    }
}

/// Explicit, zero-ambient policy describing which inputs are secret and which callees or
/// intrinsics are verified constant-time or act as explicit declassification barriers.
#[derive(Clone, Copy, Debug, Default)]
pub struct CtPolicy<'a> {
    /// Entry-block parameter indices (0-based among `Block(0)`'s leading `Op::Param`s) marked secret.
    pub secret_params: &'a [u32],
    /// Additional SSA values initially marked secret.
    pub secret_values: &'a [Value],
    /// Direct callees verified to be constant-time: secret arguments are allowed and taint the
    /// call's return value.
    pub allowed_callees: &'a [RefId],
    /// Explicit declassification callees: secret arguments are allowed and the return value is
    /// public (untainted).
    pub declassify_callees: &'a [RefId],
    /// Target intrinsics verified to be constant-time: secret arguments are allowed and taint the
    /// result.
    pub allowed_intrinsics: &'a [IntrinsicId],
    /// Target intrinsics acting as explicit declassification barriers: secret arguments are
    /// allowed and the result is public.
    pub declassify_intrinsics: &'a [IntrinsicId],
}

/// Tracks which stack slot(s) a pointer SSA value may point into, so stores of secrets into a
/// stack slot transitively taint subsequent loads from that slot (or any derived offset into it).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PtrOrigin {
    /// Not known to point to a local stack slot.
    Unknown,
    /// Points into this specific local stack slot (possibly at an offset).
    Slot(SlotId),
    /// May alias multiple local stack slots (e.g. merged across a `select` or block parameter).
    AnySlot,
}

impl PtrOrigin {
    /// Monotone join on the height-2 lattice `Unknown < Slot(s) < AnySlot`.
    const fn join(self, other: PtrOrigin) -> PtrOrigin {
        match (self, other) {
            (PtrOrigin::Unknown, x) | (x, PtrOrigin::Unknown) => x,
            (PtrOrigin::AnySlot, _) | (_, PtrOrigin::AnySlot) => PtrOrigin::AnySlot,
            (PtrOrigin::Slot(a), PtrOrigin::Slot(b)) if a.0 == b.0 => PtrOrigin::Slot(a),
            (PtrOrigin::Slot(_), PtrOrigin::Slot(_)) => PtrOrigin::AnySlot,
        }
    }
}

/// Verifies that `view` is constant-time under `policy`, using `alloc` for scratch and the
/// returned [`CtReport`].
pub fn verify_constant_time_in<A: Allocator + Clone>(
    view: View<'_>,
    policy: &CtPolicy<'_>,
    alloc: A,
) -> CtReport<A> {
    analyze_in(view, policy, true, alloc)
}

/// Convenience wrapper over [`verify_constant_time_in`] for callers specifying secret entry
/// parameter indices, verified constant-time callees, and declassification callees directly.
pub fn verify_constant_time<A: Allocator + Clone>(
    view: View<'_>,
    secret_params: &[u32],
    allowed_callees: &[RefId],
    declassify_callees: &[RefId],
    alloc: A,
) -> CtReport<A> {
    let policy = CtPolicy {
        secret_params,
        secret_values: &[],
        allowed_callees,
        declassify_callees,
        allowed_intrinsics: &[],
        declassify_intrinsics: &[],
    };
    verify_constant_time_in(view, &policy, alloc)
}

/// Core fixed-point taint propagation and violation check. `propagate_slots` is always `true` in
/// production (`verify_constant_time_in`); exposed internally solely for the planted-bug control
/// test verifying stack-slot spill detection.
fn analyze_in<A: Allocator + Clone>(
    view: View<'_>,
    policy: &CtPolicy<'_>,
    propagate_slots: bool,
    alloc: A,
) -> CtReport<A> {
    let n = view.len();
    let n_slots = view.slots.len();
    let mut violations = Vec::new_in(alloc.clone());
    if n == 0 || view.blocks() == 0 {
        return CtReport { violations };
    }

    let mut tainted = Vec::with_capacity_in(n, alloc.clone());
    tainted.resize(n, false);
    let mut slot_tainted = Vec::with_capacity_in(n_slots, alloc.clone());
    slot_tainted.resize(n_slots, false);
    let mut origins = Vec::with_capacity_in(n, alloc);
    origins.resize(n, PtrOrigin::Unknown);

    // Seed initial secret taint on entry-block parameters and explicit secret values.
    for (param_idx, inst_idx) in view.params(Block(0)).enumerate() {
        if policy.secret_params.contains(&(param_idx as u32)) {
            tainted[inst_idx] = true;
        }
    }
    for &val in policy.secret_values {
        if val.index() < n {
            tainted[val.index()] = true;
        }
    }

    // Phase 1: monotone fixed-point taint & stack-slot alias propagation.
    // Bounded (rule 18): every `changed == true` iteration strictly advances at least one element
    // in `tainted` (height 1), `slot_tainted` (height 1), or `origins` (height 2).
    let max_iters = n.saturating_mul(3).saturating_add(n_slots).saturating_add(1);
    for _ in 0..max_iters {
        let mut changed = false;
        for b in 0..view.blocks() {
            for inst in view.block(Block(b as u32)) {
                changed |= propagate_inst(
                    view,
                    inst,
                    policy,
                    propagate_slots,
                    &mut tainted,
                    &mut slot_tainted,
                    &mut origins,
                );
            }
        }
        if !changed {
            break;
        }
    }

    // Phase 2: single deterministic pass over layout order recording every violation.
    let state = State {
        policy,
        propagate_slots,
        tainted: &tainted,
        slot_tainted: &slot_tainted,
        origins: &origins,
    };
    for b in 0..view.blocks() {
        let block = Block(b as u32);
        for inst in view.block(block) {
            check_inst(view, block, inst, &state, &mut violations);
        }
    }

    CtReport { violations }
}

/// Converged read-only taint state passed into Phase 2's per-instruction checker.
struct State<'a> {
    policy: &'a CtPolicy<'a>,
    propagate_slots: bool,
    tainted: &'a [bool],
    slot_tainted: &'a [bool],
    origins: &'a [PtrOrigin],
}

#[inline]
fn set_tainted(tainted: &mut [bool], inst: usize, is_secret: bool) -> bool {
    if is_secret && !tainted[inst] {
        tainted[inst] = true;
        true
    } else {
        false
    }
}

#[inline]
fn set_origin(origins: &mut [PtrOrigin], inst: usize, incoming: PtrOrigin) -> bool {
    let joined = origins[inst].join(incoming);
    if joined != origins[inst] {
        origins[inst] = joined;
        true
    } else {
        false
    }
}

#[inline]
fn origin_is_tainted(origin: PtrOrigin, slot_tainted: &[bool]) -> bool {
    match origin {
        PtrOrigin::Unknown => false,
        PtrOrigin::Slot(slot) => slot_tainted.get(slot.index()).copied().unwrap_or(false),
        PtrOrigin::AnySlot => slot_tainted.iter().any(|&it| it),
    }
}

#[inline]
fn taint_origin(origin: PtrOrigin, slot_tainted: &mut [bool]) -> bool {
    match origin {
        PtrOrigin::Unknown => false,
        PtrOrigin::Slot(slot) => {
            if let Some(cell) = slot_tainted.get_mut(slot.index())
                && !*cell
            {
                *cell = true;
                true
            } else {
                false
            }
        }
        PtrOrigin::AnySlot => {
            let mut changed = false;
            for cell in slot_tainted.iter_mut() {
                if !*cell {
                    *cell = true;
                    changed = true;
                }
            }
            changed
        }
    }
}

#[inline]
fn value_or_slot_is_secret(
    v: Value,
    propagate_slots: bool,
    tainted: &[bool],
    slot_tainted: &[bool],
    origins: &[PtrOrigin],
) -> bool {
    tainted[v.index()] || (propagate_slots && origin_is_tainted(origins[v.index()], slot_tainted))
}

fn propagate_target(
    view: View<'_>,
    target: Target<'_>,
    tainted: &mut [bool],
    origins: &mut [PtrOrigin],
) -> bool {
    let mut changed = false;
    let params = view.params(target.block);
    for (arg, param_inst) in target.args.iter().zip(params) {
        changed |= set_tainted(tainted, param_inst, tainted[arg.index()]);
        changed |= set_origin(origins, param_inst, origins[arg.index()]);
    }
    changed
}

fn propagate_inst(
    view: View<'_>,
    inst: usize,
    policy: &CtPolicy<'_>,
    propagate_slots: bool,
    tainted: &mut [bool],
    slot_tainted: &mut [bool],
    origins: &mut [PtrOrigin],
) -> bool {
    let op = view.op(inst);
    let mut ops = view.operands(inst);
    match op {
        // Constants, parameters (seeded or fed by incoming edges), and pure non-value ops.
        Op::Param
        | Op::Iconst
        | Op::IconstWide
        | Op::Fconst
        | Op::FconstWide
        | Op::Vconst
        | Op::Null
        | Op::Uninit
        | Op::FuncAddr
        | Op::DataAddr
        | Op::TlsAddr
        | Op::SlotLive
        | Op::SlotDead
        | Op::Fence
        | Op::FrameAddress
        | Op::ReturnAddress
        | Op::StackPointer
        | Op::Assume
        | Op::Return
        | Op::Unreachable
        | Op::Trap
        | Op::Resume
        | Op::Suspend
        | Op::Cancelled => false,

        Op::SlotAddr => {
            let slot = ops.slot();
            set_origin(origins, inst, PtrOrigin::Slot(slot))
        }

        // Single-value operand ops (pure conversions, unary math, bit ops, reductions).
        Op::Neg
        | Op::Not
        | Op::Clz
        | Op::Ctz
        | Op::Popcnt
        | Op::Bswap
        | Op::Bitrev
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
        | Op::Fneg
        | Op::Fabs
        | Op::Sqrt
        | Op::Floor
        | Op::Ceil
        | Op::Ftrunc
        | Op::Nearest
        | Op::Fround
        | Op::PtrAddr
        | Op::Expose
        | Op::FromExposed
        | Op::Splat
        | Op::ReduceAdd
        | Op::ReduceMul
        | Op::ReduceAnd
        | Op::ReduceOr
        | Op::ReduceXor
        | Op::ReduceUmin
        | Op::ReduceUmax
        | Op::ReduceSmin
        | Op::ReduceSmax
        | Op::ReduceFmin
        | Op::ReduceFmax
        | Op::Bitmask => {
            let a = ops.value();
            set_tainted(tainted, inst, tainted[a.index()])
        }

        Op::Freeze | Op::AddrSpaceCast => {
            let a = ops.value();
            let mut changed = set_tainted(tainted, inst, tainted[a.index()]);
            changed |= set_origin(origins, inst, origins[a.index()]);
            changed
        }

        Op::Extract | Op::Project => {
            let a = ops.value();
            set_tainted(tainted, inst, tainted[a.index()])
        }

        // Two-value operand ops.
        Op::Add
        | Op::Sub
        | Op::Mul
        | Op::Udiv
        | Op::Sdiv
        | Op::Urem
        | Op::Srem
        | Op::And
        | Op::Or
        | Op::Xor
        | Op::Shl
        | Op::Lshr
        | Op::Ashr
        | Op::Rotl
        | Op::Rotr
        | Op::Umulhi
        | Op::Smulhi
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
        | Op::UmulOverflow
        | Op::SmulOverflow
        | Op::Fadd
        | Op::Fsub
        | Op::Fmul
        | Op::Fdiv
        | Op::Frem
        | Op::FminNum
        | Op::FmaxNum
        | Op::Fminimum
        | Op::Fmaximum
        | Op::Fcopysign
        | Op::Swizzle
        | Op::ReduceFadd
        | Op::ReduceFmul
        | Op::Insert
        | Op::Shuffle => {
            let a = ops.value();
            let b = ops.value();
            set_tainted(tainted, inst, tainted[a.index()] || tainted[b.index()])
        }

        Op::Icmp => {
            let _cond = ops.int_cond();
            let a = ops.value();
            let b = ops.value();
            set_tainted(tainted, inst, tainted[a.index()] || tainted[b.index()])
        }

        Op::Fcmp => {
            let _cond = ops.float_cond();
            let a = ops.value();
            let b = ops.value();
            set_tainted(tainted, inst, tainted[a.index()] || tainted[b.index()])
        }

        Op::Select => {
            let cond = ops.value();
            let a = ops.value();
            let b = ops.value();
            let mut changed = set_tainted(
                tainted,
                inst,
                tainted[cond.index()] || tainted[a.index()] || tainted[b.index()],
            );
            let merged = origins[a.index()].join(origins[b.index()]);
            changed |= set_origin(origins, inst, merged);
            changed
        }

        Op::Fma | Op::Fmuladd => {
            let a = ops.value();
            let b = ops.value();
            let c = ops.value();
            set_tainted(
                tainted,
                inst,
                tainted[a.index()] || tainted[b.index()] || tainted[c.index()],
            )
        }

        Op::PtrAdd | Op::PtrWithAddr => {
            let base = ops.value();
            let offset_or_addr = ops.value();
            let mut changed =
                set_tainted(tainted, inst, tainted[base.index()] || tainted[offset_or_addr.index()]);
            changed |= set_origin(origins, inst, origins[base.index()]);
            changed
        }

        // Memory operations.
        Op::Load => {
            let ptr = ops.value();
            let _off = ops.offset();
            let secret = tainted[ptr.index()]
                || (propagate_slots && origin_is_tainted(origins[ptr.index()], slot_tainted));
            set_tainted(tainted, inst, secret)
        }

        Op::Store => {
            let val = ops.value();
            let ptr = ops.value();
            let _off = ops.offset();
            if propagate_slots && tainted[val.index()] {
                taint_origin(origins[ptr.index()], slot_tainted)
            } else {
                false
            }
        }

        Op::AtomicLoad => {
            let ptr = ops.value();
            let secret = tainted[ptr.index()]
                || (propagate_slots && origin_is_tainted(origins[ptr.index()], slot_tainted));
            set_tainted(tainted, inst, secret)
        }

        Op::AtomicStore => {
            let val = ops.value();
            let ptr = ops.value();
            if propagate_slots && tainted[val.index()] {
                taint_origin(origins[ptr.index()], slot_tainted)
            } else {
                false
            }
        }

        Op::AtomicRmw => {
            let _rmw = ops.rmw();
            let ptr = ops.value();
            let val = ops.value();
            let mut changed = false;
            if propagate_slots && tainted[val.index()] {
                changed |= taint_origin(origins[ptr.index()], slot_tainted);
            }
            let secret = tainted[ptr.index()]
                || tainted[val.index()]
                || (propagate_slots && origin_is_tainted(origins[ptr.index()], slot_tainted));
            changed |= set_tainted(tainted, inst, secret);
            changed
        }

        Op::Cmpxchg => {
            let ptr = ops.value();
            let expected = ops.value();
            let new = ops.value();
            let mut changed = false;
            if propagate_slots && tainted[new.index()] {
                changed |= taint_origin(origins[ptr.index()], slot_tainted);
            }
            let secret = tainted[ptr.index()]
                || tainted[expected.index()]
                || tainted[new.index()]
                || (propagate_slots && origin_is_tainted(origins[ptr.index()], slot_tainted));
            changed |= set_tainted(tainted, inst, secret);
            changed
        }

        Op::Memcpy | Op::Memmove => {
            let dst = ops.value();
            let src = ops.value();
            let _len = ops.value();
            if propagate_slots && origin_is_tainted(origins[src.index()], slot_tainted) {
                taint_origin(origins[dst.index()], slot_tainted)
            } else {
                false
            }
        }

        Op::Memset => {
            let dst = ops.value();
            let byte = ops.value();
            let _len = ops.value();
            if propagate_slots && tainted[byte.index()] {
                taint_origin(origins[dst.index()], slot_tainted)
            } else {
                false
            }
        }

        Op::Memcmp => {
            let a = ops.value();
            let b = ops.value();
            let len = ops.value();
            let secret = tainted[a.index()]
                || tainted[b.index()]
                || tainted[len.index()]
                || (propagate_slots
                    && (origin_is_tainted(origins[a.index()], slot_tainted)
                        || origin_is_tainted(origins[b.index()], slot_tainted)));
            set_tainted(tainted, inst, secret)
        }

        Op::MaskedLoad | Op::Gather => {
            let ptr = ops.value();
            let mask = ops.value();
            let passthru = ops.value();
            let secret = tainted[ptr.index()]
                || tainted[mask.index()]
                || tainted[passthru.index()]
                || (propagate_slots && origin_is_tainted(origins[ptr.index()], slot_tainted));
            set_tainted(tainted, inst, secret)
        }

        Op::MaskedStore | Op::Scatter => {
            let val = ops.value();
            let ptr = ops.value();
            let mask = ops.value();
            if propagate_slots && (tainted[val.index()] || tainted[mask.index()]) {
                taint_origin(origins[ptr.index()], slot_tainted)
            } else {
                false
            }
        }

        // Calls, intrinsics, and inline asm.
        Op::Call => {
            let callee = ops.reference();
            let _sig = ops.sig();
            let args = ops.values();
            if policy.declassify_callees.contains(&callee) {
                return false;
            }
            let secret = args
                .iter()
                .any(|a| value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins));
            set_tainted(tainted, inst, secret)
        }

        Op::Invoke => {
            let callee = ops.reference();
            let _sig = ops.sig();
            let _normal = ops.block();
            let _unwind = ops.block();
            let args = ops.values();
            if policy.declassify_callees.contains(&callee) {
                return false;
            }
            let secret = args
                .iter()
                .any(|a| value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins));
            set_tainted(tainted, inst, secret)
        }

        Op::CallIndirect => {
            let callee = ops.value();
            let _sig = ops.sig();
            let args = ops.values();
            let secret = tainted[callee.index()]
                || args
                    .iter()
                    .any(|a| value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins));
            set_tainted(tainted, inst, secret)
        }

        Op::InvokeIndirect => {
            let callee = ops.value();
            let _sig = ops.sig();
            let _normal = ops.block();
            let _unwind = ops.block();
            let args = ops.values();
            let secret = tainted[callee.index()]
                || args
                    .iter()
                    .any(|a| value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins));
            set_tainted(tainted, inst, secret)
        }

        Op::TailCall | Op::TailCallIndirect => false,

        Op::TargetIntrinsic => {
            let intr = ops.intrinsic();
            let args = ops.values();
            if policy.declassify_intrinsics.contains(&intr) {
                return false;
            }
            let secret = args
                .iter()
                .any(|a| value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins));
            set_tainted(tainted, inst, secret)
        }

        Op::Asm => {
            let _asm = ops.asm();
            let inputs = ops.values();
            let secret = inputs
                .iter()
                .any(|a| value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins));
            set_tainted(tainted, inst, secret)
        }

        Op::AsmBr => {
            let _asm = ops.asm();
            let _fallthrough = ops.block();
            let _labels = ops.blocks();
            let inputs = ops.values();
            let secret = inputs
                .iter()
                .any(|a| value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins));
            set_tainted(tainted, inst, secret)
        }

        // Control-flow block-parameter propagation.
        Op::Jump => {
            let target = ops.target();
            propagate_target(view, target, tainted, origins)
        }

        Op::Br => {
            let _cond = ops.value();
            let then = ops.target();
            let otherwise = ops.target();
            let mut changed = propagate_target(view, then, tainted, origins);
            changed |= propagate_target(view, otherwise, tainted, origins);
            changed
        }

        Op::Switch => {
            let scrutinee = ops.value();
            let default = ops.target();
            let mut changed = propagate_target(view, default, tainted, origins);
            for (_, target) in ops.cases(scrutinee) {
                changed |= propagate_target(view, target, tainted, origins);
            }
            changed
        }

        // GPU operations (148..=155).
        Op::GpuBarrier | Op::GpuBuiltin | Op::GpuDiscard => false,

        Op::GpuDeriv => {
            let _kind = ops.imm();
            let a = ops.value();
            set_tainted(tainted, inst, tainted[a.index()])
        }

        Op::SubgroupOp | Op::RayQuery => {
            let _kind = ops.imm();
            let args = ops.values();
            let secret = args
                .iter()
                .any(|a| value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins));
            set_tainted(tainted, inst, secret)
        }

        Op::TexSample => {
            let _kind = ops.imm();
            let tex = ops.value();
            let sampler = ops.value();
            let coords = ops.values();
            let secret = value_or_slot_is_secret(tex, propagate_slots, tainted, slot_tainted, origins)
                || value_or_slot_is_secret(sampler, propagate_slots, tainted, slot_tainted, origins)
                || coords
                    .iter()
                    .any(|a| value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins));
            set_tainted(tainted, inst, secret)
        }
    }
}

fn check_inst<A: Allocator>(
    view: View<'_>,
    block: Block,
    inst: usize,
    state: &State<'_>,
    violations: &mut Vec<CtViolation, A>,
) {
    let State { policy, propagate_slots, tainted, slot_tainted, origins } = *state;
    let op = view.op(inst);
    let inst_u32 = inst as u32;
    let mut ops = view.operands(inst);

    match op {
        // Blessed constant-time primitives & pure dataflow operations.
        Op::Param
        | Op::Iconst
        | Op::IconstWide
        | Op::Fconst
        | Op::FconstWide
        | Op::Vconst
        | Op::Null
        | Op::Uninit
        | Op::Add
        | Op::Sub
        | Op::Mul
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
        | Op::Umulhi
        | Op::Smulhi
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
        | Op::UmulOverflow
        | Op::SmulOverflow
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
        | Op::Fmul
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
        | Op::Fma
        | Op::Fmuladd
        | Op::Freeze
        | Op::Assume
        | Op::PtrAddr
        | Op::Expose
        | Op::FuncAddr
        | Op::DataAddr
        | Op::TlsAddr
        | Op::SlotAddr
        | Op::SlotLive
        | Op::SlotDead
        | Op::Fence
        | Op::Splat
        | Op::Extract
        | Op::Insert
        | Op::Shuffle
        | Op::Swizzle
        | Op::ReduceAdd
        | Op::ReduceMul
        | Op::ReduceAnd
        | Op::ReduceOr
        | Op::ReduceXor
        | Op::ReduceUmin
        | Op::ReduceUmax
        | Op::ReduceSmin
        | Op::ReduceSmax
        | Op::ReduceFadd
        | Op::ReduceFmul
        | Op::ReduceFmin
        | Op::ReduceFmax
        | Op::Bitmask
        | Op::Project
        | Op::FrameAddress
        | Op::ReturnAddress
        | Op::StackPointer
        | Op::Jump
        | Op::Return
        | Op::Unreachable
        | Op::Trap
        | Op::Resume
        | Op::Suspend
        | Op::Cancelled => {}

        // Secret-dependent control flow.
        Op::Br => {
            let cond = ops.value();
            if tainted[cond.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretBranch { block, inst: inst_u32 },
                    value: cond,
                });
            }
        }

        Op::Switch => {
            let scrutinee = ops.value();
            if tainted[scrutinee.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretBranch { block, inst: inst_u32 },
                    value: scrutinee,
                });
            }
        }

        // Variable-latency integer & floating-point division / remainder / sqrt (KyberSlash).
        Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::Fdiv | Op::Frem => {
            let a = ops.value();
            let b = ops.value();
            let secret_val = if tainted[a.index()] {
                Some(a)
            } else if tainted[b.index()] {
                Some(b)
            } else {
                None
            };
            if let Some(value) = secret_val {
                violations.push(CtViolation {
                    kind: CtViolationKind::VariableLatencyOp {
                        block,
                        inst: inst_u32,
                        op_name: op.name(),
                    },
                    value,
                });
            }
        }

        Op::Sqrt => {
            let a = ops.value();
            if tainted[a.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::VariableLatencyOp {
                        block,
                        inst: inst_u32,
                        op_name: op.name(),
                    },
                    value: a,
                });
            }
        }

        // Secret-dependent pointer arithmetic / memory addresses.
        Op::PtrAdd => {
            let base = ops.value();
            let offset = ops.value();
            if tainted[offset.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: offset,
                });
            } else if tainted[base.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: base,
                });
            }
        }

        Op::PtrWithAddr => {
            let base = ops.value();
            let addr = ops.value();
            if tainted[addr.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: addr,
                });
            } else if tainted[base.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: base,
                });
            }
        }

        Op::FromExposed => {
            let addr = ops.value();
            if tainted[addr.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: addr,
                });
            }
        }

        Op::Load => {
            let ptr = ops.value();
            let _off = ops.offset();
            if tainted[ptr.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: ptr,
                });
            }
        }

        Op::Store => {
            let _val = ops.value();
            let ptr = ops.value();
            let _off = ops.offset();
            if tainted[ptr.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: ptr,
                });
            }
        }

        Op::AtomicLoad => {
            let ptr = ops.value();
            if tainted[ptr.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: ptr,
                });
            }
        }

        Op::AtomicStore => {
            let _val = ops.value();
            let ptr = ops.value();
            if tainted[ptr.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: ptr,
                });
            }
        }

        Op::AtomicRmw => {
            let _rmw = ops.rmw();
            let ptr = ops.value();
            if tainted[ptr.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: ptr,
                });
            }
        }

        Op::Cmpxchg => {
            let ptr = ops.value();
            if tainted[ptr.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: ptr,
                });
            }
        }

        Op::Memcpy | Op::Memmove => {
            let dst = ops.value();
            let src = ops.value();
            let len = ops.value();
            if tainted[dst.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: dst,
                });
            } else if tainted[src.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: src,
                });
            }
            if tainted[len.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::VariableLatencyOp {
                        block,
                        inst: inst_u32,
                        op_name: op.name(),
                    },
                    value: len,
                });
            }
        }

        Op::Memset => {
            let dst = ops.value();
            let _byte = ops.value();
            let len = ops.value();
            if tainted[dst.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: dst,
                });
            }
            if tainted[len.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::VariableLatencyOp {
                        block,
                        inst: inst_u32,
                        op_name: op.name(),
                    },
                    value: len,
                });
            }
        }

        Op::Memcmp => {
            let a = ops.value();
            let b = ops.value();
            let len = ops.value();
            if tainted[a.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: a,
                });
            } else if tainted[b.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: b,
                });
            }
            let secret_cmp = if tainted[len.index()] {
                Some(len)
            } else if propagate_slots && origin_is_tainted(origins[a.index()], slot_tainted) {
                Some(a)
            } else if propagate_slots && origin_is_tainted(origins[b.index()], slot_tainted) {
                Some(b)
            } else {
                None
            };
            if let Some(value) = secret_cmp {
                violations.push(CtViolation {
                    kind: CtViolationKind::VariableLatencyOp {
                        block,
                        inst: inst_u32,
                        op_name: op.name(),
                    },
                    value,
                });
            }
        }

        Op::MaskedLoad | Op::Gather => {
            let ptr = ops.value();
            if tainted[ptr.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: ptr,
                });
            }
        }

        Op::MaskedStore | Op::Scatter => {
            let _val = ops.value();
            let ptr = ops.value();
            if tainted[ptr.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: ptr,
                });
            }
        }

        // Calls, invokes, tail calls, intrinsics, and inline asm.
        Op::Call | Op::TailCall => {
            let callee = ops.reference();
            let _sig = ops.sig();
            let args = ops.values();
            if !policy.allowed_callees.contains(&callee) && !policy.declassify_callees.contains(&callee) {
                if let Some(arg) = args.iter().find(|&a| {
                    value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins)
                }) {
                    violations.push(CtViolation {
                        kind: CtViolationKind::SecretCall { block, inst: inst_u32 },
                        value: arg,
                    });
                }
            }
        }

        Op::Invoke => {
            let callee = ops.reference();
            let _sig = ops.sig();
            let _normal = ops.block();
            let _unwind = ops.block();
            let args = ops.values();
            if !policy.allowed_callees.contains(&callee) && !policy.declassify_callees.contains(&callee) {
                if let Some(arg) = args.iter().find(|&a| {
                    value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins)
                }) {
                    violations.push(CtViolation {
                        kind: CtViolationKind::SecretCall { block, inst: inst_u32 },
                        value: arg,
                    });
                }
            }
        }

        Op::CallIndirect | Op::TailCallIndirect => {
            let callee = ops.value();
            let _sig = ops.sig();
            let args = ops.values();
            if tainted[callee.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretBranch { block, inst: inst_u32 },
                    value: callee,
                });
            }
            if let Some(arg) = args
                .iter()
                .find(|&a| value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins))
            {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretCall { block, inst: inst_u32 },
                    value: arg,
                });
            }
        }

        Op::InvokeIndirect => {
            let callee = ops.value();
            let _sig = ops.sig();
            let _normal = ops.block();
            let _unwind = ops.block();
            let args = ops.values();
            if tainted[callee.index()] {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretBranch { block, inst: inst_u32 },
                    value: callee,
                });
            }
            if let Some(arg) = args
                .iter()
                .find(|&a| value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins))
            {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretCall { block, inst: inst_u32 },
                    value: arg,
                });
            }
        }

        Op::TargetIntrinsic => {
            let intr = ops.intrinsic();
            let args = ops.values();
            if !policy.allowed_intrinsics.contains(&intr) && !policy.declassify_intrinsics.contains(&intr) {
                if let Some(arg) = args.iter().find(|&a| {
                    value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins)
                }) {
                    violations.push(CtViolation {
                        kind: CtViolationKind::SecretCall { block, inst: inst_u32 },
                        value: arg,
                    });
                }
            }
        }

        Op::Asm => {
            let _asm = ops.asm();
            let inputs = ops.values();
            if let Some(arg) = inputs
                .iter()
                .find(|&a| value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins))
            {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretCall { block, inst: inst_u32 },
                    value: arg,
                });
            }
        }

        Op::AsmBr => {
            let _asm = ops.asm();
            let _fallthrough = ops.block();
            let _labels = ops.blocks();
            let inputs = ops.values();
            if let Some(arg) = inputs
                .iter()
                .find(|&a| value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins))
            {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretCall { block, inst: inst_u32 },
                    value: arg,
                });
            }
        }

        // GPU operations (148..=155).
        Op::AddrSpaceCast | Op::GpuBarrier | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv => {}

        Op::SubgroupOp => {
            let _kind = ops.imm();
            let args = ops.values();
            if let Some(arg) = args
                .iter()
                .find(|&a| value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins))
            {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretCall { block, inst: inst_u32 },
                    value: arg,
                });
            }
        }

        Op::TexSample => {
            let _kind = ops.imm();
            let tex = ops.value();
            let sampler = ops.value();
            let coords = ops.values();
            let bad = if value_or_slot_is_secret(tex, propagate_slots, tainted, slot_tainted, origins) {
                Some(tex)
            } else if value_or_slot_is_secret(sampler, propagate_slots, tainted, slot_tainted, origins) {
                Some(sampler)
            } else {
                coords
                    .iter()
                    .find(|&a| value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins))
            };
            if let Some(arg) = bad {
                violations.push(CtViolation {
                    kind: CtViolationKind::SecretMemoryAddress { block, inst: inst_u32 },
                    value: arg,
                });
            }
        }

        Op::RayQuery => {
            let _kind = ops.imm();
            let args = ops.values();
            if let Some(arg) = args
                .iter()
                .find(|&a| value_or_slot_is_secret(a, propagate_slots, tainted, slot_tainted, origins))
            {
                violations.push(CtViolation {
                    kind: CtViolationKind::VariableLatencyOp { block, inst: inst_u32, op_name: op.name() },
                    value: arg,
                });
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        flags::{Flags, IntCond},
        func::{BlockKind, Conv, Func, RefKind, SlotKind},
        ty::Ty,
    };

    /// Helper building a function with a secret spilled through a stack slot and then branched on.
    fn build_spilled_secret_branch<A: Allocator + Clone>(alloc: A) -> Func<A> {
        let mut b = Builder::<A, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let slot = b.slot(8, 3, SlotKind::Temp);

        let entry = b.create_block(BlockKind::Normal);
        let bb_then = b.create_block(BlockKind::Normal);
        let bb_else = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let secret = b.param(Ty::I64);
        let addr = b.slot_addr(slot);
        b.store(Flags::NONE, secret, addr, 0, MemAttrs::aligned(3));
        let reloaded = b.load(Ty::I64, Flags::NONE, addr, 0, MemAttrs::aligned(3));
        let zero = b.iconst(Ty::I64, 0);
        let is_zero = b.icmp(IntCond::Eq, reloaded, zero);
        b.br(Flags::NONE, is_zero, (bb_then, &[]), (bb_else, &[]));

        b.begin(bb_then);
        let one = b.iconst(Ty::I64, 1);
        b.ret(&[one]);

        b.begin(bb_else);
        let two = b.iconst(Ty::I64, 2);
        b.ret(&[two]);

        b.finish_checked().expect("valid spilled-secret LIR")
    }

    #[test]
    fn branchless_select_and_arithmetic_pass_cleanly() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I1), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);

        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let cond = b.param(Ty::I1);
        let a = b.param(Ty::I64);
        let c = b.param(Ty::I64);
        let sum = b.binary(Op::Add, Flags::NONE, a, c);
        let prod = b.binary(Op::Mul, Flags::NONE, sum, a);
        let mixed = b.binary(Op::Xor, Flags::NONE, prod, c);
        let chosen = b.select(Flags::NONE, cond, mixed, c);
        b.ret(&[chosen]);

        let func = b.finish_checked().expect("valid branchless LIR");
        let report = verify_constant_time(func.view(), &[0, 1, 2], &[], &[], alloc);
        assert!(report.is_constant_time(), "expected 0 violations, got {:?}", report.violations);
    }

    #[test]
    fn secret_branch_is_rejected() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);

        let entry = b.create_block(BlockKind::Normal);
        let bb_then = b.create_block(BlockKind::Normal);
        let bb_else = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let secret = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let cond = b.icmp(IntCond::Ne, secret, zero);
        b.br(Flags::NONE, cond, (bb_then, &[]), (bb_else, &[]));

        b.begin(bb_then);
        let one = b.iconst(Ty::I64, 1);
        b.ret(&[one]);

        b.begin(bb_else);
        let two = b.iconst(Ty::I64, 2);
        b.ret(&[two]);

        let func = b.finish_checked().expect("valid secret-branch LIR");
        let report = verify_constant_time(func.view(), &[0], &[], &[], alloc);
        assert_eq!(report.violations.len(), 1);
        assert!(matches!(
            report.violations[0].kind,
            CtViolationKind::SecretBranch { block: Block(0), .. }
        ));
        assert_eq!(report.violations[0].value, cond);
    }

    #[test]
    fn secret_division_kyberslash_is_rejected() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        b.set_signature(sig);

        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let secret = b.param(Ty::I32);
        let q = b.iconst(Ty::I32, 3329);
        let quot = b.binary(Op::Udiv, Flags::NONE, secret, q);
        let rem = b.binary(Op::Urem, Flags::NONE, secret, q);
        let out = b.binary(Op::Add, Flags::NONE, quot, rem);
        b.ret(&[out]);

        let func = b.finish_checked().expect("valid KyberSlash LIR");
        let report = verify_constant_time(func.view(), &[0], &[], &[], alloc);
        assert_eq!(report.violations.len(), 2);
        assert!(matches!(
            report.violations[0].kind,
            CtViolationKind::VariableLatencyOp { block: Block(0), op_name: "udiv", .. }
        ));
        assert!(matches!(
            report.violations[1].kind,
            CtViolationKind::VariableLatencyOp { block: Block(0), op_name: "urem", .. }
        ));
    }

    #[test]
    fn secret_memory_index_is_rejected() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);

        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let table = b.param(Ty::PTR);
        let secret_idx = b.param(Ty::I64);
        let shift = b.iconst(Ty::I64, 3);
        let byte_off = b.binary(Op::Shl, Flags::NONE, secret_idx, shift);
        let elem_ptr = b.ptr_add(Flags::NONE, table, byte_off);
        let val = b.load(Ty::I64, Flags::NONE, elem_ptr, 0, MemAttrs::aligned(3));
        b.ret(&[val]);

        let func = b.finish_checked().expect("valid secret-index LIR");
        // Param 0 (`table`) is public, param 1 (`secret_idx`) is secret.
        let report = verify_constant_time(func.view(), &[1], &[], &[], alloc);
        assert!(!report.is_constant_time());
        assert!(report.violations.iter().all(|v| matches!(
            v.kind,
            CtViolationKind::SecretMemoryAddress { block: Block(0), .. }
        )));
        assert!(report.violations.iter().any(|v| v.value == byte_off));
        assert!(report.violations.iter().any(|v| v.value == elem_ptr));
    }

    #[test]
    fn secret_spilled_through_stack_slot_caught_transitively() {
        let alloc = blaze_own::testing::heap().alloc();
        let func = build_spilled_secret_branch(alloc);
        let report = verify_constant_time(func.view(), &[0], &[], &[], alloc);
        assert_eq!(report.violations.len(), 1);
        assert!(matches!(
            report.violations[0].kind,
            CtViolationKind::SecretBranch { block: Block(0), .. }
        ));
    }

    #[test]
    fn planted_bug_control_without_slot_propagation_misses_spilled_secret() {
        let alloc = blaze_own::testing::heap().alloc();
        let func = build_spilled_secret_branch(alloc);
        let policy = CtPolicy { secret_params: &[0], ..CtPolicy::default() };
        // Control: with stack-slot taint propagation disabled, the spilled-secret branch escapes.
        let buggy = analyze_in(func.view(), &policy, false, alloc);
        assert!(
            buggy.is_constant_time(),
            "planted-bug control must miss the spilled secret when slot propagation is off, got {:?}",
            buggy.violations
        );
        // With stack-slot taint propagation enabled, the real verifier catches it.
        let fixed = verify_constant_time_in(func.view(), &policy, alloc);
        assert_eq!(fixed.violations.len(), 1);
        assert!(matches!(
            fixed.violations[0].kind,
            CtViolationKind::SecretBranch { block: Block(0), .. }
        ));
    }

    #[test]
    fn callees_allowed_and_declassify_policy() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let callee_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        let callee = b.reference(RefKind::Func, 0);

        let entry = b.create_block(BlockKind::Normal);
        let bb_then = b.create_block(BlockKind::Normal);
        let bb_else = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let secret = b.param(Ty::I64);
        let res = b.call(Flags::NONE, callee, callee_sig, &[secret]);
        let zero = b.iconst(Ty::I64, 0);
        let cond = b.icmp(IntCond::Eq, res, zero);
        b.br(Flags::NONE, cond, (bb_then, &[]), (bb_else, &[]));

        b.begin(bb_then);
        b.ret(&[res]);

        b.begin(bb_else);
        b.ret(&[zero]);

        let func = b.finish_checked().expect("valid callee-policy LIR");

        // Unverified callee: flags both the unverified call AND the downstream secret branch.
        let unverified = verify_constant_time(func.view(), &[0], &[], &[], alloc);
        assert_eq!(unverified.violations.len(), 2);
        assert!(matches!(unverified.violations[0].kind, CtViolationKind::SecretCall { .. }));
        assert!(matches!(unverified.violations[1].kind, CtViolationKind::SecretBranch { .. }));

        // Verified CT callee: call is allowed, but return value remains secret so branch fails.
        let allowed = verify_constant_time(func.view(), &[0], &[callee], &[], alloc);
        assert_eq!(allowed.violations.len(), 1);
        assert!(matches!(allowed.violations[0].kind, CtViolationKind::SecretBranch { .. }));

        // Explicit declassification callee: call is allowed and return value is public.
        let declassified = verify_constant_time(func.view(), &[0], &[], &[callee], alloc);
        assert!(declassified.is_constant_time());
    }
}
