//! Static `#[blaze::no_panic]` panic-freedom verifier over Blaze AIR (Stage A
//! [`AirBodyView`] and Stage B [`blaze_lir::View`]).
//!
//! Performs deterministic BFS reachability from entry block `0` and verifies that **zero**
//! reachable instructions can panic, trap, abort, unwind, perform unchecked bounds indexing,
//! trigger unchecked overflow/div-by-zero traps, or call unproven/panicking callees.
//!
//! - On success: returns a non-forgeable [`NoPanicProof`].
//! - On failure: returns a [`NoPanicViolation`] naming the exact failing `block`, `inst`,
//!   typed [`NoPanicReason`], and exact shortest reachable `block_path` from entry block `0`
//!   to `block`.
#![blaze::sans_io]

use core::fmt;

use blaze_lir::cfg::for_each_succ;
use blaze_lir::func::{AsmRec, BlockKind as LirBlockKind, RefId};
use blaze_lir::{Block as LirBlock, Flags, Op as LirOp, View as LirView};
use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};
use blaze_zir::blaze_flags;

use crate::tys::{
    AirBodyView, AssertKind, BinOp, BlockKind as AirBlockKind, Callee, CalleeId, ItemId, Operand,
    PlaceId, Proj, StmtKind, SuspendKind, Unwind, Value as AirValue,
};

const NONE_U32: u32 = u32::MAX;

/// Assertion sub-kind reported inside [`NoPanicReason::Assert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NoPanicAssertKind {
    Overflow,
    Bounds,
    DivisionByZero,
    RemainderByZero,
    ResumedAfterReturnOrPanic,
    User,
}

impl fmt::Display for NoPanicAssertKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Overflow => f.write_str("arithmetic overflow"),
            Self::Bounds => f.write_str("index out of bounds"),
            Self::DivisionByZero => f.write_str("division by zero"),
            Self::RemainderByZero => f.write_str("remainder by zero"),
            Self::ResumedAfterReturnOrPanic => f.write_str("coroutine resumed after completion"),
            Self::User => f.write_str("user assertion"),
        }
    }
}

/// Specific reason a reachable instruction violates `#[blaze::no_panic]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NoPanicReason {
    /// Explicit trap terminator (`Op::Trap`).
    Trap { code: u32 },
    /// Reachable `Unreachable` terminator.
    Unreachable,
    /// Reachable abort / terminate block or terminator.
    Abort,
    /// Reachable unwind resume or cleanup landing pad.
    UnwindResume,
    /// Reachable runtime assertion (`StmtKind::Assert`).
    Assert { kind: NoPanicAssertKind },
    /// Reachable refinement trap check (`StmtKind::RefineCheck`).
    RefineCheck,
    /// Integer division or remainder without static `NONZERO` (and `NSW` for signed div/rem) proof.
    UncheckedDivRem,
    /// Checked-overflow arithmetic (`Value::CheckedBinary`) or overflow trap.
    UncheckedOverflow,
    /// Dynamic array/slice index (`Proj::Index`) without bounds-check elimination.
    UncheckedBounds,
    /// Call to a panicking or unproven callee, or an unwinding `Invoke` / indirect call.
    PanicOrUnprovenCall,
    /// Inline assembly marked `MAY_UNWIND`.
    MayUnwindAsm,
}

impl fmt::Display for NoPanicReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Trap { code } => write!(f, "reachable trap (code {code})"),
            Self::Unreachable => f.write_str("reachable unreachable terminator"),
            Self::Abort => f.write_str("reachable abort/terminate"),
            Self::UnwindResume => f.write_str("reachable unwind resume or cleanup block"),
            Self::Assert { kind } => write!(f, "reachable runtime assert ({kind})"),
            Self::RefineCheck => f.write_str("reachable refinement check trap"),
            Self::UncheckedDivRem => f.write_str("unchecked integer division or remainder"),
            Self::UncheckedOverflow => f.write_str("unchecked overflow check"),
            Self::UncheckedBounds => f.write_str("unchecked dynamic bounds index"),
            Self::PanicOrUnprovenCall => f.write_str("call to panicking or unproven callee"),
            Self::MayUnwindAsm => f.write_str("inline assembly that may unwind"),
        }
    }
}

/// Failure diagnostic returned when `#[blaze::no_panic]` verification fails.
///
/// Carries the exact reachable shortest CFG path (`block_path`, starting at `0` and ending at
/// `block`) so diagnostics can show why the panic site is reachable.
pub struct NoPanicViolation {
    pub block: u32,
    pub inst: u32,
    pub reason: NoPanicReason,
    pub block_path: Vec<u32>,
}

impl PartialEq for NoPanicViolation {
    fn eq(&self, other: &Self) -> bool {
        self.block == other.block
            && self.inst == other.inst
            && self.reason == other.reason
            && self.block_path.as_slice() == other.block_path.as_slice()
    }
}

impl Eq for NoPanicViolation {}

impl fmt::Debug for NoPanicViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NoPanicViolation")
            .field("block", &self.block)
            .field("inst", &self.inst)
            .field("reason", &self.reason)
            .field("block_path", &self.block_path.as_slice())
            .finish()
    }
}

impl fmt::Display for NoPanicViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "no_panic violation at block {} inst {}: {} (path: {:?})",
            self.block,
            self.inst,
            self.reason,
            self.block_path.as_slice()
        )
    }
}

impl core::error::Error for NoPanicViolation {}

impl DropWith<Alloc<'_>> for NoPanicViolation {
    fn drop_with(self, alloc: Alloc<'_>) {
        self.block_path.drop_with(alloc);
    }
}

/// Non-forgeable proof token attesting that every reachable block and instruction in the
/// verified function is statically panic-free.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoPanicProof {
    reachable_blocks: u32,
    instructions_checked: u32,
}

impl NoPanicProof {
    /// Total number of reachable CFG blocks verified panic-free.
    #[inline]
    pub const fn reachable_blocks(self) -> u32 {
        self.reachable_blocks
    }

    /// Total number of reachable instructions/statements verified panic-free.
    #[inline]
    pub const fn instructions_checked(self) -> u32 {
        self.instructions_checked
    }
}

// ---------------------------------------------------------------------------
// Callee panic-freedom policies
// ---------------------------------------------------------------------------

/// Interprocedural callee oracle for Stage B LIR `#[blaze::no_panic]` checking.
pub trait NoPanicCalleePolicy {
    /// Returns `true` iff direct call target `callee` is already proven panic-free.
    fn is_callee_no_panic(&self, callee: RefId, view: LirView<'_>) -> bool;
}

/// Default strict policy: accepts calls marked [`Flags::PURE`], rejects all other callees.
#[derive(Clone, Copy, Debug, Default)]
pub struct StrictNoPanicPolicy;

impl NoPanicCalleePolicy for StrictNoPanicPolicy {
    #[inline]
    fn is_callee_no_panic(&self, _callee: RefId, _view: LirView<'_>) -> bool {
        false
    }
}

/// Policy trusting an explicit slice of proven-`no_panic` [`RefId`] callees.
#[derive(Clone, Copy, Debug)]
pub struct SliceNoPanicPolicy<'a>(pub &'a [RefId]);

impl NoPanicCalleePolicy for SliceNoPanicPolicy<'_> {
    #[inline]
    fn is_callee_no_panic(&self, callee: RefId, _view: LirView<'_>) -> bool {
        self.0.contains(&callee)
    }
}

/// Interprocedural callee oracle for Stage A AIR `#[blaze::no_panic]` checking.
pub trait AirNoPanicCalleePolicy {
    /// Returns `true` iff `item` is already proven panic-free.
    fn is_item_no_panic(&self, item: ItemId, body: AirBodyView<'_>) -> bool;
}

/// Default strict Stage A policy: rejects all non-proven calls.
#[derive(Clone, Copy, Debug, Default)]
pub struct StrictAirNoPanicPolicy;

impl AirNoPanicCalleePolicy for StrictAirNoPanicPolicy {
    #[inline]
    fn is_item_no_panic(&self, _item: ItemId, _body: AirBodyView<'_>) -> bool {
        false
    }
}

/// Stage A policy trusting an explicit slice of proven-`no_panic` [`ItemId`] callees.
#[derive(Clone, Copy, Debug)]
pub struct SliceAirNoPanicPolicy<'a>(pub &'a [ItemId]);

impl AirNoPanicCalleePolicy for SliceAirNoPanicPolicy<'_> {
    #[inline]
    fn is_item_no_panic(&self, item: ItemId, _body: AirBodyView<'_>) -> bool {
        self.0.contains(&item)
    }
}

// ---------------------------------------------------------------------------
// Shared BFS path helper
// ---------------------------------------------------------------------------

fn guard_vec<'a, T>(
    #[blaze::consumes] values: Vec<T>,
    alloc: Alloc<'a>,
) -> LinearGuard<Vec<T>, impl FnOnce(Vec<T>) + use<'a, T>> {
    LinearGuard::new(values, move |v| v.drop_with(alloc))
}

fn reconstruct_block_path(parent: &[u32], target: u32) -> Vec<u32>
using alloc: Alloc<'_> {
    let mut path = Vec::new();
    let mut cur = target;
    let mut steps = 0usize;
    while cur != NONE_U32 && steps <= parent.len() {
        path.push(cur);
        if cur == 0 {
            break;
        }
        cur = parent.get(cur as usize).copied().unwrap_or(NONE_U32);
        steps += 1;
    }
    path.as_mut_slice().reverse();
    path
}

// ---------------------------------------------------------------------------
// Stage B LIR `#[blaze::no_panic]` verifier (`blaze_lir::View`)
// ---------------------------------------------------------------------------

/// Verifies that every reachable block and instruction in a Stage B LIR function is
/// statically panic-free.
///
/// Unreachable dead blocks (for example, a bounds-check trap block detached after BCE) are
/// ignored. Every reachable instruction is checked exhaustively over [`blaze_lir::Op`].
pub fn verify_no_panic_lir(
    view: LirView<'_>,
    policy: &impl NoPanicCalleePolicy,
) -> Result<NoPanicProof, NoPanicViolation>
using alloc: Alloc<'_> {
    let num_blocks = view.blocks();
    if num_blocks == 0 {
        return Ok(NoPanicProof { reachable_blocks: 0, instructions_checked: 0 });
    }

    let mut visited = guard_vec(Vec::from_elem(false, num_blocks), alloc);
    let mut parent = guard_vec(Vec::from_elem(NONE_U32, num_blocks), alloc);
    let mut queue = guard_vec(Vec::with_capacity(num_blocks), alloc);

    visited[0] = true;
    queue.push(0u32);
    let mut q_head = 0usize;
    let mut reachable_blocks = 0u32;
    let mut instructions_checked = 0u32;

    while q_head < queue.len() {
        let b = queue[q_head];
        q_head += 1;
        reachable_blocks = reachable_blocks.saturating_add(1);

        let block = LirBlock(b);
        let range = view.block(block);
        let first_inst = range.start as u32;

        match view.block_kind(block) {
            LirBlockKind::Terminate => {
                return Err(NoPanicViolation {
                    block: b,
                    inst: first_inst,
                    reason: NoPanicReason::Abort,
                    block_path: reconstruct_block_path(&parent, b),
                });
            }
            LirBlockKind::Cleanup => {
                return Err(NoPanicViolation {
                    block: b,
                    inst: first_inst,
                    reason: NoPanicReason::UnwindResume,
                    block_path: reconstruct_block_path(&parent, b),
                });
            }
            LirBlockKind::Normal | LirBlockKind::Cold | LirBlockKind::Catch => {}
        }

        for inst in range {
            instructions_checked = instructions_checked.saturating_add(1);
            if let Some(reason) = check_lir_inst(view, inst, policy) {
                return Err(NoPanicViolation {
                    block: b,
                    inst: inst as u32,
                    reason,
                    block_path: reconstruct_block_path(&parent, b),
                });
            }
        }

        for_each_succ(&view, b, |succ| {
            let si = succ as usize;
            if si < num_blocks && !visited[si] {
                visited[si] = true;
                parent[si] = b;
                queue.push(succ);
            }
        });
    }

    Ok(NoPanicProof { reachable_blocks, instructions_checked })
}

fn check_lir_inst(
    view: LirView<'_>,
    inst: usize,
    policy: &impl NoPanicCalleePolicy,
) -> Option<NoPanicReason> {
    let op = view.op(inst);
    let flags = view.flags(inst);
    let mut o = view.operands(inst);
    match op {
        LirOp::Trap => Some(NoPanicReason::Trap { code: view.data[inst] }),
        LirOp::Unreachable => Some(NoPanicReason::Unreachable),
        LirOp::Resume => Some(NoPanicReason::UnwindResume),
        LirOp::Invoke | LirOp::InvokeIndirect => Some(NoPanicReason::PanicOrUnprovenCall),
        LirOp::Udiv | LirOp::Urem => {
            (!flags.contains(Flags::NONZERO)).then_some(NoPanicReason::UncheckedDivRem)
        }
        LirOp::Sdiv | LirOp::Srem => (!(flags.contains(Flags::NONZERO)
            && flags.contains(Flags::NSW)))
            .then_some(NoPanicReason::UncheckedDivRem),
        LirOp::Call | LirOp::TailCall => {
            let ref_id = o.reference();
            if flags.contains(Flags::PURE) || policy.is_callee_no_panic(ref_id, view) {
                None
            } else {
                Some(NoPanicReason::PanicOrUnprovenCall)
            }
        }
        LirOp::CallIndirect | LirOp::TailCallIndirect => {
            (!flags.contains(Flags::PURE)).then_some(NoPanicReason::PanicOrUnprovenCall)
        }
        LirOp::Asm | LirOp::AsmBr => {
            let asm_id = o.asm();
            view.asms
                .get(asm_id.index())
                .is_some_and(|rec| (rec.options & AsmRec::MAY_UNWIND) != 0)
                .then_some(NoPanicReason::MayUnwindAsm)
        }
        LirOp::Param
        | LirOp::Iconst
        | LirOp::IconstWide
        | LirOp::Fconst
        | LirOp::FconstWide
        | LirOp::Vconst
        | LirOp::Null
        | LirOp::Uninit
        | LirOp::Add
        | LirOp::Sub
        | LirOp::Mul
        | LirOp::Neg
        | LirOp::And
        | LirOp::Or
        | LirOp::Xor
        | LirOp::Not
        | LirOp::Shl
        | LirOp::Lshr
        | LirOp::Ashr
        | LirOp::Rotl
        | LirOp::Rotr
        | LirOp::Umulhi
        | LirOp::Smulhi
        | LirOp::UaddSat
        | LirOp::SaddSat
        | LirOp::UsubSat
        | LirOp::SsubSat
        | LirOp::Umin
        | LirOp::Umax
        | LirOp::Smin
        | LirOp::Smax
        | LirOp::UaddOverflow
        | LirOp::SaddOverflow
        | LirOp::UsubOverflow
        | LirOp::SsubOverflow
        | LirOp::UmulOverflow
        | LirOp::SmulOverflow
        | LirOp::Clz
        | LirOp::Ctz
        | LirOp::Popcnt
        | LirOp::Bswap
        | LirOp::Bitrev
        | LirOp::Icmp
        | LirOp::Fcmp
        | LirOp::Select
        | LirOp::Zext
        | LirOp::Sext
        | LirOp::Trunc
        | LirOp::Fpext
        | LirOp::Fptrunc
        | LirOp::FptoUi
        | LirOp::FptoSi
        | LirOp::UitoFp
        | LirOp::SitoFp
        | LirOp::Bitcast
        | LirOp::Fadd
        | LirOp::Fsub
        | LirOp::Fmul
        | LirOp::Fdiv
        | LirOp::Frem
        | LirOp::FminNum
        | LirOp::FmaxNum
        | LirOp::Fminimum
        | LirOp::Fmaximum
        | LirOp::Fcopysign
        | LirOp::Fneg
        | LirOp::Fabs
        | LirOp::Sqrt
        | LirOp::Floor
        | LirOp::Ceil
        | LirOp::Ftrunc
        | LirOp::Nearest
        | LirOp::Fround
        | LirOp::Fma
        | LirOp::Fmuladd
        | LirOp::Freeze
        | LirOp::Assume
        | LirOp::PtrAdd
        | LirOp::PtrAddr
        | LirOp::Expose
        | LirOp::FromExposed
        | LirOp::PtrWithAddr
        | LirOp::FuncAddr
        | LirOp::DataAddr
        | LirOp::TlsAddr
        | LirOp::SlotAddr
        | LirOp::SlotLive
        | LirOp::SlotDead
        | LirOp::Load
        | LirOp::Store
        | LirOp::Memcpy
        | LirOp::Memmove
        | LirOp::Memset
        | LirOp::Memcmp
        | LirOp::AtomicLoad
        | LirOp::AtomicStore
        | LirOp::AtomicRmw
        | LirOp::Cmpxchg
        | LirOp::Fence
        | LirOp::Splat
        | LirOp::Extract
        | LirOp::Insert
        | LirOp::Shuffle
        | LirOp::Swizzle
        | LirOp::ReduceAdd
        | LirOp::ReduceMul
        | LirOp::ReduceAnd
        | LirOp::ReduceOr
        | LirOp::ReduceXor
        | LirOp::ReduceUmin
        | LirOp::ReduceUmax
        | LirOp::ReduceSmin
        | LirOp::ReduceSmax
        | LirOp::ReduceFadd
        | LirOp::ReduceFmul
        | LirOp::ReduceFmin
        | LirOp::ReduceFmax
        | LirOp::Bitmask
        | LirOp::MaskedLoad
        | LirOp::MaskedStore
        | LirOp::Gather
        | LirOp::Scatter
        | LirOp::TargetIntrinsic
        | LirOp::Project
        | LirOp::FrameAddress
        | LirOp::ReturnAddress
        | LirOp::StackPointer
        | LirOp::Jump
        | LirOp::Br
        | LirOp::Switch
        | LirOp::Return
        | LirOp::Suspend
        | LirOp::Cancelled
        | LirOp::AddrSpaceCast
        | LirOp::GpuBarrier
        | LirOp::SubgroupOp
        | LirOp::GpuBuiltin
        | LirOp::GpuDiscard
        | LirOp::GpuDeriv
        | LirOp::TexSample
        | LirOp::RayQuery
        | LirOp::DynAlloca
        | LirOp::StackSave
        | LirOp::StackRestore => None,
    }
}

// ---------------------------------------------------------------------------
// Stage A AIR `#[blaze::no_panic]` verifier (`AirBodyView`)
// ---------------------------------------------------------------------------

/// Returns `true` iff the Stage A item carries the `#[blaze::nopanic]` / `#[blaze::no_panic]`
/// attribute bit in its syntactic metadata.
#[inline]
pub const fn requires_no_panic_check(body: AirBodyView<'_>) -> bool {
    (body.metadata.blaze & blaze_flags::NOPANIC) != 0
}

fn map_assert_kind(kind: AssertKind) -> NoPanicAssertKind {
    match kind {
        AssertKind::Overflow(_) | AssertKind::OverflowNeg => NoPanicAssertKind::Overflow,
        AssertKind::Bounds => NoPanicAssertKind::Bounds,
        AssertKind::DivisionByZero => NoPanicAssertKind::DivisionByZero,
        AssertKind::RemainderByZero => NoPanicAssertKind::RemainderByZero,
        AssertKind::ResumedAfterReturn | AssertKind::ResumedAfterPanic => {
            NoPanicAssertKind::ResumedAfterReturnOrPanic
        }
        AssertKind::User => NoPanicAssertKind::User,
    }
}

fn place_has_dynamic_index(body: AirBodyView<'_>, place_id: PlaceId) -> bool {
    let mut cur = Some(place_id);
    while let Some(pid) = cur {
        let Some(p) = body.places.get(pid.index()) else {
            break;
        };
        if matches!(p.projection, Some(Proj::Index(_))) {
            return true;
        }
        cur = p.parent;
    }
    false
}

fn operand_has_dynamic_index(body: AirBodyView<'_>, op: Operand) -> bool {
    match op {
        Operand::Copy(p) | Operand::Move(p) => place_has_dynamic_index(body, p),
        Operand::Const(_) => false,
    }
}

fn ref_name_is_panic(body: AirBodyView<'_>, item: ItemId) -> bool {
    let Some(entry) = body.refs.get(item.index()) else {
        return false;
    };
    let Some(bytes) = body.data.get(entry.name_start as usize..entry.name_end as usize) else {
        return false;
    };
    let Ok(name) = core::str::from_utf8(bytes) else {
        return false;
    };
    name.contains("panic") || name.contains("abort") || name.contains("begin_unwind")
}

fn check_air_callee(
    body: AirBodyView<'_>,
    callee_id: CalleeId,
    policy: &impl AirNoPanicCalleePolicy,
) -> Option<NoPanicReason> {
    let Some(&callee) = body.callees.get(callee_id.index()) else {
        return Some(NoPanicReason::PanicOrUnprovenCall);
    };
    match callee {
        Callee::FnItem { item, .. }
        | Callee::Method { item, .. }
        | Callee::Intrinsic { item, .. } => {
            if ref_name_is_panic(body, item) || !policy.is_item_no_panic(item, body) {
                Some(NoPanicReason::PanicOrUnprovenCall)
            } else {
                None
            }
        }
        Callee::Value(_) | Callee::WitnessMethod { .. } => {
            Some(NoPanicReason::PanicOrUnprovenCall)
        }
    }
}

fn unwind_can_panic(unwind: Unwind) -> bool {
    match unwind {
        Unwind::Cleanup(_) | Unwind::Terminate => true,
        Unwind::Continue | Unwind::Unreachable => false,
    }
}

fn check_air_stmt(
    body: AirBodyView<'_>,
    stmt: StmtKind,
    policy: &impl AirNoPanicCalleePolicy,
) -> Option<NoPanicReason> {
    match stmt {
        StmtKind::Assert { kind, .. } => Some(NoPanicReason::Assert { kind: map_assert_kind(kind) }),
        StmtKind::RefineCheck { .. } => Some(NoPanicReason::RefineCheck),
        StmtKind::Terminate => Some(NoPanicReason::Abort),
        StmtKind::Unreachable => Some(NoPanicReason::Unreachable),
        StmtKind::Resume => Some(NoPanicReason::UnwindResume),
        StmtKind::Assign { dest, value } => {
            if place_has_dynamic_index(body, dest) {
                return Some(NoPanicReason::UncheckedBounds);
            }
            match value {
                AirValue::CheckedBinary { .. } => Some(NoPanicReason::UncheckedOverflow),
                AirValue::Binary { op, lhs, rhs } => {
                    if operand_has_dynamic_index(body, lhs) || operand_has_dynamic_index(body, rhs)
                    {
                        return Some(NoPanicReason::UncheckedBounds);
                    }
                    match op {
                        BinOp::Div | BinOp::Rem => Some(NoPanicReason::UncheckedDivRem),
                        BinOp::Add
                        | BinOp::Sub
                        | BinOp::Mul
                        | BinOp::BitXor
                        | BinOp::BitAnd
                        | BinOp::BitOr
                        | BinOp::Shl
                        | BinOp::Shr
                        | BinOp::Eq
                        | BinOp::Lt
                        | BinOp::Le
                        | BinOp::Ne
                        | BinOp::Ge
                        | BinOp::Gt
                        | BinOp::Cmp
                        | BinOp::Offset => None,
                    }
                }
                AirValue::Use(op)
                | AirValue::Unary { operand: op, .. }
                | AirValue::Cast { operand: op, .. }
                | AirValue::Repeat { operand: op, .. } => {
                    operand_has_dynamic_index(body, op).then_some(NoPanicReason::UncheckedBounds)
                }
                AirValue::RawAddress { place, .. }
                | AirValue::Len(place)
                | AirValue::Discriminant(place) => {
                    place_has_dynamic_index(body, place).then_some(NoPanicReason::UncheckedBounds)
                }
                AirValue::Aggregate { operands, .. } | AirValue::FormatArgs { args: operands, .. } => {
                    body.operands
                        .get(operands.range())
                        .unwrap_or(&[])
                        .iter()
                        .any(|&op| operand_has_dynamic_index(body, op))
                        .then_some(NoPanicReason::UncheckedBounds)
                }
                AirValue::SizeOf(_)
                | AirValue::AlignOf(_)
                | AirValue::ThreadLocalAddr(_)
                | AirValue::OffsetOf { .. } => None,
            }
        }
        StmtKind::LoadPlace { dest, place }
        | StmtKind::MovePlace { dest, place }
        | StmtKind::BorrowPlace { dest, place, .. } => (place_has_dynamic_index(body, dest)
            || place_has_dynamic_index(body, place))
        .then_some(NoPanicReason::UncheckedBounds),
        StmtKind::StorePlace { place, value } => (place_has_dynamic_index(body, place)
            || operand_has_dynamic_index(body, value))
        .then_some(NoPanicReason::UncheckedBounds),
        StmtKind::DropPlace { place, unwind, .. } | StmtKind::DropWith { place, unwind, .. } => {
            if place_has_dynamic_index(body, place) {
                Some(NoPanicReason::UncheckedBounds)
            } else if unwind_can_panic(unwind) {
                Some(NoPanicReason::UnwindResume)
            } else {
                None
            }
        }
        StmtKind::CallPoly { callee, witness_args, using_args, args, dest, unwind, .. } => {
            if unwind_can_panic(unwind) {
                return Some(NoPanicReason::PanicOrUnprovenCall);
            }
            if dest.is_some_and(|p| place_has_dynamic_index(body, p))
                || [witness_args, using_args, args].into_iter().any(|r| {
                    body.operands
                        .get(r.range())
                        .unwrap_or(&[])
                        .iter()
                        .any(|&op| operand_has_dynamic_index(body, op))
                })
            {
                return Some(NoPanicReason::UncheckedBounds);
            }
            check_air_callee(body, callee, policy)
        }
        StmtKind::Intrinsic { callee, args, dest, unwind, .. } => {
            if unwind_can_panic(unwind) {
                return Some(NoPanicReason::PanicOrUnprovenCall);
            }
            if dest.is_some_and(|p| place_has_dynamic_index(body, p))
                || body
                    .operands
                    .get(args.range())
                    .unwrap_or(&[])
                    .iter()
                    .any(|&op| operand_has_dynamic_index(body, op))
            {
                return Some(NoPanicReason::UncheckedBounds);
            }
            check_air_callee(body, callee, policy)
        }
        StmtKind::TailCall { callee, args } => {
            if body
                .operands
                .get(args.range())
                .unwrap_or(&[])
                .iter()
                .any(|&op| operand_has_dynamic_index(body, op))
            {
                return Some(NoPanicReason::UncheckedBounds);
            }
            check_air_callee(body, callee, policy)
        }
        StmtKind::InlineAsm { operands, outputs, unwind, .. } => {
            if unwind_can_panic(unwind) {
                return Some(NoPanicReason::MayUnwindAsm);
            }
            let bad_in = body
                .operands
                .get(operands.range())
                .unwrap_or(&[])
                .iter()
                .any(|&op| operand_has_dynamic_index(body, op));
            let bad_out = body
                .asm_outputs
                .get(outputs.range())
                .unwrap_or(&[])
                .iter()
                .any(|out| out.is_some_and(|p| place_has_dynamic_index(body, p)));
            (bad_in || bad_out).then_some(NoPanicReason::UncheckedBounds)
        }
        StmtKind::MakeClosure { dest, captures, .. } => {
            let bad_cap = body
                .operands
                .get(captures.range())
                .unwrap_or(&[])
                .iter()
                .any(|&op| operand_has_dynamic_index(body, op));
            (bad_cap || place_has_dynamic_index(body, dest))
                .then_some(NoPanicReason::UncheckedBounds)
        }
        StmtKind::SwitchInt { on, .. } | StmtKind::Assume(on) => {
            operand_has_dynamic_index(body, on).then_some(NoPanicReason::UncheckedBounds)
        }
        StmtKind::Suspend { kind, .. } => match kind {
            SuspendKind::Await => None,
            SuspendKind::Do { operand, dest } => (operand_has_dynamic_index(body, operand)
                || place_has_dynamic_index(body, dest))
            .then_some(NoPanicReason::UncheckedBounds),
        },
        StmtKind::SetDiscriminant { place, .. }
        | StmtKind::FakeRead(place)
        | StmtKind::Deinit(place) => {
            place_has_dynamic_index(body, place).then_some(NoPanicReason::UncheckedBounds)
        }
        StmtKind::Nop
        | StmtKind::TwoPhaseActivate(_)
        | StmtKind::StorageLive(_)
        | StmtKind::StorageDead(_)
        | StmtKind::Goto(_)
        | StmtKind::Return
        | StmtKind::Cancelled
        | StmtKind::Defer(_) => None,
    }
}

fn air_stmt_succs(body: AirBodyView<'_>, stmt: StmtKind, mut f: impl FnMut(u32)) {
    match stmt {
        StmtKind::Goto(next) => f(next.0),
        StmtKind::SwitchInt { cases, otherwise, .. } => {
            for case in body.cases.get(cases.range()).unwrap_or(&[]) {
                f(case.target.0);
            }
            f(otherwise.0);
        }
        StmtKind::DropPlace { next, unwind, .. }
        | StmtKind::DropWith { next, unwind, .. }
        | StmtKind::Assert { next, unwind, .. }
        | StmtKind::RefineCheck { next, unwind, .. } => {
            f(next.0);
            match unwind {
                Unwind::Cleanup(b) => f(b.0),
                Unwind::Continue | Unwind::Unreachable | Unwind::Terminate => {}
            }
        }
        StmtKind::CallPoly { next, unwind, .. }
        | StmtKind::Intrinsic { next, unwind, .. }
        | StmtKind::InlineAsm { next, unwind, .. } => {
            if let Some(next) = next {
                f(next.0);
            }
            match unwind {
                Unwind::Cleanup(b) => f(b.0),
                Unwind::Continue | Unwind::Unreachable | Unwind::Terminate => {}
            }
        }
        StmtKind::Suspend { resume, drop, .. } => {
            f(resume.0);
            f(drop.0);
        }
        StmtKind::Nop
        | StmtKind::Assign { .. }
        | StmtKind::BorrowPlace { .. }
        | StmtKind::TwoPhaseActivate(_)
        | StmtKind::LoadPlace { .. }
        | StmtKind::StorePlace { .. }
        | StmtKind::MovePlace { .. }
        | StmtKind::StorageLive(_)
        | StmtKind::StorageDead(_)
        | StmtKind::MakeClosure { .. }
        | StmtKind::Return
        | StmtKind::Resume
        | StmtKind::Unreachable
        | StmtKind::Assume(_)
        | StmtKind::SetDiscriminant { .. }
        | StmtKind::Cancelled
        | StmtKind::Terminate
        | StmtKind::FakeRead(_)
        | StmtKind::Deinit(_)
        | StmtKind::Defer(_)
        | StmtKind::TailCall { .. } => {}
    }
}

/// Verifies that every reachable block and statement in a Stage A [`AirBodyView`] is
/// statically panic-free.
pub fn verify_no_panic_air(
    body: AirBodyView<'_>,
    policy: &impl AirNoPanicCalleePolicy,
) -> Result<NoPanicProof, NoPanicViolation>
using alloc: Alloc<'_> {
    let num_blocks = body.blocks.len();
    if num_blocks == 0 {
        return Ok(NoPanicProof { reachable_blocks: 0, instructions_checked: 0 });
    }

    let mut visited = guard_vec(Vec::from_elem(false, num_blocks), alloc);
    let mut parent = guard_vec(Vec::from_elem(NONE_U32, num_blocks), alloc);
    let mut queue = guard_vec(Vec::with_capacity(num_blocks), alloc);

    visited[0] = true;
    queue.push(0u32);
    let mut q_head = 0usize;
    let mut reachable_blocks = 0u32;
    let mut instructions_checked = 0u32;

    while q_head < queue.len() {
        let b = queue[q_head];
        q_head += 1;
        reachable_blocks = reachable_blocks.saturating_add(1);

        let block_decl = body.blocks[b as usize];
        let range = block_decl.stmts.range();
        let first_inst = range.start as u32;

        match block_decl.kind {
            AirBlockKind::Terminate => {
                return Err(NoPanicViolation {
                    block: b,
                    inst: first_inst,
                    reason: NoPanicReason::Abort,
                    block_path: reconstruct_block_path(&parent, b),
                });
            }
            AirBlockKind::Cleanup => {
                return Err(NoPanicViolation {
                    block: b,
                    inst: first_inst,
                    reason: NoPanicReason::UnwindResume,
                    block_path: reconstruct_block_path(&parent, b),
                });
            }
            AirBlockKind::Normal | AirBlockKind::Catch => {}
        }

        for stmt_idx in range.clone() {
            let Some(stmt) = body.statements.get(stmt_idx) else {
                continue;
            };
            instructions_checked = instructions_checked.saturating_add(1);
            if let Some(reason) = check_air_stmt(body, stmt.kind, policy) {
                return Err(NoPanicViolation {
                    block: b,
                    inst: stmt_idx as u32,
                    reason,
                    block_path: reconstruct_block_path(&parent, b),
                });
            }
        }

        if let Some(last) = range.end.checked_sub(1) {
            if let Some(stmt) = body.statements.get(last) {
                air_stmt_succs(body, stmt.kind, |succ| {
                    let si = succ as usize;
                    if si < num_blocks && !visited[si] {
                        visited[si] = true;
                        parent[si] = b;
                        queue.push(succ);
                    }
                });
            }
        }
    }

    Ok(NoPanicProof { reachable_blocks, instructions_checked })
}

#[cfg(test)]
mod tests {
    use blaze_lir::builder::{Builder, MemAttrs, Param, Variadic};
    use blaze_lir::func::{BlockKind, Conv};
    use blaze_lir::{Flags, IntCond, Op, Ty};
    use blaze_own::testing::heap;
    use blaze_own::{DropWith, LinearGuard};

    use super::*;
    use crate::opt::egraph_bce::{EgraphBceFuel, optimize_egraph_and_bce};
    use crate::tys::{
        AirBody, AirBodyBuilder, BlockDecl, Local, LocalDecl, LocalKind, Place, PortableTy,
        PortableTys, Range, Span, Statement,
    };

    #[test]
    fn lir_clean_arithmetic_loop_is_proven_no_panic() {
        let alloc = heap().alloc();
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let header = b.create_block(BlockKind::Normal);
        let body = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let n = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        b.jump((header, &[zero, zero]));

        b.begin(header);
        let iv = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let cond = b.icmp(IntCond::Ult, iv, n);
        b.br(Flags::NONE, cond, (body, &[]), (exit, &[acc]));

        b.begin(body);
        let next_acc = b.binary(Op::Add, Flags::NONE, acc, iv);
        let one = b.iconst(Ty::I64, 1);
        let next_iv = b.binary(Op::Add, Flags::NONE, iv, one);
        b.jump((header, &[next_iv, next_acc]));

        b.begin(exit);
        let result = b.param(Ty::I64);
        b.ret(&[result]);

        let func = b.finish_verified().expect("valid loop LIR").into_func();
        with alloc = alloc {
            let proof = verify_no_panic_lir(func.view(), &StrictNoPanicPolicy)
                .expect("clean arithmetic loop must pass no_panic");
            assert_eq!(proof.reachable_blocks(), 4);
            assert!(proof.instructions_checked() >= 10);
        }
    }

    #[test]
    fn lir_catches_reachable_trap_with_exact_shortest_block_path() {
        let alloc = heap().alloc();
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal); // 0
        let check_hi = b.create_block(BlockKind::Normal); // 1
        let ok = b.create_block(BlockKind::Normal); // 2
        let trap_bb = b.create_block(BlockKind::Cold); // 3

        b.begin(entry);
        let x = b.param(Ty::I64);
        let len = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let non_neg = b.icmp(IntCond::Sge, x, zero);
        b.br(Flags::NONE, non_neg, (check_hi, &[]), (ok, &[]));

        b.begin(check_hi);
        let in_bounds = b.icmp(IntCond::Ult, x, len);
        b.br(Flags::NONE, in_bounds, (ok, &[]), (trap_bb, &[]));

        b.begin(ok);
        b.ret(&[x]);

        b.begin(trap_bb);
        b.trap(42);

        let func = b.finish_verified().expect("valid LIR").into_func();
        with alloc = alloc {
            let err = verify_no_panic_lir(func.view(), &StrictNoPanicPolicy)
                .expect_err("reachable trap must fail no_panic");
            let err = LinearGuard::new(err, |e: NoPanicViolation| e.drop_with(alloc));
            assert_eq!(err.block, 3);
            assert_eq!(err.reason, NoPanicReason::Trap { code: 42 });
            assert_eq!(err.block_path.as_slice(), &[0, 1, 3]);
        }
    }

    #[test]
    fn lir_catches_unchecked_div_and_accepts_proven_nonzero_div() {
        let alloc = heap().alloc();

        // 1. Unchecked Udiv fails no_panic.
        {
            let mut b = Builder::new_in(64, alloc);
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
            let d = b.param(Ty::I64);
            let q = b.binary(Op::Udiv, Flags::NONE, a, d);
            b.ret(&[q]);
            let func = b.finish_verified().expect("valid LIR").into_func();
            with alloc = alloc {
                let err = verify_no_panic_lir(func.view(), &StrictNoPanicPolicy)
                    .expect_err("unchecked Udiv can trap on 0");
                let err = LinearGuard::new(err, |e: NoPanicViolation| e.drop_with(alloc));
                assert_eq!(err.reason, NoPanicReason::UncheckedDivRem);
                assert_eq!(err.block_path.as_slice(), &[0]);
            }
        }

        // 2. Udiv with NONZERO proof passes no_panic.
        {
            let mut b = Builder::new_in(64, alloc);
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
            let d = b.param(Ty::I64);
            let one = b.iconst(Ty::I64, 1);
            let nonzero_d = b.binary(Op::Or, Flags::NONE, d, one);
            let q = b.binary(Op::Udiv, Flags::NONZERO, a, nonzero_d);
            b.ret(&[q]);
            let func = b.finish_verified().expect("valid LIR").into_func();
            with alloc = alloc {
                let proof = verify_no_panic_lir(func.view(), &StrictNoPanicPolicy)
                    .expect("proven nonzero Udiv must pass no_panic");
                assert_eq!(proof.reachable_blocks(), 1);
            }
        }
    }

    #[test]
    fn e2e_bce_elimination_turns_failing_bounds_trap_into_no_panic_proof() {
        let alloc = heap().alloc();
        // `idx = x & 7; if idx < 8 { load ptr[idx] } else { trap(7) }`
        let mut b = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let ok_bb = b.create_block(BlockKind::Normal);
        let trap_bb = b.create_block(BlockKind::Cold);

        b.begin(entry);
        let ptr = b.param(Ty::PTR);
        let x = b.param(Ty::I64);
        let mask = b.iconst(Ty::I64, 7);
        let idx = b.binary(Op::And, Flags::NONE, x, mask);
        let len = b.iconst(Ty::I64, 8);
        let in_bounds = b.icmp(IntCond::Ult, idx, len);
        b.br(Flags::NONE, in_bounds, (ok_bb, &[]), (trap_bb, &[]));

        b.begin(trap_bb);
        b.trap(7);

        b.begin(ok_bb);
        let eight = b.iconst(Ty::I64, 8);
        let off = b.binary(Op::Mul, Flags::NONE, idx, eight);
        let elem_ptr = b.ptr_add(Flags::NONE, ptr, off);
        let val = b.load(Ty::I64, Flags::NONE, elem_ptr, 0, MemAttrs::aligned(3));
        b.ret(&[val]);

        let func = b.finish_verified().expect("valid BCE fixture").into_func();

        // Before BCE: trap block is statically reachable -> fails `no_panic`.
        with alloc = alloc {
            let err = verify_no_panic_lir(func.view(), &StrictNoPanicPolicy)
                .expect_err("unoptimized bounds check trap must fail no_panic");
            let err = LinearGuard::new(err, |e: NoPanicViolation| e.drop_with(alloc));
            assert_eq!(err.reason, NoPanicReason::Trap { code: 7 });
            // `trap_bb` is laid out immediately after `entry` (block 1).
            assert_eq!(err.block, 1);
            assert_eq!(err.block_path.as_slice(), &[0, 1]);
        }

        // After `egraph_bce`: known-bits proves `x & 7 < 8`, detaching `trap_bb` -> passes `no_panic`!
        let opt = optimize_egraph_and_bce(func.view(), EgraphBceFuel::default(), alloc)
            .expect("BCE pass succeeds");
        assert!(opt.stats.bce_checks_eliminated >= 1);
        with alloc = alloc {
            let proof = verify_no_panic_lir(opt.func.view(), &StrictNoPanicPolicy)
                .expect("after BCE detaches trap, function is proven no_panic");
            assert!(proof.reachable_blocks() >= 1);
        }
    }

    #[test]
    fn air_stage_a_detects_nopanic_flag_and_catches_reachable_assert_with_path() {
        let alloc = heap().alloc();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let bool_ty = types.push(PortableTy::Bool);
            let unit_ty = types.push(PortableTy::Unit);
            let mut builder = AirBodyBuilder::new(types);
            builder.metadata.blaze = blaze_flags::NOPANIC;
            builder.locals.push(LocalDecl {
                ty: unit_ty,
                kind: LocalKind::Return,
                mutable: true,
                drop_context: None,
                region_alloc: false,
            });
            builder.locals.push(LocalDecl {
                ty: bool_ty,
                kind: LocalKind::Param(0),
                mutable: false,
                drop_context: None,
                region_alloc: false,
            });
            builder.places.push(Place {
                local: Local(0),
                parent: None,
                projection: None,
                ty: unit_ty,
            });
            builder.places.push(Place {
                local: Local(1),
                parent: None,
                projection: None,
                ty: bool_ty,
            });
            // Block 0: Goto(1)
            builder.statements.push(Statement {
                kind: StmtKind::Goto(crate::tys::Block(1)),
                span: Span::default(),
            });
            // Block 1: Assert(Bounds) -> next 2
            builder.statements.push(Statement {
                kind: StmtKind::Assert {
                    cond: Operand::Copy(PlaceId(1)),
                    expected: true,
                    kind: AssertKind::Bounds,
                    msg: Range::EMPTY,
                    next: crate::tys::Block(2),
                    unwind: Unwind::Continue,
                },
                span: Span::default(),
            });
            // Block 2: Return
            builder.statements.push(Statement { kind: StmtKind::Return, span: Span::default() });
            builder.blocks.push(BlockDecl {
                stmts: Range { start: 0, end: 1 },
                kind: AirBlockKind::Normal,
            });
            builder.blocks.push(BlockDecl {
                stmts: Range { start: 1, end: 2 },
                kind: AirBlockKind::Normal,
            });
            builder.blocks.push(BlockDecl {
                stmts: Range { start: 2, end: 3 },
                kind: AirBlockKind::Normal,
            });

            let body = LinearGuard::new(builder.finish(), |b: AirBody| b.drop_with(alloc));
            let verified = body.verify().expect("valid Stage A body");
            assert!(requires_no_panic_check(verified.view()));
            let err = verify_no_panic_air(verified.view(), &StrictAirNoPanicPolicy)
                .expect_err("reachable Bounds assert must fail no_panic");
            let err = LinearGuard::new(err, |e: NoPanicViolation| e.drop_with(alloc));
            assert_eq!(err.block, 1);
            assert_eq!(err.inst, 1);
            assert_eq!(err.reason, NoPanicReason::Assert { kind: NoPanicAssertKind::Bounds });
            assert_eq!(err.block_path.as_slice(), &[0, 1]);
        }
    }
}
