//! Scalar replacement before escape (backend-next.md, D100 point 1): a stack slot
//! whose address is only loaded from and stored to, at offsets known from the text, becomes one
//! value per field it is accessed as, so the Fast tier keeps an `Option`, a range or an
//! iterator's state in registers once the trivial inliner has spliced its methods in.
//!
//! # What is replaced
//!
//! A slot is replaced when every use of every pointer into it is
//!
//! - the address of a `load` without flags whose result is a scalar,
//! - the address of a `store` without flags whose stored value is a scalar, or
//! - the base of a `ptr_add` by an `iconst`, whose result is used only so in turn,
//!
//! every use is in a block reached from the entry, the accesses lie within the slot, and two
//! accesses either name the same bytes with the same type (one field) or bytes apart after
//! splitting private overlapping accesses at their byte boundaries. An
//! escaping use keeps memory from its block forward. For independent scalar fields initialized
//! on every exit from the remaining region, edge blocks materialize the reaching definitions.
//! A field live into a block that only an unwind, return,
//! label or suspend edge reaches would need a parameter such an edge cannot carry: its slot
//! stays too.
//!
//! # How
//!
//! Cytron's construction on block parameters, pruned by liveness: one walk over the blocks in
//! reverse postorder finds the slots, their accesses and the fields; each field's parameters go
//! at the iterated dominance frontier of the blocks that store it (or `slot_live`/`slot_dead`
//! it), where it is live; one walk down the dominator tree gives every load the value that
//! reaches it and every edge its new arguments; one walk in layout order writes the output, its
//! values renumbered and every operand fixed up at the end (a use may come before its value in
//! layout order). A field read before anything wrote it (bytes uninitialised, or after
//! `slot_live`/`slot_dead`) is undefined behaviour in the input; the output reads `iconst 0` for
//! an integer field there and `uninit` for any other, both refinements.
//!
//! Owed: a replaced named local's debug row (its `variables` row goes with its slot, as the
//! coroutine pass drops an unkept slot's).

use core::{alloc::Allocator, convert::Infallible};

use blaze_own::{Alloc, cap::Vec};
use crate::GuardedVec;

use super::{SimplifyError, at_u16, at_u32, set_at, to_idx, to_u32};
use crate::{
    Block, Flags, Func, Op, Ty, View,
    cfg::CfgAnalysis,
    func::NONE,
    op::{Field, Layout, Word, WalkError, walk},
    verify,
};

/// A planted bug, for the simulation's control. Only test builds act on one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Plant {
    None,
    /// A store to a field that already holds a stored value is not seen: later loads read
    /// the earlier, stale value.
    KeepStaleStore,
}

/// Replaces eligible scalar accesses before escape by values, every buffer in
/// `alloc`. `view` must be verified (`crate::verify`): the stage's inliner hands on a verified
/// function, and the pass relies on its dominance. The output is verified in debug builds.
pub fn scalar_replace<A: Allocator + Copy>(view: View<'_>, alloc: A) -> Result<Func<A>, SimplifyError> {
    scalar_replace_planted(view, Plant::None, alloc)
}

/// [`scalar_replace`] with a planted bug, which only test builds act on.
pub fn scalar_replace_planted<A: Allocator + Copy>(
    view: View<'_>,
    plant: Plant,
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    verify::verify_in(view, alloc).map_err(SimplifyError::Verify)?;
    // Reaching definitions span entire dominance subtrees, and pointer-phi
    // promotion can move a read onto predecessor edges. Neither models an
    // ordering cut, even for a barrier without a slot operand. A suspend
    // also refreshes entry parameters: forwarding a stored parameter into
    // the resume block would read the next poll's value. Wait for splitting.
    if view.slots.is_empty() || (0..view.len()).any(|at| {
        use crate::flags::FlagClass;
        view.op(at) == Op::Suspend
            // Splitting a frozen load or moving it through an edge can turn
            // unspecified bytes into ordinary operands before the freeze.
            || (view.op(at) == Op::Freeze && super::dce::frozen_load(&view, at).is_some())
            || matches!(view.op(at).info().flags, FlagClass::Atomic | FlagClass::Cmpxchg | FlagClass::Fence)
            || view.flags(at).contains(Flags::VOLATILE)
    }) {
        return Ok(view.to_func_in(alloc));
    }
    let promoted = promote_slot_addr_phis(view, alloc)?;
    let work_view = match promoted.as_ref() {
        Some(func) => func.view(),
        None => view,
    };
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let cfg = Cfg::of(&work_view, &alloc, wave_alloc)?;
    let scanned = scan(work_view, &cfg, wave_alloc)?;
    let split = split_accesses(&scanned, &cfg, alloc, wave_alloc)?;
    // Splitting leaves the block graph intact. Only the instruction indices change.
    let scanned = match split.as_ref() {
        Some(func) => scan(func.view(), &cfg, wave_alloc)?,
        None => scanned,
    };
    let work_view = scanned.view;
    let mut found = find(scanned, &cfg, wave_alloc)?;
    if found.kept.iter().all(|&k| k) {
        if cfg!(debug_assertions) {
            verify::verify_in(work_view, alloc).map_err(SimplifyError::Verify)?;
        }
        return Ok(match split.or(promoted) {
            Some(func) => func,
            None => view.to_func_in(alloc),
        });
    }
    let phis = place(&work_view, &cfg, &mut found, wave_alloc)?;
    if found.kept.iter().all(|&k| k) {
        if cfg!(debug_assertions) {
            verify::verify_in(work_view, alloc).map_err(SimplifyError::Verify)?;
        }
        return Ok(match split.or(promoted) {
            Some(func) => func,
            None => view.to_func_in(alloc),
        });
    }
    // Input values and new parameters share one numbering while the output is written.
    if work_view.len().saturating_add(phis.field.len()) >= to_idx(NONE) {
        return Err(SimplifyError::Refused { inst: 0, what: "more values than LIR numbers" });
    }
    let renamed = rename(&work_view, &cfg, &found, &phis, plant, wave_alloc)?;
    emit(&work_view, &found, &phis, &renamed, alloc)
}

fn layout_error(inst: usize) -> SimplifyError {
    SimplifyError::Refused { inst, what: "operands that do not fit their layout" }
}

/// Calls `f(k, value)` with the `k`-th value operand of instruction `at`, in layout order
/// (a target's arguments and a list's values included).
fn each_value(view: &View<'_>, at: usize, mut f: impl FnMut(usize, u32)) -> Result<(), SimplifyError> {
    match view.op(at).info().layout {
        Layout::None => Ok(()),
        Layout::Data(Field::Value) => {
            f(0, view.data.get(at).copied().ok_or_else(|| layout_error(at))?);
            Ok(())
        }
        Layout::Data(
            Field::Block | Field::Imm | Field::Offset | Field::IntCond | Field::FloatCond
            | Field::Rmw | Field::Ref | Field::Sig | Field::Slot | Field::Intrinsic | Field::Asm
            | Field::Target | Field::Values | Field::Blocks | Field::Mask | Field::Const | Field::Cases,
        ) => Ok(()),
        Layout::Extra(fields) => {
            let words = view.extra.get(to_idx(view.data.get(at).copied().ok_or_else(|| layout_error(at))?)..).ok_or_else(|| layout_error(at))?;
            let mut k = 0;
            let mut visit = |word: Word| -> Result<(), Infallible> {
                if let Word::Value(value) = word {
                    f(k, value);
                    k += 1;
                }
                Ok(())
            };
            let ty = Ty(view.tys.get(at).copied().ok_or_else(|| layout_error(at))?);
            match walk(words, fields, ty, view.tys, &mut visit) {
                Ok(_) => Ok(()),
                Err(WalkError::Short | WalkError::NoScrutinee) => Err(layout_error(at)),
                Err(WalkError::Visit(error)) => match error {},
            }
        }
    }
}

/// Calls `f(to, plain)` with every edge from the terminator `at`, in operand order: `plain`
/// when the edge is a target that carries arguments (`jump`, `br`, `switch`), not when it is
/// an `invoke`'s return or unwind edge, an `asm_br`'s label or a `suspend`'s.
fn each_edge(view: &View<'_>, at: usize, mut f: impl FnMut(u32, bool) -> Result<(), SimplifyError>) -> Result<(), SimplifyError> {
    let op = view.op(at);
    let plain = matches!(op, Op::Jump | Op::Br | Op::Switch);
    let Layout::Extra(fields) = op.info().layout else { return Ok(()) };
    let words = view.extra.get(to_idx(view.data.get(at).copied().ok_or_else(|| layout_error(at))?)..).ok_or_else(|| layout_error(at))?;
    let mut visit = |word: Word| -> Result<(), SimplifyError> {
        if let Word::Block(block) = word {
            f(block, plain)?;
        }
        Ok(())
    };
    let ty = Ty(view.tys.get(at).copied().ok_or_else(|| layout_error(at))?);
    match walk(words, fields, ty, view.tys, &mut visit) {
        Ok(_) => Ok(()),
        Err(WalkError::Short | WalkError::NoScrutinee) => Err(layout_error(at)),
        Err(WalkError::Visit(error)) => Err(error),
    }
}

/// Resolve structural roots independently of constant offsets. Unreachable
/// blocks can use pointers in arbitrary order or contain cycles. Mark a path
/// before following it so a cycle resolves to NONE, then compress the path.
fn pointer_roots<'a>(view: &View<'_>, wave_alloc: Alloc<'a>) -> GuardedVec<'a, u32> {
    let mut roots = super::scratch_filled(view.len(), NONE, wave_alloc);
    let mut seen = super::scratch_filled(view.len(), false, wave_alloc);
    let mut path = super::scratch_vec(0, wave_alloc);
    for start in 0..view.len() {
        let mut at = start;
        while !at_bool(&seen, at) && at < view.len() {
            set_at(&mut seen, at, true);
            if view.op(at) == Op::SlotAddr {
                set_at(&mut roots, at, at_u32(view.data, at));
                break;
            }
            if view.op(at) != Op::PtrAdd {
                break;
            }
            path.push(at);
            at = to_idx(view.operands(at).value().0);
        }
        let root = at_none(&roots, at);
        while let Some(index) = path.pop() {
            set_at(&mut roots, index, root);
        }
    }
    roots
}

/// `value`'s constant, sign-extended from its width, if it is an integer constant.
fn constant(view: &View<'_>, value: u32) -> Option<i128> {
    let bits = super::dce::constant_of(view, value)?;
    let width = Ty(*view.tys.get(to_idx(value))?).bits(view.head.ptr_bits);
    let shift = 128 - width;
    Some(i128::from_ne_bytes((bits << shift).to_ne_bytes()) >> shift)
}

/// The bytes a scalar or fixed-width vector of `ty` takes.
fn bytes(ty: Ty, ptr_bits: u32) -> i128 {
    i128::from(crate::arith::ceil_div_u32(ty.bits(ptr_bits), 8))
}

/// True for fixed-width native 128-bit SIMD vectors (`<16 x i8>`, `<8 x i16>`, `<4 x i32>`,
/// `<2 x i64>`, `<4 x f32>`, `<2 x f64>`) that AArch64/x86-64 lower directly in vector registers.
#[inline]
const fn is_native_vec128(ty: Ty) -> bool {
    matches!(ty.form(), crate::ty::Form::Vector)
        && ty.bits(64) == 128
        && !matches!(ty.elem(), crate::Scalar::F16 | crate::Scalar::F128 | crate::Scalar::Ptr | crate::Scalar::I1)
}

/// True for types SROA can promote from stack slots into SSA values and block parameters.
#[inline]
const fn is_sroa_ty(ty: Ty) -> bool {
    ty.is_scalar() || is_native_vec128(ty)
}

/// True for SROA field types that can be synthesized from an all-zero `memset`.
#[inline]
const fn is_zeroable_ty(ty: Ty) -> bool {
    (ty.is_scalar() && (ty.is_int() || ty.is_ptr() || ty.is_float())) || is_native_vec128(ty)
}

/// Fields are sorted by (slot, offset). Before validation they may overlap,
/// so search back by the widest promotable scalar or native vector. Only
/// this small left margin needs an additional end-offset check.
fn candidates_in(
    fields: &[(u32, i128, u16)],
    slot: u32,
    start: i128,
    end: i128,
    ptr_bits: u32,
) -> &[(u32, i128, u16)] {
    let width = i128::from(crate::arith::ceil_div_u32(ptr_bits.max(128), 8));
    let lo = fields.partition_point(|f| (f.0, f.1) <= (slot, start - width));
    let hi = fields.partition_point(|f| (f.0, f.1) < (slot, end));
    fields.get(lo..hi).unwrap_or_default()
}

/// After overlap validation only the field just before a boundary can
/// straddle it. Check both boundaries without walking the entire copy.
fn cuts_field(fields: &[(u32, i128, u16)], slot: u32, at: i128, ptr_bits: u32) -> bool {
    let hi = fields.partition_point(|f| (f.0, f.1) < (slot, at));
    hi.checked_sub(1).and_then(|i| fields.get(i)).is_some_and(|&(s, offset, ty)| {
        s == slot && offset + bytes(Ty(ty), ptr_bits) > at
    })
}

/// Zero sets must cover whole fields and exclude opaque handle values.
fn index_nonzeroable(fields: &[(u32, i128, u16)], index: &mut GuardedVec<'_, (u32, i128)>) {
    index.clear();
    for &(slot, offset, ty) in fields {
        if !is_zeroable_ty(Ty(ty)) {
            index.push((slot, offset));
        }
    }
}

fn invalid_zero_set(
    fields: &[(u32, i128, u16)],
    nonzeroable: &[(u32, i128)],
    slot: u32,
    start: i128,
    end: i128,
    ptr_bits: u32,
) -> bool {
    let lo = nonzeroable.partition_point(|&key| key < (slot, start));
    cuts_field(fields, slot, start, ptr_bits)
        || cuts_field(fields, slot, end, ptr_bits)
        || nonzeroable.get(lo).is_some_and(|&key| key < (slot, end))
}

/// The function's block graph: edges both ways, reverse postorder, dominators and the
/// dominator tree's children.
struct Cfg<'a, A: Allocator> {
    inner: CfgAnalysis<A>,
    /// Per block, whether every edge into it carries arguments.
    plain_only: GuardedVec<'a, bool>,
    /// Per block, whether an unreachable block has an edge into it.
    has_unreachable_pred: GuardedVec<'a, bool>,
}

impl<'a, A: Allocator + Copy> Cfg<'a, A> {
    fn of(view: &View<'_>, alloc: &A, wave_alloc: Alloc<'a>) -> Result<Cfg<'a, A>, SimplifyError> {
        let blocks = view.blocks();
        let inner = CfgAnalysis::build(view, *alloc);
        if !inner.dom_settled {
            return Err(SimplifyError::Refused { inst: 0, what: "a block graph whose dominators did not settle" });
        }
        let mut plain_only = super::scratch_filled(blocks, true, wave_alloc);
        let mut has_unreachable_pred = super::scratch_filled(blocks, false, wave_alloc);
        for b in 0..blocks {
            let b_u32 = to_u32(b);
            let b_reach = inner.is_reachable(b_u32);
            each_edge(view, view.terminator(Block(b_u32)), |to, plain| {
                let to_idx_v = to_idx(to);
                if !plain {
                    set_at(&mut plain_only, to_idx_v, false);
                }
                if !b_reach {
                    set_at(&mut has_unreachable_pred, to_idx_v, true);
                }
                Ok(())
            })?;
        }
        Ok(Cfg { inner, plain_only, has_unreachable_pred })
    }

    #[inline]
    fn reachable(&self, b: u32) -> bool {
        self.inner.is_reachable(b)
    }

    #[inline]
    fn preds_of(&self, b: u32) -> &[u32] {
        self.inner.preds(b)
    }
}

#[inline]
fn at_none(s: &[u32], i: usize) -> u32 {
    s.get(i).copied().unwrap_or(NONE)
}

#[inline]
fn at_u8(s: &[u8], i: usize) -> u8 {
    s.get(i).copied().unwrap_or(0)
}

#[inline]
fn at_bool(s: &[bool], i: usize) -> bool {
    s.get(i).copied().unwrap_or(false)
}

/// The pointer-sized scalar integer type (`Ty::I64` on 64-bit, `Ty::I32` on 32-bit).
#[inline]
fn ptr_int_ty(ptr_bits: u32) -> Option<Ty> {
    Ty::int(ptr_bits)
}

// Other workgroup invocations can observe stores and change the value between loads.
fn is_shared_slot(slot: &crate::func::SlotRec) -> bool {
    crate::func::SlotKind::from_byte(slot.kind) == Some(crate::func::SlotKind::WorkgroupShared)
}

const MAX_SLOT_PHI_ROUNDS: usize = 4;
const MAX_SLOT_PHI_FIELDS: usize = 8;

/// Metadata for one promoted read-only `SlotAddr` block parameter in a round.
#[derive(Clone, Copy, Debug)]
struct PlanMeta {
    /// Index of the removed `ptr_phi` parameter within its block's parameter list.
    param_idx: usize,
    /// Instruction index of the removed `ptr_phi` parameter.
    param_inst: u32,
    /// First field index in `plan_fields`.
    field_start: u32,
    /// Number of fields in `plan_fields`.
    field_len: u32,
}

/// Calls `f(target_block, args_extra_start, args_len)` for every plain target
/// (`Jump`, `Br`, `Switch`) of terminator `at`, in exact operand order.
fn each_plain_target(
    view: &View<'_>,
    at: usize,
    mut f: impl FnMut(u32, usize, usize),
) -> Result<(), SimplifyError> {
    let op = view.op(at);
    if !matches!(op, Op::Jump | Op::Br | Op::Switch) {
        return Ok(());
    }
    let mut cursor = to_idx(at_u32(view.data, at));
    let take_target = |cursor: &mut usize, f: &mut dyn FnMut(u32, usize, usize)| -> Result<(), SimplifyError> {
        let block = view.extra.get(*cursor).copied().ok_or_else(|| layout_error(at))?;
        let count = to_idx(view.extra.get(*cursor + 1).copied().ok_or_else(|| layout_error(at))?);
        let args_start = *cursor + 2;
        let args_end = args_start.checked_add(count).ok_or_else(|| layout_error(at))?;
        if args_end > view.extra.len() {
            return Err(layout_error(at));
        }
        f(block, args_start, count);
        *cursor = args_end;
        Ok(())
    };
    if op == Op::Jump {
        take_target(&mut cursor, &mut f)?;
    } else if op == Op::Br {
        cursor += 1;
        take_target(&mut cursor, &mut f)?;
        take_target(&mut cursor, &mut f)?;
    } else if op == Op::Switch {
        let scrutinee = view.extra.get(cursor).copied().ok_or_else(|| layout_error(at))?;
        let width = to_idx(Ty(at_u16(view.tys, to_idx(scrutinee))).const_words());
        cursor += 1;
        take_target(&mut cursor, &mut f)?;
        let ncases = to_idx(view.extra.get(cursor).copied().ok_or_else(|| layout_error(at))?);
        cursor += 1;
        for _ in 0..ncases {
            cursor = cursor.checked_add(width).ok_or_else(|| layout_error(at))?;
            take_target(&mut cursor, &mut f)?;
        }
    }
    Ok(())
}

/// One use edge in the flat CSR def-use adjacency table built once per phi-promotion round.
#[derive(Clone, Copy, Debug)]
struct UseEdge {
    user: u32,
    op_k: u32,
}

/// One reachable incoming plain edge's argument slice in `view.extra`.
#[derive(Clone, Copy, Debug)]
struct PlainInEdge {
    args_start: u32,
    args_len: u32,
}

/// Which `(target_block, param_idx)` plain block-argument positions receive a pointer to a slot
/// across all reachable `Jump`/`Br`/`Switch` terminators in the round.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SlotPlainTarget {
    None,
    Single { to: u32, param_idx: u32 },
    Multi,
}

/// A stack address may be removed only in these operand positions. Both
/// the phi pre-pass and the main walk must reject volatile and unknown uses.
enum SlotOperand {
    Offset,
    Load,
    Store,
    Copy,
    Set,
    Escape,
}

fn slot_operand(op: Op, k: usize, non_volatile: bool) -> SlotOperand {
    match op {
        Op::PtrAdd if k == 0 => SlotOperand::Offset,
        Op::Load if k == 0 && non_volatile => SlotOperand::Load,
        Op::Store if k == 1 && non_volatile => SlotOperand::Store,
        Op::Memcpy | Op::Memmove if k <= 1 && non_volatile => SlotOperand::Copy,
        Op::Memset if k == 0 && non_volatile => SlotOperand::Set,
        Op::PtrAdd | Op::Load | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::PtrWithAddr
        | Op::Extract | Op::Swizzle | Op::Freeze | Op::Bitcast | Op::AddrSpaceCast | Op::Splat | Op::Select
        | Op::Insert | Op::Shuffle | Op::MaskedLoad | Op::Gather | Op::Jump | Op::Br | Op::Switch | Op::Param
        | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null | Op::Uninit
        | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv | Op::Urem | Op::Srem | Op::And | Op::Or
        | Op::Xor | Op::Not | Op::Shl | Op::Lshr | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi
        | Op::UaddSat | Op::SaddSat | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax
        | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow | Op::UmulOverflow
        | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap | Op::Bitrev | Op::Icmp | Op::Fcmp
        | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc | Op::FptoUi | Op::FptoSi | Op::UitoFp
        | Op::SitoFp | Op::Fadd | Op::Fsub | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum
        | Op::Fminimum | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil
        | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Assume | Op::PtrAddr | Op::Expose
        | Op::FromExposed | Op::FuncAddr | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::SlotLive
        | Op::SlotDead | Op::Memcmp | Op::AtomicLoad | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence
        | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin
        | Op::ReduceUmax | Op::ReduceSmin | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin
        | Op::ReduceFmax | Op::Bitmask | Op::MaskedStore | Op::Scatter | Op::Call | Op::CallIndirect
        | Op::TargetIntrinsic | Op::Asm | Op::Project | Op::FrameAddress | Op::ReturnAddress | Op::StackPointer
        | Op::Return | Op::Unreachable | Op::Trap | Op::Resume | Op::Invoke | Op::InvokeIndirect | Op::TailCall
        | Op::TailCallIndirect | Op::AsmBr | Op::Suspend | Op::Cancelled | Op::GpuBarrier | Op::SubgroupOp
        | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample | Op::RayQuery | Op::DynAlloca
        | Op::StackSave | Op::StackRestore => SlotOperand::Escape,
    }
}

/// One reachable non-plain-terminator use of a value derived from a stack slot.
#[derive(Clone, Copy, Debug)]
struct SlotUse {
    inst: u32,
    block: u32,
    op_k: u32,
    val: u32,
}

/// Iterative pre-pass (up to [`MAX_SLOT_PHI_ROUNDS`]) that promotes read-only `Ty::PTR` block
/// parameters receiving `SlotAddr` / constant-`PtrAdd(SlotAddr)` arguments into direct scalar
/// field parameters loaded at each predecessor edge, unblocking SROA on the incoming slots.
fn promote_slot_addr_phis<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<Option<Func<A>>, SimplifyError> {
    let mut current: Option<Func<A>> = None;
    for _ in 0..MAX_SLOT_PHI_ROUNDS {
        let cur_view = match current.as_ref() {
            Some(func) => func.view(),
            None => view,
        };
        let Some(next) = promote_slot_addr_phis_round(&cur_view, alloc)? else {
            break;
        };
        current = Some(next);
    }
    Ok(current)
}

fn promote_slot_addr_phis_round<A: Allocator + Copy>(
    view: &View<'_>,
    alloc: A,
) -> Result<Option<Func<A>>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let blocks = view.blocks();
    let n = view.len();
    let nslots = view.slots.len();
    if blocks <= 1 || nslots == 0 {
        return Ok(None);
    }
    let mut any_ptr_param = false;
    for b in 1..blocks {
        let params = view.params(Block(to_u32(b)));
        for at in params.start..params.end {
            if Ty(at_u16(view.tys, at)) == Ty::PTR {
                any_ptr_param = true;
                break;
            }
        }
        if any_ptr_param {
            break;
        }
    }
    if !any_ptr_param {
        return Ok(None);
    }

    let ptr_bits = view.head.ptr_bits;
    let ptr_int = ptr_int_ty(ptr_bits);
    let cfg = Cfg::of(view, &alloc, wave_alloc)?;

    // Track `(slot, offset)` for every `SlotAddr` and constant-offset `PtrAdd` in RPO.
    let mut ptr_slot = super::scratch_filled(n, NONE, wave_alloc);
    let mut ptr_off = super::scratch_filled(n, 0i128, wave_alloc);
    for &b in cfg.inner.rpo.iter() {
        for at in view.block(Block(b)) {
            if view.op(at) == Op::SlotAddr {
                set_at(&mut ptr_slot, at, at_u32(view.data, at));
                set_at(&mut ptr_off, at, 0);
            } else if view.op(at) == Op::PtrAdd {
                let extra_at = to_idx(at_u32(view.data, at));
                let base = at_u32(view.extra, extra_at);
                let by_val = at_u32(view.extra, extra_at + 1);
                let s = at_none(&ptr_slot, to_idx(base));
                if s != NONE {
                    if let Some(delta) = constant(view, by_val) {
                        let base_off = ptr_off.get(to_idx(base)).copied().unwrap_or(0);
                        if let Some(new_off) = base_off.checked_add(delta) {
                            set_at(&mut ptr_slot, at, s);
                            set_at(&mut ptr_off, at, new_off);
                        }
                    }
                }
            }
        }
    }

    // Pre-scan slot escape / copy / zeroset facts for validating `Memcpy`/`Memmove` partners.
    // Phi promotion reads each incoming slot before the branch, including untaken
    // edges. A slot with explicit lifetime boundaries may be dead at that point.
    let mut lifetime_bound = super::scratch_filled(nslots, false, wave_alloc);
    let mut slot_escapes_any = super::scratch_filled(nslots, false, wave_alloc);
    let mut slot_copy_count = super::scratch_filled(nslots, 0u32, wave_alloc);
    let mut partner_fields = super::scratch_vec(0, wave_alloc);
    let mut slot_has_zeroset = super::scratch_filled(nslots, false, wave_alloc);
    for &b in cfg.inner.rpo.iter() {
        for at in view.block(Block(b)) {
            let op = view.op(at);
            if matches!(op, Op::SlotLive | Op::SlotDead) {
                *lifetime_bound.get_mut(to_idx(at_u32(view.data, at))).ok_or_else(|| layout_error(at))? = true;
            }
            let non_volatile = !view.flags(at).contains(Flags::VOLATILE);
            each_value(view, at, |k, v| {
                let s = at_none(&ptr_slot, to_idx(v));
                if s == NONE {
                    return;
                }
                let base = ptr_off.get(to_idx(v)).copied().unwrap_or(0);
                let slot_size = view.slots.get(to_idx(s)).map_or(0, |sr| i128::from(sr.size));
                let ok = match slot_operand(op, k, non_volatile) {
                    SlotOperand::Offset => at_none(&ptr_slot, at) == s,
                    SlotOperand::Load | SlotOperand::Store => {
                        let extra = to_idx(at_u32(view.data, at));
                        let (value, off_idx) = if op == Op::Load {
                            (at, extra + 1)
                        } else {
                            (to_idx(at_u32(view.extra, extra)), extra + 2)
                        };
                        let ty = Ty(at_u16(view.tys, value));
                        let off = i128::from(i32::from_ne_bytes(at_u32(view.extra, off_idx).to_ne_bytes()));
                        match base.checked_add(off) {
                            Some(total) if is_sroa_ty(ty) && total >= 0 && total <= slot_size - bytes(ty, ptr_bits) => {
                                partner_fields.push((s, total, ty.0));
                                true
                            }
                            Some(_) | None => false,
                        }
                    }
                    SlotOperand::Copy => {
                        let extra_at = to_idx(at_u32(view.data, at));
                        let dst = at_u32(view.extra, extra_at);
                        let src = at_u32(view.extra, extra_at + 1);
                        let len_val = at_u32(view.extra, extra_at + 2);
                        let ds = at_none(&ptr_slot, to_idx(dst));
                        let ss = at_none(&ptr_slot, to_idx(src));
                        let doff = ptr_off.get(to_idx(dst)).copied().unwrap_or(-1);
                        let soff = ptr_off.get(to_idx(src)).copied().unwrap_or(-1);
                        let dsz = view.slots.get(to_idx(ds)).map_or(0, |sr| i128::from(sr.size));
                        let ssz = view.slots.get(to_idx(ss)).map_or(0, |sr| i128::from(sr.size));
                        let bounds_ok = ds != NONE
                            && ss != NONE
                            && constant(view, len_val).is_some_and(|len| {
                                len >= 0
                                    && doff >= 0
                                    && soff >= 0
                                    && doff.checked_add(len).is_some_and(|e| e <= dsz)
                                    && soff.checked_add(len).is_some_and(|e| e <= ssz)
                            });
                        if bounds_ok {
                            if let Some(cnt) = slot_copy_count.get_mut(to_idx(s)) {
                                *cnt = cnt.saturating_add(1);
                            }
                        }
                        bounds_ok
                    }
                    SlotOperand::Set => {
                        let extra_at = to_idx(at_u32(view.data, at));
                        let byte_val = at_u32(view.extra, extra_at + 1);
                        let len_val = at_u32(view.extra, extra_at + 2);
                        let ok_z = matches!(
                            (constant(view, byte_val), constant(view, len_val)),
                            (Some(0), Some(len))
                                if len >= 0 && base >= 0 && base.checked_add(len).is_some_and(|e| e <= slot_size)
                        );
                        if ok_z {
                            set_at(&mut slot_has_zeroset, to_idx(s), true);
                        }
                        ok_z
                    }
                    SlotOperand::Escape => false,
                };
                if !ok {
                    set_at(&mut slot_escapes_any, to_idx(s), true);
                }
            })?;
        }
    }
    partner_fields.sort_unstable();
    partner_fields.dedup();
    let roots = pointer_roots(view, wave_alloc);
    let mut slot_used_in_unreachable = super::scratch_filled(nslots, false, wave_alloc);
    for b in 0..blocks {
        if cfg.reachable(to_u32(b)) {
            continue;
        }
        for at in view.block(Block(to_u32(b))) {
            each_value(view, at, |_k, v| {
                let s = at_none(&roots, to_idx(v));
                if s != NONE {
                    set_at(&mut slot_escapes_any, to_idx(s), true);
                    set_at(&mut slot_used_in_unreachable, to_idx(s), true);
                }
            })?;
        }
    }

    // Precompute O(B) landing-dominance flags in RPO order (idom always precedes its children).
    let mut dom_by_landing_tbl = super::scratch_filled(blocks, false, wave_alloc);
    for &b in cfg.inner.rpo.iter() {
        let b_idx = to_idx(b);
        let landing = view.block_kind(Block(b)).is_landing();
        let idom = cfg.inner.idom(b);
        let parent_landing = if b == 0 || idom == NONE || idom == b {
            false
        } else {
            at_bool(&dom_by_landing_tbl, to_idx(idom))
        };
        set_at(&mut dom_by_landing_tbl, b_idx, landing || parent_landing);
    }

    // Build flat CSR def-use adjacency (`use_start`/`use_edges`) and owning block (`inst_block`)
    // across ALL blocks (reachable + unreachable) once per round in O(N).
    let mut inst_block = super::scratch_filled(n, NONE, wave_alloc);
    let mut use_counts = super::scratch_filled(n + 1, 0u32, wave_alloc);
    for b in 0..blocks {
        let b_u32 = to_u32(b);
        for inst in view.block(Block(b_u32)) {
            set_at(&mut inst_block, inst, b_u32);
            each_value(view, inst, |_k, v| {
                let vi = to_idx(v);
                if vi < n {
                    if let Some(c) = use_counts.get_mut(vi + 1) {
                        *c = c.saturating_add(1);
                    }
                }
            })?;
        }
    }
    for v in 0..n {
        let prev = at_u32(&use_counts, v);
        if let Some(cur) = use_counts.get_mut(v + 1) {
            *cur = cur.saturating_add(prev);
        }
    }
    let use_start = use_counts;
    let total_uses = to_idx(at_u32(&use_start, n));
    let mut use_fill = super::scratch_filled(n, 0u32, wave_alloc);
    let mut use_edges = super::scratch_filled(total_uses, UseEdge { user: 0, op_k: 0 }, wave_alloc);
    for b in 0..blocks {
        let b_u32 = to_u32(b);
        for inst in view.block(Block(b_u32)) {
            let inst_u32 = to_u32(inst);
            each_value(view, inst, |k, v| {
                let vi = to_idx(v);
                if vi < n {
                    let pos = to_idx(at_u32(&use_start, vi)) + to_idx(at_u32(&use_fill, vi));
                    set_at(&mut use_edges, pos, UseEdge { user: inst_u32, op_k: to_u32(k) });
                    if let Some(f) = use_fill.get_mut(vi) {
                        *f = f.saturating_add(1);
                    }
                }
            })?;
        }
    }

    // Build flat CSR incoming plain edges per block, per-slot plain-target summary, and per-slot
    // reachable non-plain-terminator use lists once per round in O(N).
    let mut in_edge_counts = super::scratch_filled(blocks + 1, 0u32, wave_alloc);
    let mut slot_plain_target = super::scratch_filled(nslots, SlotPlainTarget::None, wave_alloc);
    let mut slot_use_counts = super::scratch_filled(nslots + 1, 0u32, wave_alloc);
    for &b in cfg.inner.rpo.iter() {
        for inst in view.block(Block(b)) {
            let op = view.op(inst);
            if matches!(op, Op::Jump | Op::Br | Op::Switch) {
                each_plain_target(view, inst, |to, args_start, args_len| {
                    let to_i = to_idx(to);
                    if to_i < blocks {
                        if let Some(c) = in_edge_counts.get_mut(to_i + 1) {
                            *c = c.saturating_add(1);
                        }
                    }
                    for idx in 0..args_len {
                        let arg = at_u32(view.extra, args_start + idx);
                        let s = at_none(&ptr_slot, to_idx(arg));
                        if s != NONE {
                            let idx_u32 = to_u32(idx);
                            if let Some(cur) = slot_plain_target.get_mut(to_idx(s)) {
                                match *cur {
                                    SlotPlainTarget::None => {
                                        *cur = SlotPlainTarget::Single { to, param_idx: idx_u32 };
                                    }
                                    SlotPlainTarget::Single { to: t0, param_idx: i0 }
                                        if t0 == to && i0 == idx_u32 => {}
                                    SlotPlainTarget::Single { .. } | SlotPlainTarget::Multi => *cur = SlotPlainTarget::Multi,
                                }
                            }
                        }
                    }
                })?;
            } else {
                each_value(view, inst, |_k, v| {
                    let s = at_none(&ptr_slot, to_idx(v));
                    if s != NONE {
                        let si = to_idx(s);
                        if si < nslots {
                            if let Some(c) = slot_use_counts.get_mut(si + 1) {
                                *c = c.saturating_add(1);
                            }
                        }
                    }
                })?;
            }
        }
    }
    for b in 0..blocks {
        let prev = at_u32(&in_edge_counts, b);
        if let Some(cur) = in_edge_counts.get_mut(b + 1) {
            *cur = cur.saturating_add(prev);
        }
    }
    let in_edge_start = in_edge_counts;
    let total_in_edges = to_idx(at_u32(&in_edge_start, blocks));
    let mut in_edge_fill = super::scratch_filled(blocks, 0u32, wave_alloc);
    let mut in_edge_data = super::scratch_filled(total_in_edges, PlainInEdge { args_start: 0, args_len: 0 }, wave_alloc);

    for s in 0..nslots {
        let prev = at_u32(&slot_use_counts, s);
        if let Some(cur) = slot_use_counts.get_mut(s + 1) {
            *cur = cur.saturating_add(prev);
        }
    }
    let slot_use_start = slot_use_counts;
    let total_slot_uses = to_idx(at_u32(&slot_use_start, nslots));
    let mut slot_use_fill = super::scratch_filled(nslots, 0u32, wave_alloc);
    let mut slot_use_data = super::scratch_filled(total_slot_uses, SlotUse { inst: 0, block: 0, op_k: 0, val: 0 }, wave_alloc);

    for &b in cfg.inner.rpo.iter() {
        for inst in view.block(Block(b)) {
            let op = view.op(inst);
            if matches!(op, Op::Jump | Op::Br | Op::Switch) {
                each_plain_target(view, inst, |to, args_start, args_len| {
                    let to_i = to_idx(to);
                    if to_i < blocks {
                        let pos = to_idx(at_u32(&in_edge_start, to_i)) + to_idx(at_u32(&in_edge_fill, to_i));
                        set_at(
                            &mut in_edge_data,
                            pos,
                            PlainInEdge { args_start: to_u32(args_start), args_len: to_u32(args_len) },
                        );
                        if let Some(f) = in_edge_fill.get_mut(to_i) {
                            *f = f.saturating_add(1);
                        }
                    }
                })?;
            } else {
                let inst_u32 = to_u32(inst);
                each_value(view, inst, |k, v| {
                    let s = at_none(&ptr_slot, to_idx(v));
                    if s != NONE {
                        let si = to_idx(s);
                        if si < nslots {
                            let pos = to_idx(at_u32(&slot_use_start, si)) + to_idx(at_u32(&slot_use_fill, si));
                            set_at(
                                &mut slot_use_data,
                                pos,
                                SlotUse { inst: inst_u32, block: b, op_k: to_u32(k), val: v },
                            );
                            if let Some(f) = slot_use_fill.get_mut(si) {
                                *f = f.saturating_add(1);
                            }
                        }
                    }
                })?;
            }
        }
    }

    // Round-level plan state.
    let mut block_plan = super::scratch_filled(blocks, NONE, wave_alloc);
    let mut plans = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<PlanMeta>| with alloc = wave_alloc { v.free() },
    );
    let mut plan_fields = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<(i32, Ty)>| with alloc = wave_alloc { v.free() },
    );
    let mut drop_inst = super::scratch_filled(n, false, wave_alloc);
    let mut load_to_new_param = super::scratch_filled(n, NONE, wave_alloc);
    let mut claimed_blocks = super::scratch_filled(blocks, false, wave_alloc);
    let mut claimed_slots = super::scratch_filled(nslots, false, wave_alloc);

    // Reusable per-candidate scratch buffers (epoch-stamped so clearing is O(1)).
    let mut incoming_slot_offs = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<(u32, i128)>| with alloc = wave_alloc { v.free() },
    );
    let mut derived_epoch: GuardedVec<'_, u32> = super::scratch_filled(n, 0u32, wave_alloc);
    let mut derived_val: GuardedVec<'_, i128> = super::scratch_filled(n, 0i128, wave_alloc);
    let mut derived_epoch_cur: u32 = 0;
    let mut bfs_work = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    let mut phi_loads = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<(u32, i128, Ty)>| with alloc = wave_alloc { v.free() },
    );
    let mut phi_ptr_adds = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    let mut unique_fields: GuardedVec<'_, (i128, u16)> = super::scratch_vec(0, wave_alloc);
    let mut in_set_epoch: GuardedVec<'_, u32> = super::scratch_filled(nslots, 0u32, wave_alloc);
    let mut in_epoch: u32 = 0;
    let mut in_slots = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    let mut slot_accesses: GuardedVec<'_, (u32, i128, u16)> = super::scratch_vec(0, wave_alloc);
    let mut nonzeroable = super::scratch_vec(0, wave_alloc);
    let mut slot_zerosets = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<(u32, i128, i128)>| with alloc = wave_alloc { v.free() },
    );
    let mut copy_partners = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<(u32, i128, u32, i128, i128)>| with alloc = wave_alloc { v.free() },
    );

    for m_idx in 1..blocks {
        let m = to_u32(m_idx);
        if !cfg.reachable(m)
            || !at_bool(&cfg.plain_only, m_idx)
            || view.block_kind(Block(m)).is_landing()
            || at_bool(&claimed_blocks, m_idx)
        {
            continue;
        }
        if at_bool(&cfg.has_unreachable_pred, m_idx) {
            continue;
        }
        let preds = cfg.preds_of(m);
        if preds.is_empty() {
            continue;
        }
        let mut preds_ok = true;
        for &p in preds {
            if !cfg.reachable(p) || at_bool(&dom_by_landing_tbl, to_idx(p)) {
                preds_ok = false;
                break;
            }
        }
        if !preds_ok {
            continue;
        }

        let in_s = to_idx(at_u32(&in_edge_start, m_idx));
        let in_e = to_idx(at_u32(&in_edge_start, m_idx + 1));
        let m_in_edges = in_edge_data.get(in_s..in_e).unwrap_or(&[]);

        let params = view.params(Block(m));
        for at in params.start..params.end {
            if Ty(at_u16(view.tys, at)) != Ty::PTR {
                continue;
            }
            let param_idx = at - params.start;

            // Step 1: every incoming edge `P_j -> M` passes `SlotAddr(slot_j) + const_off_j >= 0`.
            incoming_slot_offs.clear();
            let mut step1_ok = true;
            for &ie in m_in_edges {
                let args_len = to_idx(ie.args_len);
                if param_idx >= args_len {
                    step1_ok = false;
                    break;
                }
                let arg = at_u32(view.extra, to_idx(ie.args_start) + param_idx);
                let slot = ptr_slot.get(to_idx(arg)).copied().ok_or_else(|| layout_error(0))?;
                let offset = ptr_off.get(to_idx(arg)).copied().ok_or_else(|| layout_error(0))?;
                let si = to_idx(slot);
                if offset < 0 || si >= nslots || lifetime_bound.get(si).copied().ok_or_else(|| layout_error(0))?
                    || is_shared_slot(view.slots.get(si).ok_or_else(|| layout_error(0))?) || claimed_slots.get(si).copied().ok_or_else(|| layout_error(0))?
                {
                    step1_ok = false;
                    break;
                }
                with alloc = wave_alloc { incoming_slot_offs.push((slot, offset)) };
            }
            if !step1_ok || incoming_slot_offs.is_empty() {
                continue;
            }

            // Step 2: every transitive use of `ptr_phi` is ONLY const non-neg `PtrAdd` or
            // non-volatile scalar `Load` with `load_off >= 0`, discovered via sparse BFS over
            // `use_edges` with O(1) epoch-stamped clearing.
            derived_epoch_cur = derived_epoch_cur.wrapping_add(1);
            if derived_epoch_cur == 0 {
                derived_epoch.fill(0);
                derived_epoch_cur = 1;
            }
            set_at(&mut derived_epoch, at, derived_epoch_cur);
            set_at(&mut derived_val, at, 0i128);
            bfs_work.clear();
            with alloc = wave_alloc { bfs_work.push(to_u32(at)) };
            phi_loads.clear();
            phi_ptr_adds.clear();
            let mut uses_ok = true;
            let mut bfs_head = 0usize;
            while bfs_head < bfs_work.len() && uses_ok {
                let cur_v = at_u32(&bfs_work, bfs_head);
                bfs_head += 1;
                let cur_vi = to_idx(cur_v);
                let base_off = derived_val.get(cur_vi).copied().unwrap_or(0);
                let u_s = to_idx(at_u32(&use_start, cur_vi));
                let u_e = to_idx(at_u32(&use_start, cur_vi + 1));
                let uses = use_edges.get(u_s..u_e).unwrap_or(&[]);
                for &ue in uses {
                    let inst = to_idx(ue.user);
                    let user_blk = at_none(&inst_block, inst);
                    if user_blk == NONE || !cfg.reachable(user_blk) {
                        uses_ok = false;
                        break;
                    }
                    let op = view.op(inst);
                    let non_volatile = !view.flags(inst).contains(Flags::VOLATILE);
                    match slot_operand(op, to_idx(ue.op_k), non_volatile) {
                        SlotOperand::Offset => {
                            let extra_at = to_idx(at_u32(view.data, inst));
                            let by_val = at_u32(view.extra, extra_at + 1);
                            match constant(view, by_val) {
                                Some(by) if by >= 0 => match base_off.checked_add(by) {
                                    Some(new_off) => {
                                        if at_u32(&derived_epoch, inst) != derived_epoch_cur {
                                            set_at(&mut derived_epoch, inst, derived_epoch_cur);
                                            set_at(&mut derived_val, inst, new_off);
                                            with alloc = wave_alloc { phi_ptr_adds.push(ue.user) };
                                            with alloc = wave_alloc { bfs_work.push(ue.user) };
                                        }
                                    }
                                    None => {
                                        uses_ok = false;
                                        break;
                                    }
                                },
                                Some(_) | None => {
                                    uses_ok = false;
                                    break;
                                }
                            }
                        }
                        SlotOperand::Load => {
                            let load_ty = Ty(at_u16(view.tys, inst));
                            let extra_at = to_idx(at_u32(view.data, inst));
                            let load_off = i128::from(i32::from_ne_bytes(at_u32(view.extra, extra_at + 1).to_ne_bytes()));
                            if !is_sroa_ty(load_ty) || load_ty.is_none() || load_off < 0 {
                                uses_ok = false;
                                break;
                            } else if let Some(total_off) = base_off.checked_add(load_off) {
                                if total_off >= 0 && i32::try_from(total_off).is_ok() {
                                    with alloc = wave_alloc { phi_loads.push((ue.user, total_off, load_ty)) };
                                } else {
                                    uses_ok = false;
                                    break;
                                }
                            } else {
                                uses_ok = false;
                                break;
                            }
                        }
                        SlotOperand::Store | SlotOperand::Copy | SlotOperand::Set | SlotOperand::Escape => {
                            uses_ok = false;
                            break;
                        }
                    }
                }
            }
            if !uses_ok {
                continue;
            }

            // Step 3: unique sorted `(total_off, load_ty)` fields (capped) and bounds check on every incoming slot.
            unique_fields.clear();
            for &(_, total_off, load_ty) in phi_loads.iter() {
                unique_fields.push((total_off, load_ty.0));
            }
            unique_fields.sort_unstable();
            unique_fields.dedup();
            if unique_fields.len() > MAX_SLOT_PHI_FIELDS {
                continue;
            }
            let mut bounds_ok = true;
            for &(slot_j, base_off_j) in incoming_slot_offs.iter() {
                let slot_size = view.slots.get(to_idx(slot_j)).map_or(0, |s| i128::from(s.size));
                for &(total_off, ty_raw) in unique_fields.iter() {
                    let load_bytes = bytes(Ty(ty_raw), ptr_bits);
                    let in_bounds = base_off_j
                        .checked_add(total_off)
                        .and_then(|o| o.checked_add(load_bytes))
                        .is_some_and(|end| end <= slot_size);
                    if !in_bounds {
                        bounds_ok = false;
                        break;
                    }
                }
                if !bounds_ok {
                    break;
                }
            }
            if !bounds_ok {
                continue;
            }

            // Step 4: verify every incoming `slot_j` does not escape (except into this `ptr_phi`),
            // is never mutated in any block dominated by `M`, and has a compatible field layout.
            // Checked in O(|uses of incoming slots|) via prebuilt CSR `slot_use_data`, O(1)
            // `slot_plain_target`, O(1) `slot_used_in_unreachable`, and O(1) `cfg.inner.dominates`.
            in_epoch = in_epoch.wrapping_add(1);
            if in_epoch == 0 {
                in_set_epoch.fill(0);
                in_epoch = 1;
            }
            in_slots.clear();
            for &(slot_j, _) in incoming_slot_offs.iter() {
                let sj = to_idx(slot_j);
                if at_u32(&in_set_epoch, sj) != in_epoch {
                    set_at(&mut in_set_epoch, sj, in_epoch);
                    with alloc = wave_alloc { in_slots.push(slot_j) };
                }
            }
            slot_accesses.clear();
            slot_zerosets.clear();
            copy_partners.clear();
            let mut slots_ok = true;

            for &s in in_slots.iter() {
                let si = to_idx(s);
                if at_bool(&slot_used_in_unreachable, si) {
                    slots_ok = false;
                    break;
                }
                match slot_plain_target.get(si).copied().unwrap_or(SlotPlainTarget::None) {
                    SlotPlainTarget::None => {}
                    SlotPlainTarget::Single { to, param_idx: p_idx }
                        if to == m && to_idx(p_idx) == param_idx => {}
                    SlotPlainTarget::Single { .. } | SlotPlainTarget::Multi => {
                        slots_ok = false;
                        break;
                    }
                }
            }

            if slots_ok {
                for &s in in_slots.iter() {
                    let si = to_idx(s);
                    let slot_size = view.slots.get(si).map_or(0, |sr| i128::from(sr.size));
                    let su_s = to_idx(at_u32(&slot_use_start, si));
                    let su_e = to_idx(at_u32(&slot_use_start, si + 1));
                    let su_slice = slot_use_data.get(su_s..su_e).unwrap_or(&[]);
                    for &su in su_slice {
                        let inst = to_idx(su.inst);
                        let op = view.op(inst);
                        let non_volatile = !view.flags(inst).contains(Flags::VOLATILE);
                        let under_m = cfg.inner.dominates(m, su.block);
                        let base = ptr_off.get(to_idx(su.val)).copied().unwrap_or(0);
                        match slot_operand(op, to_idx(su.op_k), non_volatile) {
                            SlotOperand::Offset => {
                                if at_none(&ptr_slot, inst) != s {
                                    slots_ok = false;
                                }
                            }
                            SlotOperand::Load => {
                                let ty = Ty(at_u16(view.tys, inst));
                                let off = i128::from(
                                    i32::from_ne_bytes(at_u32(view.extra, to_idx(at_u32(view.data, inst)) + 1).to_ne_bytes()),
                                );
                                if let Some(total) = base.checked_add(off) {
                                    if is_sroa_ty(ty)
                                        && total >= 0
                                        && total <= slot_size - bytes(ty, ptr_bits)
                                    {
                                        slot_accesses.push((s, total, ty.0));
                                    } else {
                                        slots_ok = false;
                                    }
                                } else {
                                    slots_ok = false;
                                }
                            }
                            SlotOperand::Store if !under_m => {
                                let extra_at = to_idx(at_u32(view.data, inst));
                                let stored = at_u32(view.extra, extra_at);
                                let ty = Ty(at_u16(view.tys, to_idx(stored)));
                                let off = i128::from(i32::from_ne_bytes(at_u32(view.extra, extra_at + 2).to_ne_bytes()));
                                if let Some(total) = base.checked_add(off) {
                                    if is_sroa_ty(ty)
                                        && total >= 0
                                        && total <= slot_size - bytes(ty, ptr_bits)
                                    {
                                        slot_accesses.push((s, total, ty.0));
                                    } else {
                                        slots_ok = false;
                                    }
                                } else {
                                    slots_ok = false;
                                }
                            }
                            SlotOperand::Copy => {
                                if su.op_k == 0 && under_m {
                                    slots_ok = false;
                                } else {
                                    let extra_at = to_idx(at_u32(view.data, inst));
                                    let dst = at_u32(view.extra, extra_at);
                                    let src = at_u32(view.extra, extra_at + 1);
                                    let len_val = at_u32(view.extra, extra_at + 2);
                                    let ds = at_none(&ptr_slot, to_idx(dst));
                                    let ss = at_none(&ptr_slot, to_idx(src));
                                    let doff = ptr_off.get(to_idx(dst)).copied().unwrap_or(-1);
                                    let soff = ptr_off.get(to_idx(src)).copied().unwrap_or(-1);
                                    let dsz = view.slots.get(to_idx(ds)).map_or(0, |sr| i128::from(sr.size));
                                    let ssz = view.slots.get(to_idx(ss)).map_or(0, |sr| i128::from(sr.size));
                                    let (other_s, s_off, other_off) =
                                        if su.op_k == 0 { (ss, doff, soff) } else { (ds, soff, doff) };
                                    let valid = ds != NONE
                                        && ss != NONE
                                        && view.slots.get(to_idx(other_s)).is_some_and(|sr| !is_shared_slot(sr))
                                        && at_u32(&in_set_epoch, to_idx(other_s)) != in_epoch
                                        && !at_bool(&slot_escapes_any, to_idx(other_s))
                                        && at_u32(&slot_copy_count, to_idx(other_s)) == 1
                                        && !at_bool(&slot_has_zeroset, to_idx(other_s));
                                    match constant(view, len_val) {
                                        Some(len)
                                            if valid
                                                && len >= 0
                                                && doff >= 0
                                                && soff >= 0
                                                && doff.checked_add(len).is_some_and(|e| e <= dsz)
                                                && soff.checked_add(len).is_some_and(|e| e <= ssz) =>
                                        {
                                            with alloc = wave_alloc { copy_partners.push((s, s_off, other_s, other_off, len)) };
                                        }
                                        Some(_) | None => slots_ok = false,
                                    }
                                }
                            }
                            SlotOperand::Set if !under_m => {
                                let extra_at = to_idx(at_u32(view.data, inst));
                                let byte_val = at_u32(view.extra, extra_at + 1);
                                let len_val = at_u32(view.extra, extra_at + 2);
                                match (constant(view, byte_val), constant(view, len_val)) {
                                    (Some(0), Some(len))
                                        if len >= 0
                                            && base >= 0
                                            && base.checked_add(len).is_some_and(|e| e <= slot_size) =>
                                    {
                                        with alloc = wave_alloc { slot_zerosets.push((s, base, len)) };
                                    }
                                    (Some(_), Some(_)) | (None, Some(_)) | (Some(_), None) | (None, None) => slots_ok = false,
                                }
                            }
                            SlotOperand::Store | SlotOperand::Set | SlotOperand::Escape => slots_ok = false,
                        }
                        if !slots_ok {
                            break;
                        }
                    }
                    if !slots_ok {
                        break;
                    }
                }
            }
            if !slots_ok {
                continue;
            }

            // Include speculated loads in `slot_accesses` and map single-hop copy partner fields.
            for &(slot_j, base_off_j) in incoming_slot_offs.iter() {
                for &(total_off, ty_raw) in unique_fields.iter() {
                    if let Some(off) = base_off_j.checked_add(total_off) {
                        slot_accesses.push((slot_j, off, ty_raw));
                    } else {
                        slots_ok = false;
                    }
                }
            }
            if slots_ok && !copy_partners.is_empty() {
                for &(s, s_off, other_s, other_off, len) in copy_partners.iter() {
                    let other_end = other_off + len;
                    let fields = candidates_in(&partner_fields, other_s, other_off, other_end, ptr_bits);
                    for &(_, offset, ty) in fields {
                        let end = offset + bytes(Ty(ty), ptr_bits);
                        if end <= other_off {
                            continue;
                        }
                        if offset < other_off || end > other_end {
                            slots_ok = false;
                            break;
                        }
                        slot_accesses.push((s, s_off + (offset - other_off), ty));
                    }
                    if !slots_ok {
                        break;
                    }
                }
            }
            if !slots_ok {
                continue;
            }

            slot_accesses.sort_unstable();
            slot_accesses.dedup();
            coalesce_ptr_pun_candidates(&mut slot_accesses, ptr_int);
            let mut last: Option<(u32, i128, u16, i128)> = None;
            for &(s, offset, ty_raw) in slot_accesses.iter() {
                let end = offset + bytes(Ty(ty_raw), ptr_bits);
                last = match last {
                    Some((ps, po, pt, reach)) if ps == s => {
                        if (po, pt) != (offset, ty_raw) && reach > offset {
                            slots_ok = false;
                            break;
                        }
                        Some((s, offset, ty_raw, reach.max(end)))
                    }
                    Some(_) | None => Some((s, offset, ty_raw, end)),
                };
            }
            // Validate all copies against the final layout, including fields
            // introduced by later partners.
            if !slots_ok || copy_partners.iter().any(|&(s, start, _, _, len)| {
                cuts_field(&slot_accesses, s, start, ptr_bits)
                    || cuts_field(&slot_accesses, s, start + len, ptr_bits)
            }) {
                continue;
            }
            if !slot_zerosets.is_empty() {
                index_nonzeroable(&slot_accesses, &mut nonzeroable);
                if slot_zerosets.iter().any(|&(s, start, len)| {
                    invalid_zero_set(&slot_accesses, &nonzeroable, s, start, start + len, ptr_bits)
                }) {
                    continue;
                }
            }

            // Accept this `ptr_phi` for promotion in this round.
            set_at(&mut claimed_blocks, m_idx, true);
            for &(slot_j, _) in incoming_slot_offs.iter() {
                set_at(&mut claimed_slots, to_idx(slot_j), true);
            }
            let field_start = to_u32(plan_fields.len());
            let field_len = to_u32(unique_fields.len());
            for &(total_off, ty_raw) in unique_fields.iter() {
                let off_i32 = i32::try_from(total_off).unwrap_or(0);
                with alloc = wave_alloc { plan_fields.push((off_i32, Ty(ty_raw))) };
            }
            let plan_idx = to_u32(plans.len());
            with alloc = wave_alloc { plans.push(PlanMeta { param_idx, param_inst: to_u32(at), field_start, field_len }) };
            set_at(&mut block_plan, m_idx, plan_idx);
            set_at(&mut drop_inst, at, true);
            for &pa in phi_ptr_adds.iter() {
                set_at(&mut drop_inst, to_idx(pa), true);
            }
            for &(load_at, total_off, load_ty) in phi_loads.iter() {
                if let Ok(rel) = unique_fields.binary_search(&(total_off, load_ty.0)) {
                    set_at(&mut drop_inst, to_idx(load_at), true);
                    set_at(
                        &mut load_to_new_param,
                        to_idx(load_at),
                        to_u32(n) + field_start + to_u32(rel),
                    );
                }
            }
            break;
        }
    }

    if plans.is_empty() {
        return Ok(None);
    }
    if n + plan_fields.len() >= to_idx(NONE) {
        return Err(SimplifyError::Refused { inst: 0, what: "more values than LIR numbers" });
    }

    // Rewrite the function: drop promoted `ptr_phi` params and their `PtrAdd`/`Load` trees,
    // append the new scalar `Op::Param`s to each target block, and emit the corresponding
    // `Op::Load`s right before each incoming predecessor's terminator.
    let mut out = Out::rewrite(view, alloc, wave_alloc);
    let mut map = super::scratch_filled(n + plan_fields.len(), NONE, wave_alloc);
    let mut edge_loads = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );

    for b in 0..blocks {
        out.func.block_starts.push(to_u32(out.func.ops.len()));
        out.func.block_kinds.push(at_u8(view.block_kinds, b));
        let params = view.params(Block(to_u32(b)));
        for at in params.start..params.end {
            if at_bool(&drop_inst, at) {
                continue;
            }
            let new_id = out.raw(
                Op::Param,
                at_u8(view.flags, at),
                at_u16(view.tys, at),
                at_u32(view.data, at),
                at_u32(view.attrs, at),
                at_u32(view.locs, at),
            );
            set_at(&mut map, at, new_id);
        }
        let p_idx = at_none(&block_plan, b);
        if p_idx != NONE {
            if let Some(meta) = plans.get(to_idx(p_idx)).copied() {
                let f_start = to_idx(meta.field_start);
                let f_end = f_start + to_idx(meta.field_len);
                let loc = at_u32(view.locs, to_idx(meta.param_inst));
                for f_idx in f_start..f_end {
                    if let Some(&(_, ty)) = plan_fields.get(f_idx) {
                        let new_id = out.raw(Op::Param, 0, ty.0, 0, 0, loc);
                        set_at(&mut map, n + f_idx, new_id);
                    }
                }
            }
        }
        let block_end = view.block(Block(to_u32(b))).end;
        for at in params.end..block_end {
            if at_bool(&drop_inst, at) {
                continue;
            }
            let op = view.op(at);
            if op.is_terminator() {
                edge_loads.clear();
                let term_loc = at_u32(view.locs, at);
                each_plain_target(view, at, |to, args_start, args_len| {
                    let target_plan = at_none(&block_plan, to_idx(to));
                    if target_plan == NONE {
                        return;
                    }
                    let Some(meta) = plans.get(to_idx(target_plan)).copied() else { return };
                    if meta.param_idx >= args_len {
                        return;
                    }
                    let arg_val = at_u32(view.extra, args_start + meta.param_idx);
                    let f_start = to_idx(meta.field_start);
                    let f_end = f_start + to_idx(meta.field_len);
                    for f_idx in f_start..f_end {
                        if let Some(&(off_i32, load_ty)) = plan_fields.get(f_idx) {
                            let extra_start = to_u32(out.func.extra.len());
                            out.value(arg_val, at);
                            out.func.extra.push(u32::from_ne_bytes(off_i32.to_ne_bytes()));
                            let ld = out.raw(Op::Load, 0, load_ty.0, extra_start, 0, term_loc);
                            with alloc = wave_alloc { edge_loads.push(ld) };
                        }
                    }
                })?;
                let new_term = out.copy_for_phi_promo(view, at, &block_plan, &plans, &edge_loads)?;
                set_at(&mut map, at, new_term);
            } else {
                let new_inst = out.copy_for_phi_promo(view, at, &block_plan, &plans, &[])?;
                set_at(&mut map, at, new_inst);
            }
        }
    }

    out.finish_rewrite(&map, &load_to_new_param).map(Some)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Load,
    /// A store of `value` at instruction `inst`.
    Store { value: u32, inst: u32 },
    /// A `slot_live` or `slot_dead`: every field of the slot is undefined after it.
    Reset,
    /// A non-volatile `memcpy` or `memmove` of `len` bytes from `(src_slot, src_offset)` into `(slot, offset)`.
    Copy { src_slot: u32, src_offset: i128, len: i128 },
    /// A non-volatile `memset` of `len` zero bytes into `(slot, offset)`.
    ZeroSet { len: i128 },
}

/// A load, store or reset of a slot, in a reachable block.
#[derive(Clone, Copy, Debug)]
struct Access {
    slot: u32,
    /// Bytes from the slot's start (0 for a reset).
    offset: i128,
    /// The type loaded or stored ([`Ty::NONE`] for a reset, copy or zeroset).
    ty: Ty,
    kind: Kind,
    /// Its field, once fields are known; [`NONE`] for a reset, copy, zeroset or a kept slot's access.
    field: u32,
}

#[derive(Clone, Copy, Debug)]
struct FieldRec {
    slot: u32,
    offset: i128,
    ty: Ty,
}

/// What the first walk found.
struct Found<'a> {
    copy_roots: GuardedVec<'a, u32>,
    partial: GuardedVec<'a, Region<'a>>,
    /// Root slot of a resolved address, for removing fully promoted pointer chains.
    ptr_slot: GuardedVec<'a, u32>,
    /// Per slot: no accesses promoted.
    kept: GuardedVec<'a, bool>,
    accesses: GuardedVec<'a, Access>,
    /// Per block reached, its accesses: `accesses[start..end]`.
    block_acc: GuardedVec<'a, (u32, u32)>,
    /// Per instruction: its access, for a load, store, copy or zeroset of a slot; else [`NONE`].
    access_of: GuardedVec<'a, u32>,
    fields: GuardedVec<'a, FieldRec>,
    /// Per slot: its fields, `fields[first..first + count]`.
    slot_fields: GuardedVec<'a, (u32, u32)>,
}

impl<'a> Found<'a> {
    fn promotes(&self, slot: u32, b: u32) -> bool {
        !self.kept.get(to_idx(slot)).copied().unwrap_or(true)
            && !self.partial.iter().any(|r| r.slot == slot && r.escaped.get(to_idx(b)).copied().unwrap_or(true))
    }

    fn fields_of(&self, slot: u32) -> core::ops::Range<u32> {
        let (first, count) = self.slot_fields.get(to_idx(slot)).copied().unwrap_or((0, 0));
        first..first + count
    }

    /// Bulk operations have already been checked for partial fields.
    fn fields_in(&self, slot: u32, start: i128, len: i128) -> Result<core::ops::Range<u32>, SimplifyError> {
        let range = self.fields_of(slot);
        let fields = self.fields.get(to_idx(range.start)..to_idx(range.end)).ok_or_else(|| layout_error(0))?;
        let lo = fields.partition_point(|rec| rec.offset < start);
        let hi = fields.partition_point(|rec| rec.offset < start + len);
        Ok(range.start + to_u32(lo)..range.start + to_u32(hi))
    }
}

/// The first walk's state: pointers into slots by value.
struct Walk<'v, 'a> {
    view: View<'v>,
    block: u32,
    escapes: GuardedVec<'a, (u32, u32)>,
    kept: GuardedVec<'a, bool>,
    /// Per value: [`NONE`], or its row of `ptrs`: a pointer `offset` bytes into `slot`.
    ptr_at: GuardedVec<'a, u32>,
    roots: GuardedVec<'a, u32>,
    ptrs: GuardedVec<'a, (u32, i128)>,
    accesses: GuardedVec<'a, Access>,
    access_of: GuardedVec<'a, u32>,
    block_acc: GuardedVec<'a, (u32, u32)>,
}

impl<'a> Walk<'_, 'a> {
    fn inst(&mut self, at: usize, reachable: bool) -> Result<(), SimplifyError> {
        let view = self.view;
        let op = view.op(at);
        if op == Op::SlotAddr {
            *self.ptr_at.get_mut(at).ok_or_else(|| layout_error(at))? = to_u32(self.ptrs.len());
            self.ptrs.push((view.data.get(at).copied().ok_or_else(|| layout_error(at))?, 0));
        } else if reachable && matches!(op, Op::SlotLive | Op::SlotDead) {
            self.accesses.push(Access {
                slot: view.data.get(at).copied().ok_or_else(|| layout_error(at))?,
                offset: 0,
                ty: Ty::NONE,
                kind: Kind::Reset,
                field: NONE,
            });
        }
        each_value(&view, at, |k, value| self.operand(at, op, k, value, reachable))
    }

    /// The `k`-th value operand of instruction `at`, `value`: an allowed use of a pointer
    /// into a slot, or the slot kept.
    fn operand(&mut self, at: usize, op: Op, k: usize, value: u32, reachable: bool) {
        let view = self.view;
        if !reachable {
            // An unreachable block is never run and its uses are not checked; a pointer used
            // there keeps its slot, so nothing in it names a value the output drops.
            let slot = at_none(&self.roots, to_idx(value));
            if slot != NONE {
                set_at(&mut self.kept, to_idx(slot), true);
            }
            return;
        }
        let row = at_none(&self.ptr_at, to_idx(value));
        if row == NONE {
            return;
        }
        let Some(&(slot, base)) = self.ptrs.get(to_idx(row)) else { return };
        let non_volatile = !view.flags(at).contains(Flags::VOLATILE);
        let mut o = view.operands(at);
        let allowed = match slot_operand(op, k, non_volatile) {
            SlotOperand::Load => {
                o.value();
                let ty = Ty(at_u16(view.tys, at));
                match (is_sroa_ty(ty), base.checked_add(i128::from(o.offset()))) {
                    (true, Some(offset)) => {
                        self.access(at, slot, offset, ty, Kind::Load);
                        true
                    }
                    (false, Some(_)) | (true, None) | (false, None) => false,
                }
            }
            SlotOperand::Store => {
                let stored = o.value().0;
                o.value();
                let ty = Ty(at_u16(view.tys, to_idx(stored)));
                match (is_sroa_ty(ty), base.checked_add(i128::from(o.offset()))) {
                    (true, Some(offset)) => {
                        self.access(at, slot, offset, ty, Kind::Store { value: stored, inst: to_u32(at) });
                        true
                    }
                    (false, Some(_)) | (true, None) | (false, None) => false,
                }
            }
            SlotOperand::Offset => {
                o.value();
                let by = o.value().0;
                match constant(&view, by).and_then(|by| base.checked_add(by)) {
                    Some(offset) => {
                        set_at(&mut self.ptr_at, at, to_u32(self.ptrs.len()));
                        self.ptrs.push((slot, offset));
                        true
                    }
                    None => false,
                }
            }
            SlotOperand::Copy => {
                let dst = o.value().0;
                let src = o.value().0;
                let len_val = o.value().0;
                let dst_row = self.ptr_at.get(to_idx(dst)).copied().unwrap_or(NONE);
                let src_row = self.ptr_at.get(to_idx(src)).copied().unwrap_or(NONE);
                if let (Some(&(dst_slot, dst_off)), Some(&(src_slot, src_off)), Some(len)) = (
                    self.ptrs.get(to_idx(dst_row)),
                    self.ptrs.get(to_idx(src_row)),
                    constant(&view, len_val),
                ) {
                    let dst_size = view.slots.get(to_idx(dst_slot)).map_or(0, |s| i128::from(s.size));
                    let src_size = view.slots.get(to_idx(src_slot)).map_or(0, |s| i128::from(s.size));
                    let dst_ok =
                        len >= 0 && dst_off >= 0 && dst_off.checked_add(len).is_some_and(|end| end <= dst_size);
                    let src_ok =
                        len >= 0 && src_off >= 0 && src_off.checked_add(len).is_some_and(|end| end <= src_size);
                    if dst_ok && src_ok {
                        if k == 0 {
                            self.access(
                                at,
                                dst_slot,
                                dst_off,
                                Ty::NONE,
                                Kind::Copy { src_slot, src_offset: src_off, len },
                            );
                        }
                        true
                    } else {
                        false
                    }
                } else {
                    false
                }
            }
            SlotOperand::Set => {
                o.value();
                let byte_val = o.value().0;
                let len_val = o.value().0;
                let slot_size = view.slots.get(to_idx(slot)).map_or(0, |s| i128::from(s.size));
                match (constant(&view, byte_val), constant(&view, len_val)) {
                    (Some(0), Some(len))
                        if len >= 0 && base >= 0 && base.checked_add(len).is_some_and(|end| end <= slot_size) =>
                    {
                        self.access(at, slot, base, Ty::NONE, Kind::ZeroSet { len });
                        true
                    }
                    (Some(_), Some(_)) | (None, Some(_)) | (Some(_), None) | (None, None) => false,
                }
            }
            SlotOperand::Escape => false,
        };
        if !allowed {
            set_at(&mut self.kept, to_idx(slot), true);
            self.escapes.push((slot, self.block));
        }
    }

    fn access(&mut self, at: usize, slot: u32, offset: i128, ty: Ty, kind: Kind) {
        set_at(&mut self.access_of, at, to_u32(self.accesses.len()));
        self.accesses.push(Access { slot, offset, ty, kind, field: NONE });
    }
}

/// Copy partners form undirected components. Resolve them once, then propagate
/// each round's additional vetoes by marking their representative.
fn copy_components<'a>(slots: usize, accesses: &[Access], wave_alloc: Alloc<'a>) -> GuardedVec<'a, u32> {
    let mut sets = super::mach_egraph::UnionFind::new(slots, wave_alloc);
    for _ in 0..slots {
        sets.make_set();
    }
    for a in accesses {
        if let Kind::Copy { src_slot, .. } = a.kind {
            sets.union(a.slot, src_slot);
        }
    }
    let mut roots = super::scratch_vec(slots, wave_alloc);
    for s in 0..slots {
        roots.push(sets.find(to_u32(s)));
    }
    roots
}

fn propagate_kept_copies(kept: &mut [bool], roots: &[u32]) {
    for (slot, &root) in roots.iter().enumerate() {
        if at_bool(kept, slot) {
            set_at(kept, to_idx(root), true);
        }
    }
    for (slot, &root) in roots.iter().enumerate() {
        let veto = kept.get(to_idx(root)).copied().unwrap_or(true);
        set_at(kept, slot, veto);
    }
}

/// Collapses any `(slot, offset)` group in sorted, deduplicated `cand` whose candidate types are:
/// - `Ty::PTR` and the pointer-sized integer `ptr_int` -> canonical `Ty::PTR`, OR
/// - all fixed native 128-bit vectors (e.g. `<4 x i32>` and `<16 x i8>`, as in
///   `Simd::to_ne_bytes`/`from_ne_bytes`) -> canonical `<16 x i8>` (zero-cost `Op::Bitcast`).
fn coalesce_ptr_pun_candidates(cand: &mut Vec<(u32, i128, u16)>, ptr_int: Option<Ty>) {
    let canonical_v16i8 = Ty::vector(crate::Scalar::I8, 16).map_or(0, |t| t.0);
    let len = cand.len();
    let mut read = 0usize;
    let mut write = 0usize;
    while read < len {
        let Some(&(slot, offset, first_ty)) = cand.get(read) else { break };
        let mut end = read + 1;
        while let Some(&(s2, o2, _)) = cand.get(end) {
            if s2 != slot || o2 != offset {
                break;
            }
            end += 1;
        }
        if let (2, Some(pi)) = (end - read, ptr_int) {
            let second_ty = cand.get(read + 1).map_or(0, |t| t.2);
            let is_pair = (first_ty == Ty::PTR.0 && second_ty == pi.0)
                || (first_ty == pi.0 && second_ty == Ty::PTR.0);
            if is_pair {
                set_at(cand, write, (slot, offset, Ty::PTR.0));
                write += 1;
                read = end;
                continue;
            }
        }
        if end - read >= 2
            && canonical_v16i8 != 0
            && (read..end).all(|idx| cand.get(idx).is_some_and(|t| is_native_vec128(Ty(t.2))))
        {
            set_at(cand, write, (slot, offset, canonical_v16i8));
            write += 1;
            read = end;
            continue;
        }
        for idx in read..end {
            if let Some(&item) = cand.get(idx) {
                set_at(cand, write, item);
                write += 1;
            }
        }
        read = end;
    }
    cand.truncate(write);
}

/// Finds the field index of `slot` at exact byte `offset` compatible with `ty`
/// (exact match, pointer-sized integer accessing canonical `Ty::PTR`, or native 128-bit vector
/// bitcast-compatible with another native 128-bit vector).
fn find_field_compat(
    fields: &[FieldRec],
    slot_fields: &[(u32, u32)],
    slot: u32,
    offset: i128,
    ty: Ty,
    ptr_int: Option<Ty>,
) -> Option<u32> {
    let (first, count) = slot_fields.get(to_idx(slot)).copied()?;
    let slice = fields.get(to_idx(first)..to_idx(first.saturating_add(count)))?;
    // Non-overlap leaves at most one canonical field at each offset.
    let idx = slice.partition_point(|rec| rec.offset < offset);
    let rec = slice.get(idx)?;
    (rec.offset == offset
        && (rec.ty == ty
            || (rec.ty == Ty::PTR && Some(ty) == ptr_int)
            || (is_native_vec128(rec.ty) && is_native_vec128(ty))))
        .then_some(first + to_u32(idx))
}

const MAX_COPY_PROP_ROUNDS: usize = 64;
const MAX_PROP_FIELDS: usize = 16_384;

/// Walk reachable blocks in reverse postorder (definitions before uses), then unreachable ones.
fn scan<'v, 'a, A: Allocator + Copy>(view: View<'v>, cfg: &Cfg<'_, A>, wave_alloc: Alloc<'a>) -> Result<Walk<'v, 'a>, SimplifyError> {
    let (n, blocks, slots) = (view.len(), view.blocks(), view.slots.len());
    let mut w = Walk {
        view,
        block: NONE,
        escapes: super::scratch_vec(0, wave_alloc),
        kept: super::scratch_filled(slots, false, wave_alloc),
        ptr_at: super::scratch_filled(n, NONE, wave_alloc),
        roots: pointer_roots(&view, wave_alloc),
        ptrs: super::scratch_vec(0, wave_alloc),
        accesses: super::scratch_vec(0, wave_alloc),
        access_of: super::scratch_filled(n, NONE, wave_alloc),
        block_acc: super::scratch_filled(blocks, (0u32, 0u32), wave_alloc),
    };
    // Keep tracking addresses so copies propagate this constraint to both slots.
    for (s, slot) in view.slots.iter().enumerate() {
        *w.kept.get_mut(s).ok_or_else(|| layout_error(0))? = is_shared_slot(slot);
    }
    for &b in cfg.inner.rpo.iter() {
        w.block = b;
        let start = to_u32(w.accesses.len());
        for at in view.block(Block(b)) {
            w.inst(at, true)?;
        }
        *w.block_acc.get_mut(to_idx(b)).ok_or_else(|| layout_error(0))? = (start, to_u32(w.accesses.len()));
    }
    for b in (0..to_u32(blocks)).filter(|&b| !cfg.reachable(b)) {
        for at in view.block(Block(b)) {
            w.inst(at, false)?;
        }
    }
    Ok(w)
}

/// Byte boundaries within a private slot. Cutting at *every* access endpoint makes the
/// existing per-field definition stamps a cumulative byte mask: each store stamps exactly
/// its pieces, each load uses only pieces still unstamped at that point. A later store
/// cannot retract an earlier upward-exposed read. No partial store reads the other pieces.
#[derive(Clone, Copy, Default)]
struct Cuts {
    boundaries: u128,
    store_or_word: u128,
    floats: u128,
    skip: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Split {
    Keep,
    Integer(u8),
    FloatPair,
}

fn split_accesses<A: Allocator + Copy>(
    scan: &Walk<'_, '_>,
    cfg: &Cfg<'_, A>,
    alloc: A,
    wave_alloc: Alloc<'_>,
) -> Result<Option<Func<A>>, SimplifyError> {
    let view = scan.view;
    let mut cuts = super::scratch_filled(view.slots.len(), Cuts::default(), wave_alloc);
    for a in scan.accesses.iter() {
        let s = to_idx(a.slot);
        let layout = cuts.get_mut(s).ok_or_else(|| layout_error(0))?;
        match a.kind {
            Kind::Reset => continue,
            Kind::Copy { src_slot, .. } => {
                layout.skip = true;
                cuts.get_mut(to_idx(src_slot)).ok_or_else(|| layout_error(0))?.skip = true;
                continue;
            }
            Kind::ZeroSet { .. } => {
                layout.skip = true;
                continue;
            }
            Kind::Load | Kind::Store { .. } => {}
        }
        let size = i128::from(view.slots.get(s).ok_or_else(|| layout_error(0))?.size);
        let width = bytes(a.ty, view.head.ptr_bits);
        if scan.kept.get(s).copied().ok_or_else(|| layout_error(0))? || size > 128 || a.offset < 0 || a.offset > size - width
            || !matches!(a.ty, Ty::I8 | Ty::I16 | Ty::I32 | Ty::I64 | Ty::F32)
        {
            layout.skip = true;
            continue;
        }
        let start = 1u128 << a.offset;
        let end = a.offset + width;
        let edges = start | if end < size { 1u128 << end } else { 0 };
        layout.boundaries |= edges;
        if matches!(a.kind, Kind::Store { .. }) || a.ty == Ty::I64 {
            layout.store_or_word |= edges;
        }
        if a.ty == Ty::F32 {
            layout.floats |= start;
        }
    }
    let interior = |a: &Access, mask: u128| {
        let width = bytes(a.ty, view.head.ptr_bits);
        let [low, ..] = ((mask >> a.offset) & ((1u128 << width) - 2)).to_le_bytes();
        low
    };
    if !scan.accesses.iter().any(|a| {
        let Some(layout) = cuts.get(to_idx(a.slot)) else { return false };
        !layout.skip && a.ty != Ty::NONE && interior(a, layout.boundaries) != 0
    }) {
        return Ok(None);
    }
    let loops = cfg.inner.loops(alloc);
    if loops.has_irreducible() {
        return Ok(None);
    }
    // Do not expand just the cold half of a layout which a loop-wide access
    // would still keep in memory. Narrow accesses in loops need no rewriting.
    for &b in cfg.inner.rpo.iter() {
        if loops.depth(b) == 0 {
            continue;
        }
        let (start, end) = scan.block_acc.get(to_idx(b)).copied().ok_or_else(|| layout_error(0))?;
        for a in scan.accesses.get(to_idx(start)..to_idx(end)).ok_or_else(|| layout_error(0))? {
            let layout = cuts.get_mut(to_idx(a.slot)).ok_or_else(|| layout_error(0))?;
            if !layout.skip && a.ty != Ty::NONE && (a.ty == Ty::I64 || interior(a, layout.boundaries) != 0) {
                layout.skip = true;
            }
        }
    }
    // Offset-four enum payloads and crossing words warrant arithmetic.
    // Leave isolated narrow projections of aligned variable words alone.
    let split_variable = |a: &Access, layout: &Cuts| {
        (a.ty == Ty::I64 && a.offset % 8 == 4) || interior(a, layout.store_or_word) != 0
    };
    // Storing unspecified bytes is legal. Splitting that store would observe
    // them with shifts and truncations, even if overwritten before any read.
    // Reject the whole layout before planning any of its narrower accesses.
    let mut defined = None;
    for a in scan.accesses.iter() {
        let value = match a.kind {
            Kind::Store { value, .. } => value,
            Kind::Load | Kind::Reset | Kind::Copy { .. } | Kind::ZeroSet { .. } => continue,
        };
        let layout = cuts.get_mut(to_idx(a.slot)).ok_or_else(|| layout_error(0))?;
        if layout.skip || layout.floats != 0 || interior(a, layout.boundaries) == 0
            || constant(&view, value).is_some()
        {
            continue;
        }
        if split_variable(a, layout) {
            let facts = defined.get_or_insert_with(|| {
                super::stream_fusion::known_defined(&view, |b| !cfg.preds_of(to_u32(b)).is_empty(), wave_alloc)
            });
            if facts.get(to_idx(value)) != Some(&true) {
                layout.skip = true;
            }
        }
    }
    let n = view.len();
    let mut plan = super::scratch_filled(n, Split::Keep, wave_alloc);
    let mut uses: GuardedVec<'_, u8> = super::scratch_vec(0, wave_alloc);
    let mut outside: GuardedVec<'_, bool> = super::scratch_vec(0, wave_alloc);
    if cuts.iter().any(|c| !c.skip && c.floats != 0) {
        uses = super::scratch_filled(n, 0u8, wave_alloc);
        outside = super::scratch_filled(n, false, wave_alloc);
        for b in 0..view.blocks() {
            let cold = cfg.reachable(to_u32(b)) && loops.depth(to_u32(b)) == 0;
            for at in view.block(Block(to_u32(b))) {
                *outside.get_mut(at).ok_or_else(|| layout_error(0))? = cold;
                each_value(&view, at, |_, v| {
                    let Some(count) = uses.get_mut(to_idx(v)) else { return };
                    *count = count.saturating_add(1);
                })?;
            }
        }
    }
    // An external read stays at its original site. Only split stores to
    // private, in-bounds slots: a fault on the upper half of an external
    // store could otherwise leave a visible write to the lower half.
    let endpoint = |at: usize| -> Option<(Option<u32>, bool)> {
        let mut o = view.operands(at);
        if view.op(at) == Op::Store {
            o.value();
        }
        let ptr = o.value().0;
        o.offset().checked_add(4)?;
        let Some(a) = scan.accesses.get(to_idx(scan.access_of.get(at).copied()?)) else {
            return (view.op(at) == Op::Load && scan.roots.get(to_idx(ptr)).copied()? == NONE).then_some((None, false));
        };
        let layout = cuts.get(to_idx(a.slot)).copied()?;
        if layout.skip {
            return None;
        }
        let floats = (layout.floats >> a.offset) & 0xff;
        let pair = floats == 0x11;
        if (floats != 0 && !pair) || interior(a, layout.boundaries) & !0x10 != 0 {
            return None;
        }
        Some((Some(a.slot), pair))
    };
    for &b in cfg.inner.rpo.iter() {
        if loops.depth(b) != 0 {
            continue;
        }
        for at in view.block(Block(b)) {
            if view.op(at) == Op::Store && !outside.is_empty() && !view.flags(at).contains(Flags::VOLATILE) {
                let load = to_idx(view.operands(at).value().0);
                if view.op(load) == Op::Load && Ty(view.tys.get(load).copied().ok_or_else(|| layout_error(0))?) == Ty::I64
                    && outside.get(load).copied().ok_or_else(|| layout_error(0))? && uses.get(load).copied().ok_or_else(|| layout_error(0))? == 1 && !view.flags(load).contains(Flags::VOLATILE)
                {
                    if let (Some((src, src_pair)), Some((dst, dst_pair))) = (endpoint(load), endpoint(at)) {
                        if src != dst && (src_pair || dst_pair) {
                            *plan.get_mut(load).ok_or_else(|| layout_error(0))? = Split::FloatPair;
                            *plan.get_mut(at).ok_or_else(|| layout_error(0))? = Split::FloatPair;
                            continue;
                        }
                    }
                }
            }
            let Some(a) = scan.accesses.get(to_idx(scan.access_of.get(at).copied().ok_or_else(|| layout_error(0))?)) else { continue };
            let layout = cuts.get(to_idx(a.slot)).copied().ok_or_else(|| layout_error(0))?;
            if layout.skip || layout.floats != 0 || plan.get(at).copied().ok_or_else(|| layout_error(0))? != Split::Keep {
                continue;
            }
            let mask = interior(a, layout.boundaries);
            if mask == 0 {
                continue;
            }
            let mut o = view.operands(at);
            if view.op(at) == Op::Store {
                let value = o.value().0;
                if !split_variable(a, &layout) && constant(&view, value).is_none() {
                    continue;
                }
            }
            o.value();
            let Ok(width) = i32::try_from(bytes(a.ty, view.head.ptr_bits)) else { return Err(layout_error(at)) };
            let last = width - 1;
            if o.offset().checked_add(last).is_some() {
                *plan.get_mut(at).ok_or_else(|| layout_error(0))? = Split::Integer(mask);
            }
        }
    }
    if plan.iter().all(|&p| p == Split::Keep) {
        return Ok(None);
    }
    emit_splits(&view, &plan, alloc).map(Some)
}

fn find<'a, A: Allocator + Copy>(w: Walk<'_, 'a>, cfg: &Cfg<'_, A>, wave_alloc: Alloc<'a>) -> Result<Found<'a>, SimplifyError> {
    let input = w.view;
    let view = &input;
    let slots = view.slots.len();
    let Walk { mut kept, mut accesses, access_of, escapes, ptr_at: mut ptr_slot, ptrs, block_acc, .. } = w;
    for row in ptr_slot.iter_mut() {
        if *row != NONE {
            *row = ptrs.get(to_idx(*row)).ok_or_else(|| layout_error(0))?.0;
        }
    }
    let copy_roots = if accesses.iter().any(|a| matches!(a.kind, Kind::Copy { .. })) {
        copy_components(slots, &accesses, wave_alloc)
    } else {
        super::scratch_vec(0, wave_alloc)
    };
    propagate_kept_copies(&mut kept, &copy_roots);

    // Direct scalar fields `(slot, offset, ty)` of slots not kept, plus copy/zeroset presence.
    let mut cand: GuardedVec<'_, (u32, i128, u16)> = super::scratch_vec(0, wave_alloc);
    let mut any_copy = false;
    let mut any_zeroset = false;
    for access in accesses.iter() {
        if kept.get(to_idx(access.slot)).copied().unwrap_or(true) {
            continue;
        }
        match access.kind {
            Kind::Load | Kind::Store { .. } => {
                let size = bytes(access.ty, view.head.ptr_bits);
                let slot_size = view.slots.get(to_idx(access.slot)).map_or(0, |s| i128::from(s.size));
                if access.offset < 0 || access.offset > slot_size - size {
                    if let Some(flag) = kept.get_mut(to_idx(access.slot)) {
                        *flag = true;
                    }
                } else {
                    cand.push((access.slot, access.offset, access.ty.0));
                }
            }
            Kind::Copy { .. } => any_copy = true,
            Kind::ZeroSet { .. } => any_zeroset = true,
            Kind::Reset => {}
        }
    }
    cand.sort_unstable();
    cand.dedup();

    // Propagate scalar field layouts bidirectionally across slot-to-slot `Copy` accesses.
    if any_copy {
        let mut converged = false;
        let mut new_fields = blaze_own::LinearGuard::new(
            with alloc = wave_alloc { blaze_own::cap::Vec::new() },
            move |v: blaze_own::cap::Vec<(u32, i128, u16)>| with alloc = wave_alloc { v.free() },
        );
        'rounds: for _ in 0..MAX_COPY_PROP_ROUNDS {
            propagate_kept_copies(&mut kept, &copy_roots);
            new_fields.clear();
            for access in accesses.iter() {
                let Kind::Copy { src_slot, src_offset, len } = access.kind else { continue };
                let dst_slot = access.slot;
                let dst_offset = access.offset;
                if kept.get(to_idx(dst_slot)).copied().unwrap_or(true)
                    || kept.get(to_idx(src_slot)).copied().unwrap_or(true)
                {
                    continue;
                }
                // Both byte ranges were checked in Walk::operand. Mapping
                // a contained field preserves its size and relative offset.
                for (from, start, to, dest) in [
                    (src_slot, src_offset, dst_slot, dst_offset),
                    (dst_slot, dst_offset, src_slot, src_offset),
                ] {
                    let end = start + len;
                    for &(_, offset, ty) in candidates_in(&cand, from, start, end, view.head.ptr_bits) {
                        let field_end = offset + bytes(Ty(ty), view.head.ptr_bits);
                        if field_end <= start {
                            continue;
                        }
                        if offset < start || field_end > end {
                            *kept.get_mut(to_idx(from)).ok_or_else(|| layout_error(0))? = true;
                            *kept.get_mut(to_idx(to)).ok_or_else(|| layout_error(0))? = true;
                            break;
                        }
                        let mapped = dest + (offset - start);
                        if cand.binary_search(&(to, mapped, ty)).is_err() {
                            if new_fields.len() >= MAX_PROP_FIELDS {
                                break 'rounds;
                            }
                            with alloc = wave_alloc { new_fields.push((to, mapped, ty)) };
                        }
                    }
                }
            }
            let before = cand.len();
            with alloc = wave_alloc { cand.extend_from_slice(&new_fields) };
            cand.sort_unstable();
            cand.dedup();
            if cand.len() > MAX_PROP_FIELDS {
                break;
            }
            if cand.len() == before {
                converged = true;
                break;
            }
        }
        if !converged {
            for access in accesses.iter() {
                if let Kind::Copy { src_slot, .. } = access.kind {
                    if let Some(flag) = kept.get_mut(to_idx(access.slot)) {
                        *flag = true;
                    }
                    if let Some(flag) = kept.get_mut(to_idx(src_slot)) {
                        *flag = true;
                    }
                }
            }
        }
    }

    // Coalesce same-offset `Ty::PTR` <-> pointer-sized integer accesses to canonical `Ty::PTR`.
    let ptr_int = ptr_int_ty(view.head.ptr_bits);
    coalesce_ptr_pun_candidates(&mut cand, ptr_int);

    // A raw integer store does not select an exposed provenance. Only the
    // zero niche has a known pointer representation. Check the final layout
    // because a copy can introduce a pointer reader in another slot.
    for access in accesses.iter() {
        if let Kind::Store { value, .. } = access.kind {
            if Some(access.ty) == ptr_int
                && cand.binary_search(&(access.slot, access.offset, Ty::PTR.0)).is_ok()
                && constant(view, value) != Some(0)
            {
                *kept.get_mut(to_idx(access.slot)).ok_or_else(|| layout_error(0))? = true;
            }
        }
    }

    // A slot whose fields leave it, or overlap without being the same field, is kept.
    let mut last: Option<(u32, i128, u16, i128)> = None;
    for &(slot, offset, ty_raw) in cand.iter() {
        let size = bytes(Ty(ty_raw), view.head.ptr_bits);
        let end = offset + size;
        let slot_size = view.slots.get(to_idx(slot)).map_or(0, |s| i128::from(s.size));
        if offset < 0 || end > slot_size {
            if let Some(flag) = kept.get_mut(to_idx(slot)) {
                *flag = true;
            }
        }
        last = match last {
            Some((prev_slot, prev_off, prev_ty, reach)) if prev_slot == slot => {
                if (prev_off, prev_ty) != (offset, ty_raw) && reach > offset {
                    if let Some(flag) = kept.get_mut(to_idx(slot)) {
                        *flag = true;
                    }
                }
                Some((slot, offset, ty_raw, reach.max(end)))
            }
            Some(_) | None => Some((slot, offset, ty_raw, end)),
        };
    }

    // A `ZeroSet` that straddles any field, or touches a non-zeroable field, keeps its slot.
    if any_zeroset {
        let mut nonzeroable = super::scratch_vec(0, wave_alloc);
        index_nonzeroable(&cand, &mut nonzeroable);
        for access in accesses.iter() {
            let Kind::ZeroSet { len } = access.kind else { continue };
            let slot = access.slot;
            if kept.get(to_idx(slot)).copied().unwrap_or(true) {
                continue;
            }
            let start = access.offset;
            if invalid_zero_set(&cand, &nonzeroable, slot, start, start + len, view.head.ptr_bits) {
                *kept.get_mut(to_idx(slot)).ok_or_else(|| layout_error(0))? = true;
            }
        }
    }
    propagate_kept_copies(&mut kept, &copy_roots);

    // The fields of the slots not kept, in (slot, offset, type) order.
    let mut fields = super::scratch_vec(0, wave_alloc);
    let mut slot_fields = super::scratch_filled(slots, (0u32, 0u32), wave_alloc);
    for &(slot, offset, ty_raw) in cand.iter() {
        if kept.get(to_idx(slot)).copied().unwrap_or(true) {
            continue;
        }
        if let Some(sf) = slot_fields.get_mut(to_idx(slot)) {
            if sf.1 == 0 {
                sf.0 = to_u32(fields.len());
            }
            sf.1 += 1;
        }
        fields.push(FieldRec { slot, offset, ty: Ty(ty_raw) });
    }
    for access in accesses.iter_mut() {
        if kept.get(to_idx(access.slot)).copied().unwrap_or(true) {
            continue;
        }
        if matches!(access.kind, Kind::Load | Kind::Store { .. }) {
            if let Some(f) =
                find_field_compat(&fields, &slot_fields, access.slot, access.offset, access.ty, ptr_int)
            {
                access.field = f;
            }
        }
    }
    let mut found = Found {
        copy_roots, kept, accesses, block_acc, access_of, fields, slot_fields, ptr_slot, partial: super::scratch_vec(0, wave_alloc),
    };
    if !escapes.is_empty() {
        found.plan_regions(view, cfg, &escapes, wave_alloc)?;
    }
    Ok(found)
}

/// Bound CFG walks for address-taken locals, plus function/slot store-back
/// budgets matching forge-opt so macro-generated functions cannot explode regalloc.
const MAX_REGIONS: usize = 64;
const MAX_STORE_BACKS: usize = 4096;
const MAX_STORE_BACKS_PER_INST: usize = 16;
const MAX_SLOT_STORE_BACKS: usize = 32;

/// Exact-width writeback check: every partially-promoted field spilled on an
/// escape-frontier edge must match the physical byte width of its `Op::Store`
/// (`bytes(ty) == end - offset`, non-zero exact width — never a rounded-up
/// container that could clobber adjacent fields) and fit in an `i32` offset.
#[inline]
fn exact_writeback_width(offset: i128, end: i128, ty: Ty, ptr_bits: u32) -> bool {
    let width = bytes(ty, ptr_bits);
    let bits = i128::from(ty.bits(ptr_bits));
    width > 0
        && width == end - offset
        && (bits == width * 8 || ty == Ty::I1)
        && i32::try_from(offset).is_ok()
}

struct Region<'a> {
    slot: u32,
    escaped: GuardedVec<'a, bool>,
    boundary: GuardedVec<'a, bool>,
}

struct PlannedRegion<'a> {
    region: Region<'a>,
    fields: GuardedVec<'a, FieldRec>,
    store_backs: usize,
}

impl<'a> Found<'a> {
    fn plan_regions<A: Allocator + Copy>(
        &mut self,
        view: &View<'_>,
        cfg: &Cfg<'_, A>,
        escapes: &[(u32, u32)],
        wave_alloc: Alloc<'a>,
    ) -> Result<(), SimplifyError> {
        let mut candidates = super::scratch_filled(view.slots.len(), false, wave_alloc);
        // RPO starts at entry. Let its escapes veto every later candidate.
        for &(slot, b) in escapes.iter().rev() {
            *candidates.get_mut(to_idx(slot)).ok_or_else(|| layout_error(0))? = b != 0;
        }
        // Copy partners must agree on promotion. Leave bulk operations to full SROA.
        for a in self.accesses.iter() {
            if let Kind::Copy { src_slot, .. } = a.kind {
                *candidates.get_mut(to_idx(src_slot)).ok_or_else(|| layout_error(0))? = false;
                *candidates.get_mut(to_idx(a.slot)).ok_or_else(|| layout_error(0))? = false;
            }
        }
        let mut planned: GuardedVec<'_, PlannedRegion<'a>> = super::scratch_vec(0, wave_alloc);
        let mut total_store_backs = 0usize;
        for (s, _) in candidates.iter().enumerate().filter(|&(_, &yes)| yes).take(MAX_REGIONS) {
            let slot = to_u32(s);
            if is_shared_slot(view.slots.get(s).ok_or_else(|| layout_error(0))?) {
                continue;
            }
            let mut escaped = super::scratch_filled(view.blocks(), false, wave_alloc);
            let mut work = super::scratch_vec(0, wave_alloc);
            for &(other, b) in escapes {
                if slot == other && !escaped.get(to_idx(b)).copied().ok_or_else(|| layout_error(0))? {
                    *escaped.get_mut(to_idx(b)).ok_or_else(|| layout_error(0))? = true;
                    work.push(b);
                }
            }
            while let Some(b) = work.pop() {
                for &to in cfg.inner.succs(b) {
                    if !escaped.get(to_idx(to)).copied().ok_or_else(|| layout_error(0))? {
                        *escaped.get_mut(to_idx(to)).ok_or_else(|| layout_error(0))? = true;
                        work.push(to);
                    }
                }
            }
            if escaped.get(0).copied().ok_or_else(|| layout_error(0))? {
                continue;
            }
            let mut boundary = super::scratch_filled(view.blocks(), false, wave_alloc);
            let mut boundary_edges = 0usize;
            let mut supported = true;
            for &b in cfg.inner.rpo.iter() {
                if !escaped.get(to_idx(b)).copied().ok_or_else(|| layout_error(0))? {
                    each_edge(view, view.terminator(Block(b)), |to, plain| {
                        if escaped.get(to_idx(to)).copied().ok_or_else(|| layout_error(0))? {
                            *boundary.get_mut(to_idx(b)).ok_or_else(|| layout_error(0))? = true;
                            boundary_edges = boundary_edges.saturating_add(1);
                            supported &= plain && matches!(view.block_kind(Block(to)),
                                crate::BlockKind::Normal | crate::BlockKind::Cold);
                        }
                        Ok(())
                    })?;
                }
            }
            if !supported || boundary_edges == 0 {
                continue;
            }
            let region = Region { slot, escaped, boundary };
            if let Some(fields) = self.scalar_prefix(view, cfg, &region, wave_alloc) {
                let store_backs = boundary_edges.saturating_mul(fields.len());
                total_store_backs = total_store_backs.saturating_add(store_backs);
                planned.push(PlannedRegion { region, fields, store_backs });
            }
        }
        let budget = MAX_STORE_BACKS.max(MAX_STORE_BACKS_PER_INST.saturating_mul(view.len()));
        let over_budget = total_store_backs > budget;
        let mut accepted_store_backs = 0usize;
        planned.reverse();
        while let Some(plan) = planned.pop() {
            if (over_budget && plan.store_backs > MAX_SLOT_STORE_BACKS)
                || accepted_store_backs.saturating_add(plan.store_backs) > budget
            {
                continue;
            }
            accepted_store_backs = accepted_store_backs.saturating_add(plan.store_backs);
            let slot = plan.region.slot;
            let first = to_u32(self.fields.len());
            let count = to_u32(plan.fields.len());
            *self.slot_fields.get_mut(to_idx(slot)).ok_or_else(|| layout_error(0))? = (first, count);
            with alloc = wave_alloc { self.fields.extend_from_slice(&plan.fields) };
            for &b in cfg.inner.rpo.iter() {
                if plan.region.escaped.get(to_idx(b)).copied().ok_or_else(|| layout_error(0))? {
                    continue;
                }
                let (start, end) = self.block_acc.get(to_idx(b)).copied().ok_or_else(|| layout_error(0))?;
                for a in self.accesses.get_mut(to_idx(start)..to_idx(end)).ok_or_else(|| layout_error(0))? {
                    if a.slot == slot && matches!(a.kind, Kind::Load | Kind::Store { .. }) {
                        let Ok(index) = plan.fields.binary_search_by_key(&a.offset, |f| f.offset) else {
                            return Err(SimplifyError::Refused { inst: 0, what: "missing partial slot field" });
                        };
                        a.field = first + to_u32(index);
                    }
                }
            }
            *self.kept.get_mut(to_idx(slot)).ok_or_else(|| layout_error(0))? = false;
            self.partial.push(plan.region);
        }
        Ok(())
    }

    /// Discover only fields accessed before escape. Prove definite initialization
    /// by walking paths from entry up to their first store of each field. No such
    /// path may reach a load or a boundary. This also checks zero-trip exits.
    fn scalar_prefix<A: Allocator + Copy>(&self, view: &View<'_>, cfg: &Cfg<'_, A>, r: &Region<'_>, wave_alloc: Alloc<'a>) -> Option<GuardedVec<'a, FieldRec>> {
        let slot = r.slot;
        let size = i128::from(view.slots.get(to_idx(slot))?.size);
        let mut fields: GuardedVec<'_, FieldRec> = super::scratch_vec(0, wave_alloc);
        let mut accesses = 0usize;
        for &b in cfg.inner.rpo.iter() {
            if r.escaped.get(to_idx(b)).copied()? {
                continue;
            }
            let (start, end) = self.block_acc.get(to_idx(b)).copied()?;
            for a in self.accesses.get(to_idx(start)..to_idx(end))? {
                if a.slot != slot {
                    continue;
                }
                match a.kind {
                    Kind::Reset if b == 0 && accesses == 0 => continue,
                    Kind::Reset | Kind::Copy { .. } | Kind::ZeroSet { .. } => return None,
                    Kind::Load | Kind::Store { .. } => {}
                }
                accesses += 1;
                let offset = a.offset;
                let ty = a.ty;
                let limit = offset.checked_add(bytes(ty, view.head.ptr_bits))?;
                if !ty.is_scalar()
                    || offset < 0
                    || limit > size
                    || !exact_writeback_width(offset, limit, ty, view.head.ptr_bits)
                {
                    return None;
                }
                let mut index = fields.len();
                for (i, f) in fields.iter().enumerate() {
                    if offset == f.offset && ty == f.ty {
                        index = i;
                        break;
                    }
                    if offset < f.offset + bytes(f.ty, view.head.ptr_bits) && f.offset < limit {
                        return None;
                    }
                }
                if index == fields.len() {
                    if index == MAX_SLOT_PHI_FIELDS {
                        return None;
                    }
                    fields.push(FieldRec { slot, offset, ty });
                }
            }
        }
        if accesses <= fields.len() {
            return None;
        }
        let mut seen = super::scratch_filled(view.blocks(), NONE, wave_alloc);
        let mut work = super::scratch_vec(0, wave_alloc);
        for (fi, f) in fields.iter().enumerate() {
            let tag = to_u32(fi);
            work.push(0u32);
            *seen.get_mut(0)? = tag;
            'path: while let Some(b) = work.pop() {
                let (start, end) = self.block_acc.get(to_idx(b)).copied()?;
                for a in self.accesses.get(to_idx(start)..to_idx(end))? {
                    if a.slot == slot && a.offset == f.offset && a.ty == f.ty {
                        if matches!(a.kind, Kind::Store { .. }) {
                            continue 'path;
                        }
                        return None;
                    }
                }
                if r.boundary.get(to_idx(b)).copied()? {
                    return None;
                }
                for &to in cfg.inner.succs(b) {
                    if seen.get(to_idx(to)).copied()? != tag {
                        *seen.get_mut(to_idx(to))? = tag;
                        work.push(to);
                    }
                }
            }
        }
        fields.sort_unstable_by_key(|field| field.offset);
        Some(fields)
    }
}

/// The new block parameters: per block, `field[start[b]..start[b + 1]]`, by rising field.
struct Phis<'a> {
    start: GuardedVec<'a, u32>,
    field: GuardedVec<'a, u32>,
}

impl<'a> Phis<'a> {
    fn of(&self, b: u32) -> Result<core::ops::Range<u32>, SimplifyError> {
        let i = to_idx(b);
        let start = self.start.get(i).copied().ok_or_else(|| layout_error(0))?;
        let end = self.start.get(i + 1).copied().ok_or_else(|| layout_error(0))?;
        Ok(start..end)
    }
}

/// Places each field's parameters at the iterated dominance frontier of its defining blocks,
/// where the field is live; keeps the slot of a field that would need one where an edge
/// carries no arguments.
fn place<'a, A: Allocator + Copy>(view: &View<'_>, cfg: &Cfg<'_, A>, found: &mut Found<'_>, wave_alloc: Alloc<'a>) -> Result<Phis<'a>, SimplifyError> {
    let blocks = view.blocks();
    let nfields = found.fields.len();
    // Defining blocks and blocks reading a field before writing it, as (field, block).
    let mut defs: GuardedVec<'_, (u32, u32)> = super::scratch_vec(0, wave_alloc);
    let mut uses: GuardedVec<'_, (u32, u32)> = super::scratch_vec(0, wave_alloc);
    let mut stamp = super::scratch_filled(nfields, NONE, wave_alloc);
    // A lifetime reset defines the entire slot. Keep one stamp per slot,
    // and test its block only when a field is actually live on an edge.
    let mut reset_stamp = super::scratch_filled(found.slot_fields.len(), NONE, wave_alloc);
    let mut resets: GuardedVec<'_, (u32, u32)> = super::scratch_vec(0, wave_alloc);
    for &b in cfg.inner.rpo.iter() {
        let (start, end) = found.block_acc.get(to_idx(b)).copied().ok_or_else(|| layout_error(0))?;
        for access in found.accesses.get(to_idx(start)..to_idx(end)).ok_or_else(|| layout_error(0))? {
            if !found.promotes(access.slot, b) {
                continue;
            }
            match access.kind {
                Kind::Load => {
                    if stamp.get(to_idx(access.field)).copied().ok_or_else(|| layout_error(0))? != b && reset_stamp.get(to_idx(access.slot)).copied().ok_or_else(|| layout_error(0))? != b {
                        uses.push((access.field, b));
                    }
                }
                Kind::Store { .. } => {
                    *stamp.get_mut(to_idx(access.field)).ok_or_else(|| layout_error(0))? = b;
                    defs.push((access.field, b));
                }
                Kind::Reset => {
                    if reset_stamp.get(to_idx(access.slot)).copied().ok_or_else(|| layout_error(0))? != b {
                        *reset_stamp.get_mut(to_idx(access.slot)).ok_or_else(|| layout_error(0))? = b;
                        resets.push((access.slot, b));
                    }
                }
                Kind::Copy { len, .. } | Kind::ZeroSet { len } => {
                    // Read before writing, including overlapping self-moves.
                    if let Kind::Copy { src_slot, src_offset, .. } = access.kind {
                        if reset_stamp.get(to_idx(src_slot)).copied().ok_or_else(|| layout_error(0))? != b {
                            for f in found.fields_in(src_slot, src_offset, len)? {
                                if stamp.get(to_idx(f)).copied().ok_or_else(|| layout_error(0))? != b {
                                    uses.push((f, b));
                                }
                            }
                        }
                    }
                    if reset_stamp.get(to_idx(access.slot)).copied().ok_or_else(|| layout_error(0))? != b {
                        for f in found.fields_in(access.slot, access.offset, len)? {
                            if stamp.get(to_idx(f)).copied().ok_or_else(|| layout_error(0))? != b {
                                *stamp.get_mut(to_idx(f)).ok_or_else(|| layout_error(0))? = b;
                                defs.push((f, b));
                            }
                        }
                    }
                }
            }
        }
        // An edge store reads the value after the last instruction of its predecessor.
        for region in found.partial.iter() {
            if !region.boundary.get(to_idx(b)).copied().ok_or_else(|| layout_error(0))? {
                continue;
            }
            for f in found.fields_of(region.slot) {
                if stamp.get(to_idx(f)).copied().ok_or_else(|| layout_error(0))? != b && reset_stamp.get(to_idx(region.slot)).copied().ok_or_else(|| layout_error(0))? != b {
                    uses.push((f, b));
                }
            }
        }
    }
    resets.sort_unstable();
    defs.sort_unstable();
    defs.dedup();
    uses.sort_unstable();
    uses.dedup();
    // Pruned iterated dominance frontier. Only definitions feeding live edges become
    // roots. Deepest first, each root claims its part of the live CFG once per field.
    use core::cmp::Reverse;
    let mut roots = blaze_own::LinearGuard::new(
        blaze_own::cap::Heap4::new(),
        move |q: blaze_own::cap::Heap4<(Reverse<u32>, u32)>| with alloc = wave_alloc { q.free() },
    );
    let mut def_mark = super::scratch_filled(blocks, NONE, wave_alloc);
    // (field, first live outgoing edge). Index the live edges as we walk backwards
    // so a wide switch doesn't scan all its dead arms again for each field. Each
    // live-in block is popped once, so these indices fit the CFG's u32 edge space.
    let mut live = super::scratch_filled(blocks, (NONE, NONE), wave_alloc);
    let mut edges = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<(u32, u32)>| with alloc = wave_alloc { v.free() },
    );
    let (mut work_mark, mut phi_mark) = (super::scratch_filled(blocks, NONE, wave_alloc), super::scratch_filled(blocks, NONE, wave_alloc));
    let mut work = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
    );
    let mut placed: GuardedVec<'_, (u32, u32)> = super::scratch_vec(0, wave_alloc);
    let (mut d, mut u) = (0, 0);
    for f in 0..to_u32(nfields) {
        edges.clear();
        let slot = found.fields.get(to_idx(f)).ok_or_else(|| layout_error(0))?.slot;
        while d < defs.len() && defs.get(d).ok_or_else(|| layout_error(0))?.0 == f {
            *def_mark.get_mut(to_idx(defs.get(d).ok_or_else(|| layout_error(0))?.1)).ok_or_else(|| layout_error(0))? = f;
            d += 1;
        }
        while u < uses.len() && uses.get(u).ok_or_else(|| layout_error(0))?.0 == f {
            let b = uses.get(u).ok_or_else(|| layout_error(0))?.1;
            *live.get_mut(to_idx(b)).ok_or_else(|| layout_error(0))? = (f, NONE);
            with alloc = wave_alloc { work.push(b) };
            u += 1;
        }
        // Even a live-in predecessor can redefine the field after its first read.
        // A reset kills all fields in its slot, queried only on the live slice.
        while let Some(b) = work.pop() {
            for &p in cfg.preds_of(b) {
                let i = to_idx(p);
                let (tag, head) = live.get(i).copied().ok_or_else(|| layout_error(0))?;
                let next = if tag == f { head } else { NONE };
                *live.get_mut(i).ok_or_else(|| layout_error(0))? = (f, to_u32(edges.len()));
                with alloc = wave_alloc { edges.push((b, next)) };
                if next == NONE {
                    if def_mark.get(i).copied().ok_or_else(|| layout_error(0))? == f || resets.binary_search(&(slot, p)).is_ok() {
                        *work_mark.get_mut(i).ok_or_else(|| layout_error(0))? = f;
                        with alloc = wave_alloc { roots.push((Reverse(cfg.inner.dom_level(p)), p)) };
                    } else if tag != f {
                        with alloc = wave_alloc { work.push(p) };
                    }
                }
            }
        }
        while let Some((Reverse(level), root)) = roots.pop() {
            with alloc = wave_alloc { work.push(root) };
            while let Some(x) = work.pop() {
                // The root dominates x. Since idom(y) dominates x for any edge x -> y
                // (y != entry), y is strictly under the root iff its level is deeper.
                // Exits and backedges to the root itself therefore need a parameter.
                let mut edge = live.get(to_idx(x)).ok_or_else(|| layout_error(0))?.1;
                while edge != NONE {
                    let (y, next) = edges.get(to_idx(edge)).copied().ok_or_else(|| layout_error(0))?;
                    edge = next;
                    let i = to_idx(y);
                    if y == 0 {
                        continue;
                    }
                    let depth = cfg.inner.dom_level(y);
                    if depth <= level {
                        if phi_mark.get(i).copied().ok_or_else(|| layout_error(0))? != f {
                            *phi_mark.get_mut(i).ok_or_else(|| layout_error(0))? = f;
                            placed.push((y, f));
                            if work_mark.get(i).copied().ok_or_else(|| layout_error(0))? != f {
                                *work_mark.get_mut(i).ok_or_else(|| layout_error(0))? = f;
                                with alloc = wave_alloc { roots.push((Reverse(depth), y)) };
                            }
                        }
                    } else if work_mark.get(i).copied().ok_or_else(|| layout_error(0))? != f {
                        *work_mark.get_mut(i).ok_or_else(|| layout_error(0))? = f;
                        with alloc = wave_alloc { work.push(y) };
                    }
                }
            }
        }
    }
    // A parameter where an edge carries no arguments keeps the field's slot.
    for &(y, f) in placed.iter() {
        if !cfg.plain_only.get(to_idx(y)).copied().ok_or_else(|| layout_error(0))? {
            let slot = found.fields.get(to_idx(f)).ok_or_else(|| layout_error(0))?.slot;
            *found.kept.get_mut(to_idx(slot)).ok_or_else(|| layout_error(0))? = true;
        }
    }
    propagate_kept_copies(&mut found.kept, &found.copy_roots);
    placed.retain_mut(|&mut (_, f)| found.fields.get(to_idx(f)).is_some_and(|field| {
        !found.kept.get(to_idx(field.slot)).copied().unwrap_or(true)
    }));
    placed.sort_unstable();
    let mut start = super::scratch_filled(blocks + 1, 0u32, wave_alloc);
    for &(y, _) in placed.iter() {
        let count = start.get_mut(to_idx(y) + 1).ok_or_else(|| layout_error(0))?;
        *count = count.checked_add(1).ok_or_else(|| layout_error(0))?;
    }
    for b in 0..blocks {
        let prev = at_u32(&start, b);
        let next = start.get_mut(b + 1).ok_or_else(|| layout_error(0))?;
        *next = next.checked_add(prev).ok_or_else(|| layout_error(0))?;
    }
    let mut field = super::scratch_vec(placed.len(), wave_alloc);
    for &(_, f) in placed.iter() {
        field.push(f);
    }
    Ok(Phis { start, field })
}

/// What reaches a load or an edge: the input's value, a new parameter, zero bytes, or nothing written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Def {
    Undef,
    Zero,
    Old(u32),
    Phi(u32),
}

/// A reset advances one slot generation. A field written before it reads
/// as undefined. Both changes are scoped to the current dominator path.
enum Undo {
    Field(u32, (u32, Def)),
    Reset(u32, u32),
}

struct Reaching<'a> {
    fields: GuardedVec<'a, (u32, Def)>,
    generation: GuardedVec<'a, u32>,
    undo: GuardedVec<'a, Undo>,
}

impl<'a> Reaching<'a> {
    fn read(&self, slot: u32, field: u32) -> Result<Def, SimplifyError> {
        let &(generation, value) = self.fields.get(to_idx(field)).ok_or_else(|| layout_error(0))?;
        let &active = self.generation.get(to_idx(slot)).ok_or_else(|| layout_error(0))?;
        Ok(if generation == active { value } else { Def::Undef })
    }

    fn write(&mut self, slot: u32, field: u32, value: Def) -> Result<(), SimplifyError> {
        let current = self.fields.get_mut(to_idx(field)).ok_or_else(|| layout_error(0))?;
        let &generation = self.generation.get(to_idx(slot)).ok_or_else(|| layout_error(0))?;
        self.undo.push(Undo::Field(field, *current));
        *current = (generation, value);
        Ok(())
    }

    fn reset(&mut self, slot: u32) -> Result<(), SimplifyError> {
        let generation = self.generation.get_mut(to_idx(slot)).ok_or_else(|| layout_error(0))?;
        self.undo.push(Undo::Reset(slot, *generation));
        // Each reset has a unique instruction on the active path.
        *generation = generation.checked_add(1).ok_or_else(|| layout_error(0))?;
        Ok(())
    }

    fn restore(&mut self, mark: usize) {
        while self.undo.len() > mark {
            match self.undo.pop() {
                Some(Undo::Field(field, old)) => set_at(&mut self.fields, to_idx(field), old),
                Some(Undo::Reset(slot, old)) => set_at(&mut self.generation, to_idx(slot), old),
                None => break,
            }
        }
    }
}

struct Renamed<'a> {
    writebacks: GuardedVec<'a, (u32, u32, Def)>,
    /// Per access: for a load, what it reads.
    load_def: GuardedVec<'a, Def>,
    /// The new arguments of every plain edge of every reached block, in operand order.
    edge_args: GuardedVec<'a, Def>,
    /// Per block: where its terminator's new arguments start in `edge_args`; [`NONE`] for an
    /// unreachable block, whose new arguments are undefined.
    edge_at: GuardedVec<'a, u32>,
}

/// One walk down the dominator tree, an explicit stack and an undo log of field values.
fn rename<'a, A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &Cfg<'_, A>,
    found: &Found<'_>,
    phis: &Phis<'_>,
    plant: Plant,
    wave_alloc: Alloc<'a>,
) -> Result<Renamed<'a>, SimplifyError> {
    let blocks = view.blocks();
    let mut cur = Reaching {
        fields: super::scratch_filled(found.fields.len(), (0, Def::Undef), wave_alloc),
        generation: super::scratch_filled(found.slot_fields.len(), 0, wave_alloc),
        undo: super::scratch_vec(0, wave_alloc),
    };
    let mut copy_snap = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<(u32, Def)>| with alloc = wave_alloc { v.free() },
    );
    let mut load_def = super::scratch_filled(found.accesses.len(), Def::Undef, wave_alloc);
    let mut edge_args = super::scratch_vec(0, wave_alloc);
    let mut edge_at = super::scratch_filled(blocks, NONE, wave_alloc);
    let mut writebacks = super::scratch_vec(0, wave_alloc);
    // (block, undo length at its entry, its next child).
    let mut stack = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<(u32, usize, u32)>| with alloc = wave_alloc { v.free() },
    );
    let mut enter = if blocks > 0 { Some(0u32) } else { None };
    loop {
        if let Some(b) = enter.take() {
            let mark = cur.undo.len();
            for k in phis.of(b)? {
                let f = phis.field.get(to_idx(k)).copied().ok_or_else(|| layout_error(0))?;
                cur.write(found.fields.get(to_idx(f)).ok_or_else(|| layout_error(0))?.slot, f, Def::Phi(k))?;
            }
            let (start, end) = found.block_acc.get(to_idx(b)).copied().ok_or_else(|| layout_error(0))?;
            for i in start..end {
                let access = found.accesses.get(to_idx(i)).copied().ok_or_else(|| layout_error(0))?;
                if !found.promotes(access.slot, b) {
                    continue;
                }
                match access.kind {
                    Kind::Load => *load_def.get_mut(to_idx(i)).ok_or_else(|| layout_error(0))? = cur.read(access.slot, access.field)?,
                    Kind::Store { value, inst } => {
                        let f = to_idx(access.field);
                        let field_ty = found.fields.get(f).map_or(access.ty, |r| r.ty);
                        let stored_def = if access.ty == field_ty { Def::Old(value) } else { Def::Old(inst) };
                        // Planted (test builds only): a second store is not seen.
                        let stale = cfg!(test)
                            && plant == Plant::KeepStaleStore
                            && matches!(cur.read(access.slot, access.field)?, Def::Old(_));
                        if !stale {
                            cur.write(access.slot, access.field, stored_def)?;
                        }
                    }
                    Kind::Reset => cur.reset(access.slot)?,
                    Kind::Copy { src_slot, src_offset, len } => {
                        // Bidirectional propagation gives the same sorted layout
                        // on both sides. Snapshot before any overlapping writes.
                        let src = found.fields_in(src_slot, src_offset, len)?;
                        let dst = found.fields_in(access.slot, access.offset, len)?;
                        if src.len() != dst.len() {
                            return Err(SimplifyError::Refused {
                                inst: view.terminator(Block(b)),
                                what: "inconsistent scalar copy layouts in block",
                            });
                        }
                        copy_snap.clear();
                        for (from, to) in src.zip(dst) {
                            let value = cur.read(src_slot, from)?;
                            with alloc = wave_alloc { copy_snap.push((to, value)) };
                        }
                        for &(to, value) in copy_snap.iter() {
                            cur.write(access.slot, to, value)?;
                        }
                    }
                    Kind::ZeroSet { len } => {
                        for f in found.fields_in(access.slot, access.offset, len)? {
                            cur.write(access.slot, f, Def::Zero)?;
                        }
                    }
                }
            }
            for region in found.partial.iter() {
                if region.boundary.get(to_idx(b)).copied().ok_or_else(|| layout_error(0))? && !found.kept.get(to_idx(region.slot)).copied().ok_or_else(|| layout_error(0))? {
                    for field in found.fields_of(region.slot) {
                        writebacks.push((b, field, cur.read(region.slot, field)?));
                    }
                }
            }
            let Ok(start) = u32::try_from(edge_args.len()) else { return Err(layout_error(0)) };
            *edge_at.get_mut(to_idx(b)).ok_or_else(|| layout_error(0))? = start;
            each_edge(view, view.terminator(Block(b)), |to, plain| {
                if plain {
                    for k in phis.of(to)? {
                        let f = phis.field.get(to_idx(k)).copied().ok_or_else(|| layout_error(0))?;
                        edge_args.push(cur.read(found.fields.get(to_idx(f)).ok_or_else(|| layout_error(0))?.slot, f)?);
                    }
                }
                Ok(())
            })?;
            with alloc = wave_alloc { stack.push((b, mark, 0u32)) };
        }
        let Some(top) = stack.last_mut() else { break };
        let (b, mark, next) = *top;
        let children = cfg.inner.dom_children(b);
        if let Some(&child) = children.get(to_idx(next)) {
            top.2 += 1;
            enter = Some(child);
            continue;
        }
        cur.restore(mark);
        stack.pop();
    }
    Ok(Renamed { load_def, edge_args, edge_at, writebacks })
}

/// Emit pieces in place, without moving a load across a possibly aliasing store.
/// LIR targets are little-endian. Discard the original range/alignment promises,
/// which need not hold for a sub-access. Atomic and volatile ops never enter the plan.
fn emit_splits<A: Allocator + Copy>(
    view: &View<'_>,
    plan: &[Split],
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    let n = view.len();
    // Reserve a second ID for the high f32 of each copy. A store block may come
    // before its dominating load in layout order, so both halves use normal fixups.
    let ids = if plan.contains(&Split::FloatPair) { n.saturating_mul(2) } else { n };
    if ids >= to_idx(NONE) {
        return Err(SimplifyError::Refused { inst: 0, what: "more split values than LIR numbers" });
    }
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let mut map = super::scratch_filled(ids, NONE, wave_alloc);
    let mut out = Out::rewrite(view, alloc, wave_alloc);
    for b in 0..view.blocks() {
        out.func.block_starts.push(to_u32(out.func.ops.len()));
        out.func.block_kinds.push(view.block_kinds.get(b).copied().ok_or_else(|| layout_error(0))?);
        for at in view.block(Block(to_u32(b))) {
            let mask = match plan.get(at).copied().ok_or_else(|| layout_error(at))? {
                Split::Keep => {
                    *map.get_mut(at).ok_or_else(|| layout_error(at))? = out.copy_for_phi_promo(view, at, &[], &[], &[])?;
                    continue;
                }
                Split::FloatPair => 1 << 4,
                Split::Integer(mask) => u32::from(mask),
            };
            let pair = plan.get(at).copied().ok_or_else(|| layout_error(at))? == Split::FloatPair;
            let loc = view.locs.get(at).copied().ok_or_else(|| layout_error(at))?;
            let mut operands = view.operands(at);
            let store = view.op(at) == Op::Store;
            let value = if store { operands.value().0 } else { to_u32(at) };
            let ty = Ty(view.tys.get(to_idx(value)).copied().ok_or_else(|| layout_error(at))?);
            let ptr = operands.value().0;
            let offset = operands.offset();
            let width = ty.bits(view.head.ptr_bits) / 8;
            let mut pos = 0u32;
            while pos < width {
                let remaining = ((mask | (1 << width)) >> pos) & !1;
                let until_cut = remaining.trailing_zeros();
                let (size, piece) = if pair {
                    (4, Ty::F32)
                } else if until_cut >= 4 {
                    (4, Ty::I32)
                } else if until_cut >= 2 {
                    (2, Ty::I16)
                } else {
                    (1, Ty::I8)
                };
                let Ok(delta) = i32::try_from(pos) else { return Err(layout_error(at)) };
                let off = offset.checked_add(delta).ok_or_else(|| layout_error(at))?;
                let off = u32::from_ne_bytes(off.to_ne_bytes());
                if store {
                    if pair {
                        out.value(if pos == 0 { value } else { to_u32(n) + value }, at);
                    } else {
                        let part = if let Some(bits) = constant(view, value) {
                            let mask = u32::MAX >> (32 - 8 * size);
                            let Ok(word) = u32::try_from((bits >> (8 * pos)) & i128::from(mask)) else {
                                return Err(layout_error(at));
                            };
                            out.raw(Op::Iconst, 0, piece.0, word, 0, loc)
                        } else if pos == 0 {
                            let low = out.raw(Op::Trunc, 0, piece.0, value, 0, loc);
                            out.fixups.push((low, true, to_u32(at)));
                            low
                        } else {
                            let shift = out.raw(Op::Iconst, 0, ty.0, pos * 8, 0, loc);
                            let data = to_u32(out.func.extra.len());
                            out.value(value, at);
                            out.func.extra.push(shift);
                            let high = out.raw(Op::Lshr, 0, ty.0, data, 0, loc);
                            out.raw(Op::Trunc, 0, piece.0, high, 0, loc)
                        };
                        out.func.extra.push(part);
                    }
                    let data = to_u32(out.func.extra.len() - 1);
                    out.value(ptr, at);
                    out.func.extra.push(off);
                    out.raw(Op::Store, 0, Ty::NONE.0, data, 0, loc);
                } else {
                    let data = to_u32(out.func.extra.len());
                    out.value(ptr, at);
                    out.func.extra.push(off);
                    let part = out.raw(Op::Load, 0, piece.0, data, 0, loc);
                    if pair {
                        *map.get_mut(if pos == 0 { at } else { n + at }).ok_or_else(|| layout_error(at))? = part;
                    } else {
                        let extended = out.raw(Op::Zext, 0, ty.0, part, 0, loc);
                        if pos == 0 {
                            *map.get_mut(at).ok_or_else(|| layout_error(at))? = extended;
                        } else {
                            let shift = out.raw(Op::Iconst, 0, ty.0, pos * 8, 0, loc);
                            let high = out.binary(Op::Shl, ty, extended, shift, loc);
                            let low = map.get(at).copied().ok_or_else(|| layout_error(at))?;
                            *map.get_mut(at).ok_or_else(|| layout_error(at))? = out.binary(Op::Or, ty, low, high, loc);
                        }
                    }
                }
                pos += size;
            }
        }
    }
    out.finish_rewrite(&map, &[])
}

/// The output being written.
struct Out<'a, A: Allocator> {
    func: Func<A>,
    /// The places holding an input value's number (or `len + k` for new parameter `k`), to
    /// be its number here once every block is written: (index, in `data` rather than
    /// `extra`, the input instruction it is an operand of).
    fixups: GuardedVec<'a, (u32, bool, u32)>,
}

impl<'a, A: Allocator + Copy> Out<'a, A> {
    fn rewrite(view: &View<'_>, alloc: A, wave_alloc: Alloc<'a>) -> Self {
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
        Self { func, fixups: super::scratch_vec(0, wave_alloc) }
    }

    fn finish_rewrite(mut self, map: &[u32], redirect: &[u32]) -> Result<Func<A>, SimplifyError> {
        for &(place, in_data, inst) in self.fixups.iter() {
            let word = if in_data {
                self.func.data.get_mut(to_idx(place))
            } else {
                self.func.extra.get_mut(to_idx(place))
            };
            let Some(word) = word else {
                return Err(SimplifyError::Refused { inst: to_idx(inst), what: "fixup out of bounds" });
            };
            let redir = at_none(redirect, to_idx(*word));
            let to = at_none(map, to_idx(if redir == NONE { *word } else { redir }));
            if to == NONE {
                return Err(SimplifyError::Refused { inst: to_idx(inst), what: "a use of a value the rewrite removed" });
            }
            *word = to;
        }
        let func = self.func;
        if u32::try_from(func.ops.len()).is_err() || u32::try_from(func.extra.len()).is_err() {
            return Err(SimplifyError::Refused { inst: 0, what: "an output past LIR's columns" });
        }
        verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
        Ok(func)
    }

    fn binary(&mut self, op: Op, ty: Ty, left: u32, right: u32, loc: u32) -> u32 {
        let data = to_u32(self.func.extra.len());
        self.func.extra.extend_from_slice(&[left, right]);
        self.raw(op, 0, ty.0, data, 0, loc)
    }

    /// Split only edges crossing a slot's escape frontier. Each new block has just one
    /// predecessor, so the values reaching the end of the source dominate its stores.
    /// Keep the source's original argument list (including any new SROA arguments)
    /// and forward it through matching parameters to the old target.
    fn materialize(
        &mut self,
        found: &Found<'_>,
        renamed: &Renamed<'_>,
        slot_row: &[u32],
        map: &[u32],
        n: usize,
        wave_alloc: Alloc<'_>,
    ) -> Result<(), SimplifyError> {
        let mut targets = super::scratch_vec(0, wave_alloc);
        let mut writes = renamed.writebacks.as_slice();
        while let Some(&(source, ..)) = writes.first() {
            let count = writes.iter().take_while(|w| w.0 == source).count();
            let (group, rest) = writes.split_at(count);
            writes = rest;
            let term = self.func.view().terminator(Block(source));
            let loc = self.func.locs.get(term).copied().ok_or_else(|| layout_error(term))?;
            targets.clear();
            each_plain_target(&self.func.view(), term, |to, args, len| {
                targets.push((to, args - 2, len));
            })?;
            for &(to, target_word, len) in targets.iter() {
                // Different slots can escape on different arms of the same branch.
                // Share one trampoline among all slots crossing this particular edge.
                let mut param_start = None;
                for &(_, field, def) in group {
                    let rec = found.fields.get(to_idx(field)).copied().ok_or_else(|| layout_error(term))?;
                    let slot = to_idx(rec.slot);
                    if found.kept.get(slot).copied().ok_or_else(|| layout_error(term))? || !found.partial.iter().any(|r| {
                        r.slot == rec.slot && r.escaped.get(to_idx(source)) == Some(&false)
                            && r.escaped.get(to_idx(to)) == Some(&true)
                    }) {
                        continue;
                    }
                    let id = match def {
                        Def::Old(value) => to_idx(value),
                        Def::Phi(k) => n + to_idx(k),
                        Def::Zero | Def::Undef => {
                            return Err(SimplifyError::Refused { inst: term, what: "missing scalar at escape edge" });
                        }
                    };
                    let value = at_none(map, id);
                    if value == NONE {
                        return Err(SimplifyError::Refused { inst: term, what: "unmapped scalar at escape edge" });
                    }
                    if param_start.is_none() {
                        let first = to_idx(self.func.block_starts.get(to_idx(to)).copied().ok_or_else(|| layout_error(term))?);
                        *self.func.extra.get_mut(target_word).ok_or_else(|| layout_error(term))? = to_u32(self.func.block_starts.len());
                        let start = to_u32(self.func.ops.len());
                        self.func.block_starts.push(start);
                        self.func.block_kinds.push(crate::BlockKind::Normal.to_byte());
                        param_start = Some(start);
                        for k in 0..len {
                            let ty = self.func.tys.get(first + k).copied().ok_or_else(|| layout_error(term))?;
                            self.raw(Op::Param, 0, ty, 0, 0, loc);
                        }
                    }
                    let addr = self.raw(Op::SlotAddr, 0, Ty::PTR.0, slot_row.get(slot).copied().ok_or_else(|| layout_error(term))?, 0, loc);
                    let data = to_u32(self.func.extra.len());
                    let Ok(offset) = u32::try_from(rec.offset) else { return Err(layout_error(term)) };
                    self.func.extra.extend_from_slice(&[value, addr, offset]);
                    self.raw(Op::Store, 0, Ty::NONE.0, data, 0, loc);
                }
                if let Some(start) = param_start {
                    let data = to_u32(self.func.extra.len());
                    self.func.extra.extend_from_slice(&[to, to_u32(len)]);
                    for k in 0..len {
                        self.func.extra.push(start + to_u32(k));
                    }
                    self.raw(Op::Jump, 0, Ty::NONE.0, data, 0, loc);
                }
            }
        }
        Ok(())
    }

    fn raw(&mut self, op: Op, flags: u8, ty: u16, data: u32, attrs: u32, loc: u32) -> u32 {
        let at = to_u32(self.func.ops.len());
        self.func.ops.push(op.to_byte());
        self.func.flags.push(flags);
        self.func.tys.push(ty);
        self.func.data.push(data);
        self.func.attrs.push(attrs);
        self.func.locs.push(loc);
        at
    }

    /// A value of `ty` whose bits nothing wrote, made once per block: `iconst 0` for a
    /// scalar integer (the evaluator runs it), `uninit` otherwise.
    fn undef(&mut self, cache: &mut blaze_own::cap::Vec<(u16, u32)>, ty: Ty, loc: u32) -> u32 using alloc: blaze_own::Alloc<'_>
{
        if let Some(&(_, at)) = cache.iter().find(|it| it.0 == ty.0) {
            return at;
        }
        let op = if ty.is_scalar() && ty.is_int() { Op::Iconst } else { Op::Uninit };
        let at = self.raw(op, 0, ty.0, 0, 0, loc);
        cache.push((ty.0, at));
        at
    }

    /// A zero-byte scalar of `ty`, made once per block.
    fn zero_scalar(&mut self, cache: &mut blaze_own::cap::Vec<(u16, u32)>, ty: Ty, loc: u32) -> u32 using alloc: blaze_own::Alloc<'_>
{
        if let Some(&(_, at)) = cache.iter().find(|it| it.0 == ty.0) {
            return at;
        }
        let at = if ty.is_scalar() && ty.is_int() {
            self.raw(Op::Iconst, 0, ty.0, 0, 0, loc)
        } else if ty.is_scalar() && ty.is_ptr() {
            self.raw(Op::Null, 0, ty.0, 0, 0, loc)
        } else if ty.is_scalar() && ty.is_float() {
            let bits = ty.bits(self.func.head.ptr_bits);
            if bits <= 32 {
                self.raw(Op::Fconst, 0, ty.0, 0, 0, loc)
            } else {
                let start = to_u32(self.func.extra.len());
                for _ in 0..ty.const_words() {
                    self.func.extra.push(0);
                }
                self.raw(Op::FconstWide, 0, ty.0, start, 0, loc)
            }
        } else {
            self.raw(Op::Uninit, 0, ty.0, 0, 0, loc)
        };
        cache.push((ty.0, at));
        at
    }

    /// A zero-byte scalar or native 128-bit vector of `ty` (from `memset(_, 0, _)`), made once per block.
    fn zero(&mut self, cache: &mut blaze_own::cap::Vec<(u16, u32)>, ty: Ty, loc: u32) -> u32 using alloc: blaze_own::Alloc<'_>
{
        if let Some(&(_, at)) = cache.iter().find(|it| it.0 == ty.0) {
            return at;
        }
        if is_native_vec128(ty) {
            let lane_zero = self.zero_scalar(cache, ty.lane(), loc);
            let at = self.raw(Op::Splat, 0, ty.0, lane_zero, 0, loc);
            cache.push((ty.0, at));
            return at;
        }
        self.zero_scalar(cache, ty, loc)
    }

    /// A value word of input instruction `inst`, appended to `extra` and fixed up later.
    fn value(&mut self, word: u32, inst: usize) {
        self.fixups.push((to_u32(self.func.extra.len()), false, to_u32(inst)));
        self.func.extra.push(word);
    }

    /// The target at `words[at..]`, its new arguments `extras[*cursor..]` after its own;
    /// where its words end.
    fn target(
        &mut self,
        words: &[u32],
        mut at: usize,
        inst: usize,
        phis: &Phis<'_>,
        extras: &[(u32, bool)],
        cursor: &mut usize,
    ) -> Result<usize, SimplifyError> {
        let block = words.get(at).copied().ok_or_else(|| layout_error(inst))?;
        let n = to_idx(words.get(at + 1).copied().ok_or_else(|| layout_error(inst))?);
        let more = phis.of(block)?.len();
        self.func.extra.push(block);
        let total = n.checked_add(more).ok_or_else(|| layout_error(inst))?;
        let Ok(total) = u32::try_from(total) else { return Err(layout_error(inst)) };
        self.func.extra.push(total);
        at += 2;
        for _ in 0..n {
            self.value(words.get(at).copied().ok_or_else(|| layout_error(inst))?, inst);
            at += 1;
        }
        let end = cursor.checked_add(more).ok_or_else(|| layout_error(inst))?;
        for &(word, fixup) in extras.get(*cursor..end).ok_or_else(|| layout_error(inst))? {
            match fixup {
                true => self.value(word, inst),
                false => self.func.extra.push(word),
            }
        }
        *cursor = end;
        Ok(at)
    }

    /// Copies input instruction `at`: its values to be fixed up, its kept slot renumbered,
    /// each target given its new arguments from `extras`.
    fn copy(
        &mut self,
        view: &View<'_>,
        at: usize,
        phis: &Phis<'_>,
        slot_row: &[u32],
        extras: &[(u32, bool)],
    ) -> Result<u32, SimplifyError> {
        let op = view.op(at);
        let new = to_u32(self.func.ops.len());
        let mut cursor = 0;
        let data = match op.info().layout {
            Layout::None => view.data.get(at).copied().ok_or_else(|| layout_error(at))?,
            Layout::Data(Field::Value) => {
                self.fixups.push((new, true, to_u32(at)));
                view.data.get(at).copied().ok_or_else(|| layout_error(at))?
            }
            Layout::Data(Field::Slot) => slot_row.get(to_idx(view.data.get(at).copied().ok_or_else(|| layout_error(at))?)).copied().ok_or_else(|| layout_error(at))?,
            Layout::Data(
                Field::Block | Field::Imm | Field::Offset | Field::IntCond | Field::FloatCond
                | Field::Rmw | Field::Ref | Field::Sig | Field::Intrinsic | Field::Asm
                | Field::Target | Field::Values | Field::Blocks | Field::Mask | Field::Const | Field::Cases,
            ) => view.data.get(at).copied().ok_or_else(|| layout_error(at))?,
            Layout::Extra(fields) => {
                let start = to_u32(self.func.extra.len());
                let words = view.extra.get(to_idx(view.data.get(at).copied().ok_or_else(|| layout_error(at))?)..).ok_or_else(|| layout_error(at))?;
                let ty = Ty(view.tys.get(at).copied().ok_or_else(|| layout_error(at))?);
                let mut i = 0;
                let mut scrutinee = None;
                for &field in fields {
                    match field {
                        Field::Value => {
                            let value = words.get(i).copied().ok_or_else(|| layout_error(at))?;
                            scrutinee = Some(value);
                            self.value(value, at);
                            i += 1;
                        }
                        Field::Slot => {
                            let slot = words.get(i).copied().ok_or_else(|| layout_error(at))?;
                            self.func.extra.push(slot_row.get(to_idx(slot)).copied().ok_or_else(|| layout_error(at))?);
                            i += 1;
                        }
                        Field::Block
                        | Field::Imm
                        | Field::Offset
                        | Field::IntCond
                        | Field::FloatCond
                        | Field::Rmw
                        | Field::Ref
                        | Field::Sig
                        | Field::Intrinsic
                        | Field::Asm => {
                            self.func.extra.push(words.get(i).copied().ok_or_else(|| layout_error(at))?);
                            i += 1;
                        }
                        Field::Target => i = self.target(words, i, at, phis, extras, &mut cursor)?,
                        Field::Values => {
                            let n = to_idx(words.get(i).copied().ok_or_else(|| layout_error(at))?);
                            self.func.extra.push(to_u32(n));
                            i += 1;
                            for _ in 0..n {
                                self.value(words.get(i).copied().ok_or_else(|| layout_error(at))?, at);
                                i += 1;
                            }
                        }
                        Field::Blocks | Field::Mask => {
                            let n = to_idx(words.get(i).copied().ok_or_else(|| layout_error(at))?);
                            let end = i.checked_add(n.checked_add(1).ok_or_else(|| layout_error(at))?).ok_or_else(|| layout_error(at))?;
                            let slice = words.get(i..end).ok_or_else(|| layout_error(at))?;
                            self.func.extra.extend_from_slice(slice);
                            i = end;
                        }
                        Field::Const => {
                            let n = to_idx(ty.const_words());
                            let end = i.checked_add(n).ok_or_else(|| layout_error(at))?;
                            let slice = words.get(i..end).ok_or_else(|| layout_error(at))?;
                            self.func.extra.extend_from_slice(slice);
                            i = end;
                        }
                        Field::Cases => {
                            let width =
                                scrutinee.map_or(0, |it: u32| to_idx(Ty(at_u16(view.tys, to_idx(it))).const_words()));
                            let n = to_idx(words.get(i).copied().ok_or_else(|| layout_error(at))?);
                            self.func.extra.push(to_u32(n));
                            i += 1;
                            for _ in 0..n {
                                let end = i.checked_add(width).ok_or_else(|| layout_error(at))?;
                                let slice = words.get(i..end).ok_or_else(|| layout_error(at))?;
                                self.func.extra.extend_from_slice(slice);
                                i = end;
                                i = self.target(words, i, at, phis, extras, &mut cursor)?;
                            }
                        }
                    }
                }
                start
            }
        };
        if cursor != extras.len() {
            return Err(SimplifyError::Refused { inst: at, what: "edges other than the walk down the tree saw" });
        }
        Ok(self.raw(op, at_u8(view.flags, at), at_u16(view.tys, at), data, at_u32(view.attrs, at), at_u32(view.locs, at)))
    }

    /// Rewrites one `Field::Target` for `promote_slot_addr_phis_round`: if the target block has
    /// a promoted `ptr_phi`, drops its argument at `meta.param_idx` and appends the speculated
    /// loads from `edge_loads[*cursor..]`.
    fn target_for_phi_promo(
        &mut self,
        words: &[u32],
        mut at: usize,
        inst: usize,
        block_plan: &[u32],
        plans: &[PlanMeta],
        edge_loads: &[u32],
        cursor: &mut usize,
    ) -> Result<usize, SimplifyError> {
        let block = words.get(at).copied().ok_or_else(|| layout_error(inst))?;
        let n = to_idx(words.get(at + 1).copied().ok_or_else(|| layout_error(inst))?);
        at += 2;
        let p_idx = block_plan.get(to_idx(block)).copied().unwrap_or(NONE);
        if p_idx == NONE {
            self.func.extra.push(block);
            self.func.extra.push(to_u32(n));
            for _ in 0..n {
                let arg = words.get(at).copied().ok_or_else(|| layout_error(inst))?;
                self.value(arg, inst);
                at += 1;
            }
            return Ok(at);
        }
        let meta = plans.get(to_idx(p_idx)).copied().ok_or_else(|| layout_error(inst))?;
        let added = to_idx(meta.field_len);
        let new_n = n.checked_sub(1).and_then(|v| v.checked_add(added)).ok_or_else(|| layout_error(inst))?;
        self.func.extra.push(block);
        self.func.extra.push(to_u32(new_n));
        for arg_idx in 0..n {
            let arg = words.get(at).copied().ok_or_else(|| layout_error(inst))?;
            at += 1;
            if arg_idx != meta.param_idx {
                self.value(arg, inst);
            }
        }
        let end = (*cursor).checked_add(added).ok_or_else(|| layout_error(inst))?;
        let slice = edge_loads.get(*cursor..end).ok_or_else(|| layout_error(inst))?;
        self.func.extra.extend_from_slice(slice);
        *cursor = end;
        Ok(at)
    }

    /// Copies input instruction `at` during `promote_slot_addr_phis_round`: keeps slot indices
    /// unchanged, queues fixups for all value operands, and rewrites plain targets targeting a
    /// block with a promoted `ptr_phi`.
    fn copy_for_phi_promo(
        &mut self,
        view: &View<'_>,
        at: usize,
        block_plan: &[u32],
        plans: &[PlanMeta],
        edge_loads: &[u32],
    ) -> Result<u32, SimplifyError> {
        let op = view.op(at);
        let new = to_u32(self.func.ops.len());
        let mut cursor = 0usize;
        let data = match op.info().layout {
            Layout::None => at_u32(view.data, at),
            Layout::Data(Field::Value) => {
                self.fixups.push((new, true, to_u32(at)));
                at_u32(view.data, at)
            }
            Layout::Data(
                Field::Block | Field::Imm | Field::Offset | Field::IntCond | Field::FloatCond
                | Field::Rmw | Field::Ref | Field::Sig | Field::Slot | Field::Intrinsic | Field::Asm
                | Field::Target | Field::Values | Field::Blocks | Field::Mask | Field::Const | Field::Cases,
            ) => at_u32(view.data, at),
            Layout::Extra(fields) => {
                let start = to_u32(self.func.extra.len());
                let extra_off = to_idx(at_u32(view.data, at));
                let words = view.extra.get(extra_off..).ok_or_else(|| layout_error(at))?;
                let ty = Ty(at_u16(view.tys, at));
                let mut i = 0usize;
                let mut scrutinee = None;
                for &field in fields {
                    match field {
                        Field::Value => {
                            let w = words.get(i).copied().ok_or_else(|| layout_error(at))?;
                            scrutinee = Some(w);
                            self.value(w, at);
                            i += 1;
                        }
                        Field::Slot
                        | Field::Block
                        | Field::Imm
                        | Field::Offset
                        | Field::IntCond
                        | Field::FloatCond
                        | Field::Rmw
                        | Field::Ref
                        | Field::Sig
                        | Field::Intrinsic
                        | Field::Asm => {
                            let w = words.get(i).copied().ok_or_else(|| layout_error(at))?;
                            self.func.extra.push(w);
                            i += 1;
                        }
                        Field::Target => {
                            i = self.target_for_phi_promo(words, i, at, block_plan, plans, edge_loads, &mut cursor)?;
                        }
                        Field::Values => {
                            let n = to_idx(words.get(i).copied().ok_or_else(|| layout_error(at))?);
                            self.func.extra.push(to_u32(n));
                            i += 1;
                            for _ in 0..n {
                                let w = words.get(i).copied().ok_or_else(|| layout_error(at))?;
                                self.value(w, at);
                                i += 1;
                            }
                        }
                        Field::Blocks | Field::Mask => {
                            let n = to_idx(words.get(i).copied().ok_or_else(|| layout_error(at))?);
                            let end = i.checked_add(1).and_then(|v| v.checked_add(n)).ok_or_else(|| layout_error(at))?;
                            let slice = words.get(i..end).ok_or_else(|| layout_error(at))?;
                            self.func.extra.extend_from_slice(slice);
                            i = end;
                        }
                        Field::Const => {
                            let n = to_idx(ty.const_words());
                            let end = i.checked_add(n).ok_or_else(|| layout_error(at))?;
                            let slice = words.get(i..end).ok_or_else(|| layout_error(at))?;
                            self.func.extra.extend_from_slice(slice);
                            i = end;
                        }
                        Field::Cases => {
                            let width =
                                scrutinee.map_or(0, |it: u32| to_idx(Ty(at_u16(view.tys, to_idx(it))).const_words()));
                            let n = to_idx(words.get(i).copied().ok_or_else(|| layout_error(at))?);
                            self.func.extra.push(to_u32(n));
                            i += 1;
                            for _ in 0..n {
                                let end = i.checked_add(width).ok_or_else(|| layout_error(at))?;
                                let slice = words.get(i..end).ok_or_else(|| layout_error(at))?;
                                self.func.extra.extend_from_slice(slice);
                                i = end;
                                i = self.target_for_phi_promo(
                                    words,
                                    i,
                                    at,
                                    block_plan,
                                    plans,
                                    edge_loads,
                                    &mut cursor,
                                )?;
                            }
                        }
                    }
                }
                start
            }
        };
        if cursor != edge_loads.len() {
            return Err(SimplifyError::Refused { inst: at, what: "edges other than the phi-promotion walk saw" });
        }
        Ok(self.raw(op, at_u8(view.flags, at), at_u16(view.tys, at), data, at_u32(view.attrs, at), at_u32(view.locs, at)))
    }
}

/// The last walk: the input in layout order, the replaced slots' instructions dropped, each
/// load of a field replaced by what reaches it, each block given its new parameters and each
/// plain edge its new arguments.
fn emit<A: Allocator + Copy>(
    view: &View<'_>,
    found: &Found<'_>,
    phis: &Phis<'_>,
    renamed: &Renamed<'_>,
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let (n, blocks) = (view.len(), view.blocks());
    let mut out = Out::rewrite(view, alloc, wave_alloc);
    let func = &mut out.func;
    func.slots.clear();
    func.variables.clear();
    let mut slot_row = super::scratch_filled(view.slots.len(), NONE, wave_alloc);
    for (slot, rec) in view.slots.iter().enumerate() {
        if found.kept.get(slot).copied().ok_or_else(|| layout_error(0))? || found.partial.iter().any(|r| to_idx(r.slot) == slot) {
            *slot_row.get_mut(slot).ok_or_else(|| layout_error(0))? = to_u32(func.slots.len());
            func.slots.push(*rec);
        }
    }
    for var in view.variables {
        let row = slot_row.get(to_idx(var.slot)).copied().ok_or_else(|| layout_error(0))?;
        if row != NONE {
            let mut var = *var;
            var.slot = row;
            func.variables.push(var);
        }
    }
    let replaced = |slot: u32| at_none(&slot_row, to_idx(slot)) == NONE;
    // Per input value (and `n + k` for new parameter `k`): its number here.
    let mut map = super::scratch_filled(n + phis.field.len(), NONE, wave_alloc);
    // Per input value: the value a replaced load stands for, to follow before `map`.
    let mut redirect = super::scratch_filled(n, NONE, wave_alloc);
    let mut cache = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<(u16, u32)>| with alloc = wave_alloc { v.free() },
    );
    let mut zero_cache = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<(u16, u32)>| with alloc = wave_alloc { v.free() },
    );
    let mut extras = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::new() },
        move |v: blaze_own::cap::Vec<(u32, bool)>| with alloc = wave_alloc { v.free() },
    );
    for b in 0..to_u32(blocks) {
        out.func.block_starts.push(to_u32(out.func.ops.len()));
        out.func.block_kinds.push(view.block_kinds.get(to_idx(b)).copied().ok_or_else(|| layout_error(0))?);
        cache.clear();
        zero_cache.clear();
        let params = view.params(Block(b));
        for at in params.start..params.end {
            *map.get_mut(at).ok_or_else(|| layout_error(at))? =
                out.raw(Op::Param, at_u8(view.flags, at), at_u16(view.tys, at), at_u32(view.data, at), at_u32(view.attrs, at), at_u32(view.locs, at));
        }
        for k in phis.of(b)? {
            let ty = found.fields.get(to_idx(phis.field.get(to_idx(k)).copied().ok_or_else(|| layout_error(0))?)).ok_or_else(|| layout_error(0))?.ty;
            *map.get_mut(n + to_idx(k)).ok_or_else(|| layout_error(0))? = out.raw(Op::Param, 0, ty.0, 0, 0, 0);
        }
        for at in params.end..view.block(Block(b)).end {
            let op = view.op(at);
            let loc = view.locs.get(at).copied().ok_or_else(|| layout_error(at))?;
            if (matches!(op, Op::SlotAddr | Op::SlotLive | Op::SlotDead) && replaced(view.data.get(at).copied().ok_or_else(|| layout_error(at))?))
                || (op == Op::PtrAdd && found.ptr_slot.get(at).copied().ok_or_else(|| layout_error(at))? != NONE && replaced(found.ptr_slot.get(at).copied().ok_or_else(|| layout_error(at))?))
            {
                continue;
            }
            let i = found.access_of.get(at).copied().unwrap_or(NONE);
            if i != NONE {
                if let Some(access) = found.accesses.get(to_idx(i)).copied() {
                    if found.promotes(access.slot, b) {
                        let field_ty = found.fields.get(to_idx(access.field)).map_or(access.ty, |r| r.ty);
                        match access.kind {
                            Kind::Load => {
                                let def = renamed.load_def.get(to_idx(i)).copied().unwrap_or(Def::Undef);
                                match def {
                                    Def::Old(value) => {
                                        if access.ty == field_ty {
                                            set_at(&mut redirect, at, value);
                                        } else {
                                            let conv_op = if is_native_vec128(access.ty) {
                                                Op::Bitcast
                                            } else {
                                                Op::PtrAddr
                                            };
                                            let conv = out.raw(conv_op, 0, at_u16(view.tys, at), value, 0, loc);
                                            out.fixups.push((conv, true, to_u32(at)));
                                            set_at(&mut map, at, conv);
                                        }
                                    }
                                    Def::Phi(k) => {
                                        let phi_id = to_u32(n) + k;
                                        if access.ty == field_ty {
                                            set_at(&mut redirect, at, phi_id);
                                        } else {
                                            let conv_op = if is_native_vec128(access.ty) {
                                                Op::Bitcast
                                            } else {
                                                Op::PtrAddr
                                            };
                                            let conv = out.raw(conv_op, 0, at_u16(view.tys, at), phi_id, 0, loc);
                                            out.fixups.push((conv, true, to_u32(at)));
                                            set_at(&mut map, at, conv);
                                        }
                                    }
                                    Def::Undef => {
                                        let u = with alloc = wave_alloc { out.undef(&mut cache, Ty(at_u16(view.tys, at)), loc) };
                                        set_at(&mut map, at, u);
                                    }
                                    Def::Zero => {
                                        let z = with alloc = wave_alloc { out.zero(&mut zero_cache, Ty(at_u16(view.tys, at)), loc) };
                                        set_at(&mut map, at, z);
                                    }
                                }
                            }
                            Kind::Store { value, .. } if access.ty != field_ty => {
                                let conv = if is_native_vec128(field_ty) {
                                    let c = out.raw(Op::Bitcast, 0, field_ty.0, value, 0, loc);
                                    out.fixups.push((c, true, to_u32(at)));
                                    c
                                } else {
                                    debug_assert_eq!(constant(view, value), Some(0));
                                    out.raw(Op::Null, 0, Ty::PTR.0, 0, 0, loc)
                                };
                                set_at(&mut map, at, conv);
                            }
                            Kind::Store { .. } | Kind::Reset | Kind::Copy { .. } | Kind::ZeroSet { .. } => {}
                        }
                        continue;
                    }
                }
            }
            extras.clear();
            if op.is_terminator() {
                let mut cursor = renamed.edge_at.get(to_idx(b)).copied().ok_or_else(|| layout_error(at))?;
                let reached = cursor != NONE;
                each_edge(view, at, |to, plain| {
                    if !plain {
                        return Ok(());
                    }
                    for k in phis.of(to)? {
                        let def = match reached {
                            true => {
                                let arg = renamed.edge_args.get(to_idx(cursor)).copied().ok_or_else(|| layout_error(at))?;
                                cursor = cursor.checked_add(1).ok_or_else(|| layout_error(at))?;
                                arg
                            }
                            false => Def::Undef,
                        };
                        let extra = match def {
                            Def::Old(value) => (value, true),
                            Def::Phi(param) => (to_u32(n) + param, true),
                            Def::Undef => {
                                let ty = found.fields.get(to_idx(phis.field.get(to_idx(k)).copied().ok_or_else(|| layout_error(at))?)).ok_or_else(|| layout_error(at))?.ty;
                                (with alloc = wave_alloc { out.undef(&mut cache, ty, loc) }, false)
                            }
                            Def::Zero => {
                                let ty = found.fields.get(to_idx(phis.field.get(to_idx(k)).copied().ok_or_else(|| layout_error(at))?)).ok_or_else(|| layout_error(at))?.ty;
                                (with alloc = wave_alloc { out.zero(&mut zero_cache, ty, loc) }, false)
                            }
                        };
                        with alloc = wave_alloc { extras.push(extra) };
                    }
                    Ok(())
                })?;
            }
            *map.get_mut(at).ok_or_else(|| layout_error(at))? = out.copy(view, at, phis, &slot_row, &extras)?;
        }
    }
    // Collapse each load chain once, including loads used only by edge stores.
    for start in 0..n {
        if redirect.get(start).copied().ok_or_else(|| layout_error(0))? == NONE || map.get(start).copied().ok_or_else(|| layout_error(0))? != NONE {
            continue;
        }
        let mut end = start;
        while end < n && redirect.get(end).copied().ok_or_else(|| layout_error(0))? != NONE && map.get(end).copied().ok_or_else(|| layout_error(0))? == NONE {
            end = to_idx(redirect.get(end).copied().ok_or_else(|| layout_error(0))?);
        }
        let value = map.get(end).copied().ok_or_else(|| layout_error(0))?;
        if value == NONE {
            return Err(SimplifyError::Refused { inst: start, what: "unmapped load replacement" });
        }
        let mut at = start;
        while at != end {
            *map.get_mut(at).ok_or_else(|| layout_error(0))? = value;
            at = to_idx(redirect.get(at).copied().ok_or_else(|| layout_error(0))?);
        }
    }
    for &(place, in_data, inst) in out.fixups.iter() {
        let word = match in_data {
            true => out.func.data.get_mut(to_idx(place)).ok_or_else(|| layout_error(0))?,
            false => out.func.extra.get_mut(to_idx(place)).ok_or_else(|| layout_error(0))?,
        };
        let to = map.get(to_idx(*word)).copied().ok_or_else(|| layout_error(0))?;
        if to == NONE {
            return Err(SimplifyError::Refused { inst: to_idx(inst), what: "a use of a value the rewrite removed" });
        }
        *word = to;
    }
    out.materialize(found, renamed, &slot_row, &map, n, wave_alloc)?;
    let func = out.func;
    if u32::try_from(func.ops.len()).is_err() || u32::try_from(func.extra.len()).is_err() {
        return Err(SimplifyError::Refused { inst: 0, what: "an output past LIR's columns" });
    }
    // As the builder does: the output is checked in debug builds.
    if cfg!(debug_assertions) {
        verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    }
    Ok(func)
}

#[cfg(test)]
mod copy_tests {
    use super::scalar_replace;
    use crate::{
        simplify::sound_tests::{must_ok_msg, must_some_msg},
        Block, BlockKind, Builder, Flags, Full, IntCond, Op, Ty,
        builder::{MemAttrs, Param, Variadic},
        eval::{Outcome, Val, run_in},
        func::{Conv, SlotKind},
        print,
        ty::AddrSpace,
        verify,
    };

    const FUEL: u64 = 100_000;

    #[test]
    fn shared_accesses_survive_full_promotion_of_a_private_slot() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I32);
        let temp = b.slot(4, 2, SlotKind::Temp);
        let shared = b.slot(4, 2, SlotKind::WorkgroupShared);
        let p = b.slot_addr(temp);
        let q = b.slot_addr_in(shared, AddrSpace::Shared);
        b.store(Flags::NONE, x, p, 0, MemAttrs::aligned(2));
        let value = b.load(Ty::I32, Flags::NONE, p, 0, MemAttrs::aligned(2));
        b.store(Flags::NONE, value, q, 0, MemAttrs::aligned(2));
        let result = b.load(Ty::I32, Flags::NONE, q, 0, MemAttrs::aligned(2));
        b.ret(&[result]);
        let func = must_ok_msg(b.finish_checked(), "valid input");

        let out = must_ok_msg(scalar_replace(func.view(), alloc), "sroa succeeds");
        let view = out.view();
        must_ok_msg(verify(view), "output verifies");
        assert_eq!(view.slots.len(), 1);
        assert_eq!(view.slots[0].kind, SlotKind::WorkgroupShared.to_byte());
        assert!((0..view.len()).any(|at| view.op(at) == Op::Store));
        let returned = view.operands(view.len() - 1).values().get(0);
        assert_eq!(view.op(returned.index()), Op::Load);
    }

    #[test]
    fn memset_zero_returns_null_in_the_loaded_pointer_address_space() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let ty = Ty::ptr_in(AddrSpace::Global);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(ty)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let slot = b.slot(8, 3, SlotKind::Temp);
        let p = b.slot_addr(slot);
        let byte = b.iconst(Ty::I8, 0);
        let len = b.iconst(Ty::I64, 8);
        b.bulk(Op::Memset, Flags::NONE, p, byte, len, MemAttrs::aligned(3));
        let result = b.load(ty, Flags::NONE, p, 0, MemAttrs::aligned(3));
        b.ret(&[result]);
        let func = must_ok_msg(b.finish_checked(), "valid input");

        let out = must_ok_msg(scalar_replace(func.view(), alloc), "sroa succeeds");
        let view = out.view();
        must_ok_msg(verify(view), "output verifies");
        assert!(view.slots.is_empty());
        let returned = view.operands(view.len() - 1).values().get(0);
        assert_eq!(view.ty(returned), ty);
        assert_eq!(view.op(returned.index()), Op::Null);
    }

    #[test]
    fn memcpy_between_range_slots_promotes_completely() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let start = b.param(Ty::I64);
        let end = b.param(Ty::I64);
        let range_slot = b.slot(16, 3, SlotKind::Temp);
        let iter_slot = b.slot(16, 3, SlotKind::Temp);
        let p_range = b.slot_addr(range_slot);
        let p_iter = b.slot_addr(iter_slot);
        let off8 = b.iconst(Ty::I64, 8);
        let p_range_end = b.ptr_add(Flags::INBOUNDS, p_range, off8);
        b.store(Flags::NONE, start, p_range, 0, MemAttrs::aligned(3));
        b.store(Flags::NONE, end, p_range_end, 0, MemAttrs::aligned(3));
        let len16 = b.iconst(Ty::I64, 16);
        b.bulk(Op::Memcpy, Flags::NONE, p_iter, p_range, len16, MemAttrs::aligned(3));
        let a = b.load(Ty::I64, Flags::NONE, p_iter, 0, MemAttrs::aligned(3));
        let z = b.load(Ty::I64, Flags::NONE, p_iter, 8, MemAttrs::aligned(3));
        let diff = b.binary(Op::Sub, Flags::NONE, z, a);
        b.ret(&[diff]);
        let func = must_ok_msg(b.finish_checked(), "valid input");

        let out = must_ok_msg(scalar_replace(func.view(), alloc), "sroa succeeds");
        must_ok_msg(verify(out.view()), "output verifies");
        assert_eq!(out.slots.len(), 0, "both slots must be promoted:\n{}", print(out.view()));
        for inst in 0..out.view().len() {
            assert!(
                !matches!(out.view().op(inst), Op::Memcpy | Op::Load | Op::Store | Op::SlotAddr),
                "unexpected memory op {}:\n{}",
                out.view().op(inst).name(),
                print(out.view())
            );
        }
        let before = must_ok_msg(run_in(func.view(), &[Val::Int(3), Val::Int(11)], FUEL, alloc), "eval input");
        let after = must_ok_msg(run_in(out.view(), &[Val::Int(3), Val::Int(11)], FUEL, alloc), "eval output");
        assert_eq!(before, after);
        assert!(matches!(after, Outcome::Returned(ref vals) if vals[..] == [Val::Int(8)]));
    }

    #[test]
    fn non_volatile_inbounds_load_store_promote_completely() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        let slot = b.slot(16, 3, SlotKind::Temp);
        let p = b.slot_addr(slot);
        b.store(Flags::INBOUNDS, x, p, 0, MemAttrs::aligned(3));
        b.store(Flags::INBOUNDS, y, p, 8, MemAttrs::aligned(3));
        let a = b.load(Ty::I64, Flags::INBOUNDS, p, 0, MemAttrs::aligned(3));
        let z = b.load(Ty::I64, Flags::INBOUNDS, p, 8, MemAttrs::aligned(3));
        let diff = b.binary(Op::Sub, Flags::NONE, z, a);
        b.ret(&[diff]);
        let func = must_ok_msg(b.finish_checked(), "valid input");

        let out = must_ok_msg(scalar_replace(func.view(), alloc), "sroa succeeds");
        must_ok_msg(verify(out.view()), "output verifies");
        assert_eq!(out.slots.len(), 0, "inbounds slot must be promoted:\n{}", print(out.view()));
        let after = must_ok_msg(run_in(out.view(), &[Val::Int(3), Val::Int(11)], FUEL, alloc), "eval output");
        assert!(matches!(after, Outcome::Returned(ref vals) if vals[..] == [Val::Int(8)]));
    }

    #[test]
    fn partially_written_option_copied_via_memcpy_promotes_without_ub() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, some_blk, none_blk, join, use_val, exit] =
            [(); 6].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let flag = b.param(Ty::I64);
        let x = b.param(Ty::I64);
        let tmp_opt = b.slot(16, 3, SlotKind::Temp);
        let dst_opt = b.slot(16, 3, SlotKind::Temp);
        let zero = b.iconst(Ty::I64, 0);
        let is_some = b.icmp(IntCond::Ne, flag, zero);
        b.br(Flags::NONE, is_some, (some_blk, &[]), (none_blk, &[]));

        b.begin(some_blk);
        let p_tmp = b.slot_addr(tmp_opt);
        let one = b.iconst(Ty::I64, 1);
        b.store(Flags::NONE, one, p_tmp, 0, MemAttrs::aligned(3));
        b.store(Flags::NONE, x, p_tmp, 8, MemAttrs::aligned(3));
        b.jump((join, &[]));

        b.begin(none_blk);
        let p_tmp2 = b.slot_addr(tmp_opt);
        let z0 = b.iconst(Ty::I64, 0);
        // Only tag written; payload at +8 is intentionally uninitialized!
        b.store(Flags::NONE, z0, p_tmp2, 0, MemAttrs::aligned(3));
        b.jump((join, &[]));

        b.begin(join);
        let p_src = b.slot_addr(tmp_opt);
        let p_dst = b.slot_addr(dst_opt);
        let len16 = b.iconst(Ty::I64, 16);
        b.bulk(Op::Memcpy, Flags::NONE, p_dst, p_src, len16, MemAttrs::aligned(3));
        let tag = b.load(Ty::I64, Flags::NONE, p_dst, 0, MemAttrs::aligned(3));
        let c1 = b.iconst(Ty::I64, 1);
        let has_val = b.icmp(IntCond::Eq, tag, c1);
        b.br(Flags::NONE, has_val, (use_val, &[]), (exit, &[]));

        b.begin(use_val);
        let p_dst2 = b.slot_addr(dst_opt);
        let payload = b.load(Ty::I64, Flags::NONE, p_dst2, 8, MemAttrs::aligned(3));
        let ten = b.iconst(Ty::I64, 10);
        let res = b.binary(Op::Add, Flags::NONE, payload, ten);
        b.ret(&[res]);

        b.begin(exit);
        let ret0 = b.iconst(Ty::I64, 99);
        b.ret(&[ret0]);

        let func = must_ok_msg(b.finish_checked(), "valid input");
        let out = must_ok_msg(scalar_replace(func.view(), alloc), "sroa succeeds");
        must_ok_msg(verify(out.view()), "output verifies");
        assert_eq!(out.slots.len(), 0, "all option slots promoted:\n{}", print(out.view()));
        for args in [[1, 32], [0, 32]] {
            let vals = args.map(Val::Int);
            let before = must_ok_msg(run_in(func.view(), &vals, FUEL, alloc), "eval input");
            let after = must_ok_msg(run_in(out.view(), &vals, FUEL, alloc), "eval output");
            assert_eq!(before, after, "mismatch for args {args:?}");
        }
    }

    #[test]
    fn memset_zero_initializes_promoted_fields() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let s = b.slot(16, 3, SlotKind::Temp);
        let p = b.slot_addr(s);
        let z8 = b.iconst(Ty::I8, 0);
        let len16 = b.iconst(Ty::I64, 16);
        b.bulk(Op::Memset, Flags::NONE, p, z8, len16, MemAttrs::aligned(3));
        b.store(Flags::NONE, x, p, 8, MemAttrs::aligned(3));
        let f0 = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
        let f1 = b.load(Ty::I64, Flags::NONE, p, 8, MemAttrs::aligned(3));
        let sum = b.binary(Op::Add, Flags::NONE, f0, f1);
        b.ret(&[sum]);
        let func = must_ok_msg(b.finish_checked(), "valid input");

        let out = must_ok_msg(scalar_replace(func.view(), alloc), "sroa succeeds");
        must_ok_msg(verify(out.view()), "output verifies");
        assert_eq!(out.slots.len(), 0, "memset slot promoted:\n{}", print(out.view()));
        let after = must_ok_msg(run_in(out.view(), &[Val::Int(42)], FUEL, alloc), "eval output");
        assert!(matches!(after, Outcome::Returned(ref vals) if vals[..] == [Val::Int(42)]));
    }

    #[test]
    fn promotes_niche_option_ptr_stored_i64_loaded() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, some_blk, none_blk, join, some_arm, none_arm] =
            [(); 6].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let is_some = b.param(Ty::I64);
        let elem_ptr = b.param(Ty::PTR);
        let opt_slot = b.slot(8, 3, SlotKind::Temp);
        let z0 = b.iconst(Ty::I64, 0);
        let cond = b.icmp(IntCond::Ne, is_some, z0);
        b.br(Flags::NONE, cond, (some_blk, &[]), (none_blk, &[]));

        // `Some(&T)` stores `Ty::PTR` at offset 0.
        b.begin(some_blk);
        let p_some = b.slot_addr(opt_slot);
        b.store(Flags::NONE, elem_ptr, p_some, 0, MemAttrs::aligned(3));
        b.jump((join, &[]));

        // `None` stores `0i64` (`Ty::I64`) at offset 0.
        b.begin(none_blk);
        let p_none = b.slot_addr(opt_slot);
        let zero_tag = b.iconst(Ty::I64, 0);
        b.store(Flags::NONE, zero_tag, p_none, 0, MemAttrs::aligned(3));
        b.jump((join, &[]));

        // `match` reads the niche discriminant as `Ty::I64` at offset 0.
        b.begin(join);
        let p_join = b.slot_addr(opt_slot);
        let disc = b.load(Ty::I64, Flags::NONE, p_join, 0, MemAttrs::aligned(3));
        let z1 = b.iconst(Ty::I64, 0);
        let non_null = b.icmp(IntCond::Ne, disc, z1);
        b.br(Flags::NONE, non_null, (some_arm, &[]), (none_arm, &[]));

        // `Some` arm reads the payload back as `Ty::PTR` at offset 0.
        b.begin(some_arm);
        let p_arm = b.slot_addr(opt_slot);
        let loaded_ptr = b.load(Ty::PTR, Flags::NONE, p_arm, 0, MemAttrs::aligned(3));
        let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, loaded_ptr);
        b.ret(&[addr]);

        b.begin(none_arm);
        let ret_zero = b.iconst(Ty::I64, 0);
        b.ret(&[ret_zero]);

        let func = must_ok_msg(b.finish_checked(), "valid input");
        let out = must_ok_msg(scalar_replace(func.view(), alloc), "sroa succeeds");
        must_ok_msg(verify(out.view()), "output verifies");
        assert_eq!(out.slots.len(), 0, "niche Option<&T> slot must promote:\n{}", print(out.view()));
        let mut saw_ptr_addr = false;
        for inst in 0..out.view().len() {
            let op = out.view().op(inst);
            assert!(
                !matches!(op, Op::Load | Op::Store | Op::SlotAddr),
                "unexpected memory op {}:\n{}",
                op.name(),
                print(out.view())
            );
            if op == Op::PtrAddr {
                saw_ptr_addr = true;
            }
        }
        assert!(saw_ptr_addr, "expected Op::PtrAddr for ptr->i64 niche load:\n{}", print(out.view()));

        let non_null_ptr = Val::Ptr { slot: Val::NO_SLOT, offset: 0x1000 };
        for args in [[Val::Int(1), non_null_ptr], [Val::Int(0), non_null_ptr]] {
            let before = must_ok_msg(run_in(func.view(), &args, FUEL, alloc), "eval input");
            let after = must_ok_msg(run_in(out.view(), &args, FUEL, alloc), "eval output");
            assert_eq!(before, after, "mismatch for args {args:?}");
        }
    }

    #[test]
    fn promotes_two_slot_range_next_ptr_phi() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, then_blk, else_blk, merge, some_arm, none_arm] =
            [(); 6].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let i = b.param(Ty::I64);
        let n = b.param(Ty::I64);
        let slot_a = b.slot(16, 3, SlotKind::Temp);
        let slot_b = b.slot(16, 3, SlotKind::Temp);
        let cond = b.icmp(IntCond::Slt, i, n);
        b.br(Flags::NONE, cond, (then_blk, &[]), (else_blk, &[]));

        // `Some(i)` writes `(1, i)` into `slot_a` and passes `SlotAddr(slot_a)` to `merge`.
        b.begin(then_blk);
        let pa = b.slot_addr(slot_a);
        let one = b.iconst(Ty::I64, 1);
        b.store(Flags::NONE, one, pa, 0, MemAttrs::aligned(3));
        b.store(Flags::NONE, i, pa, 8, MemAttrs::aligned(3));
        b.jump((merge, &[pa]));

        // `None` writes only `(0)` into `slot_b` (+8 intentionally uninitialized) and passes `SlotAddr(slot_b)`.
        b.begin(else_blk);
        let pb = b.slot_addr(slot_b);
        let zero = b.iconst(Ty::I64, 0);
        b.store(Flags::NONE, zero, pb, 0, MemAttrs::aligned(3));
        b.jump((merge, &[pb]));

        // `merge(ptr_phi)` loads `[ptr_phi + 0]` and branches to `some_arm` / `none_arm`.
        b.begin(merge);
        let ptr_phi = b.param(Ty::PTR);
        let tag = b.load(Ty::I64, Flags::NONE, ptr_phi, 0, MemAttrs::aligned(3));
        let c1 = b.iconst(Ty::I64, 1);
        let is_some = b.icmp(IntCond::Eq, tag, c1);
        b.br(Flags::NONE, is_some, (some_arm, &[]), (none_arm, &[]));

        // `tag == 1` arm loads `[ptr_phi + 8]` through `PtrAdd`.
        b.begin(some_arm);
        let off8 = b.iconst(Ty::I64, 8);
        let payload_ptr = b.ptr_add(Flags::NONE, ptr_phi, off8);
        let val = b.load(Ty::I64, Flags::NONE, payload_ptr, 0, MemAttrs::aligned(3));
        let ten = b.iconst(Ty::I64, 10);
        let res = b.binary(Op::Add, Flags::NONE, val, ten);
        b.ret(&[res]);

        b.begin(none_arm);
        let ret99 = b.iconst(Ty::I64, 99);
        b.ret(&[ret99]);

        let func = must_ok_msg(b.finish_checked(), "valid input");
        let out = must_ok_msg(scalar_replace(func.view(), alloc), "sroa succeeds");
        must_ok_msg(verify(out.view()), "output verifies");
        assert_eq!(out.slots.len(), 0, "both range_next slots must promote:\n{}", print(out.view()));
        for inst in 0..out.view().len() {
            let op = out.view().op(inst);
            assert!(
                !matches!(op, Op::Load | Op::Store | Op::SlotAddr),
                "unexpected memory op {}:\n{}",
                op.name(),
                print(out.view())
            );
        }
        for args in [[5, 10], [10, 10]] {
            let vals = args.map(Val::Int);
            let before = must_ok_msg(run_in(func.view(), &vals, FUEL, alloc), "eval input");
            let after = must_ok_msg(run_in(out.view(), &vals, FUEL, alloc), "eval output");
            assert_eq!(before, after, "mismatch for args {args:?}");
        }
    }

    #[test]
    fn promotes_native_vec128_slots_through_64b_memmove_and_zeroset() {
        use crate::Scalar;
        use crate::simplify::memssa::scalarize_small_memops;

        let alloc = blaze_own::testing::heap().alloc();
        let v4i32 = must_some_msg(Ty::vector(Scalar::I32, 4), "v4i32");
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I32)],
            &[],
        );
        b.set_signature(sig);
        let [entry, take_zero, take_copy, join] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let src_ptr = b.param(Ty::PTR);
        let dst_ptr = b.param(Ty::PTR);
        let flag = b.param(Ty::I32);
        let s_work = b.slot(64, 6, SlotKind::Temp);
        let s_copy = b.slot(64, 6, SlotKind::Temp);
        let p_work = b.slot_addr(s_work);
        let p_copy = b.slot_addr(s_copy);
        let zero_i32 = b.iconst(Ty::I32, 0);
        let is_zero = b.icmp(IntCond::Eq, flag, zero_i32);
        b.br(Flags::NONE, is_zero, (take_zero, &[]), (take_copy, &[]));

        b.begin(take_zero);
        let zero_b = b.iconst(Ty::I8, 0);
        let len64_a = b.iconst(Ty::I64, 64);
        b.bulk(Op::Memset, Flags::NONE, p_work, zero_b, len64_a, MemAttrs::aligned(6));
        b.jump((join, &[]));

        b.begin(take_copy);
        let len64_b = b.iconst(Ty::I64, 64);
        b.bulk(Op::Memmove, Flags::NONE, p_copy, src_ptr, len64_b, MemAttrs::aligned(4));
        let len64_c = b.iconst(Ty::I64, 64);
        b.bulk(Op::Memmove, Flags::NONE, p_work, p_copy, len64_c, MemAttrs::aligned(6));
        b.jump((join, &[]));

        b.begin(join);
        let one = b.iconst(Ty::I32, 1);
        let ones = b.convert(Op::Splat, Flags::NONE, v4i32, one);
        for c in 0..4 {
            let off = c * 16;
            let loaded = b.load(v4i32, Flags::NONE, p_work, off, MemAttrs::aligned(4));
            let bumped = b.binary(Op::Add, Flags::NONE, loaded, ones);
            b.store(Flags::NONE, bumped, dst_ptr, off, MemAttrs::aligned(4));
        }
        b.ret(&[]);

        let func = must_ok_msg(b.finish_checked(), "valid input");
        let after_mem = must_some_msg(
            must_ok_msg(scalarize_small_memops(func.view(), alloc), "scalarize_small_memops succeeds"),
            "64B vec128 slot copy must scalarize",
        );
        let out = must_ok_msg(scalar_replace(after_mem.view(), alloc), "sroa succeeds");
        must_ok_msg(verify(out.view()), "output verifies");
        assert_eq!(
            out.slots.len(),
            0,
            "both 64B native-vec128 slots must promote completely:\n{}",
            print(out.view())
        );
        for inst in 0..out.view().len() {
            let op = out.view().op(inst);
            assert!(
                !matches!(op, Op::Memcpy | Op::Memmove | Op::Memset | Op::SlotAddr),
                "unexpected bulk/slot op {}:\n{}",
                op.name(),
                print(out.view())
            );
        }
    }

    #[test]
    fn promotes_native_vec128_slot_type_pun_v4i32_to_v16i8_via_bitcast() {
        use crate::Scalar;

        let alloc = blaze_own::testing::heap().alloc();
        let v4i32 = must_some_msg(Ty::vector(Scalar::I32, 4), "v4i32");
        let v16i8 = must_some_msg(Ty::vector(Scalar::I8, 16), "v16i8");
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let src_ptr = b.param(Ty::PTR);
        let dst_ptr = b.param(Ty::PTR);
        let s_words = b.slot(64, 6, SlotKind::Temp);
        let s_bytes = b.slot(64, 6, SlotKind::Temp);
        let p_words = b.slot_addr(s_words);
        let p_bytes = b.slot_addr(s_bytes);
        // BLAKE3 `rotate_bytes` pattern: write `<4 x i32>`, copy 64B via `Op::Memcpy`,
        // read as `<16 x i8>`, XOR with a byte mask, write `<16 x i8>`, copy back, read `<4 x i32>`.
        for c in 0..4 {
            let off = c * 16;
            let w = b.load(v4i32, Flags::NONE, src_ptr, off, MemAttrs::aligned(4));
            b.store(Flags::NONE, w, p_words, off, MemAttrs::aligned(4));
        }
        let len64_a = b.iconst(Ty::I64, 64);
        b.bulk(Op::Memcpy, Flags::NONE, p_bytes, p_words, len64_a, MemAttrs::aligned(6));
        let kff = b.iconst(Ty::I8, 0x5a);
        let mask = b.convert(Op::Splat, Flags::NONE, v16i8, kff);
        for c in 0..4 {
            let off = c * 16;
            let bytes = b.load(v16i8, Flags::NONE, p_bytes, off, MemAttrs::aligned(4));
            let xored = b.binary(Op::Xor, Flags::NONE, bytes, mask);
            b.store(Flags::NONE, xored, p_bytes, off, MemAttrs::aligned(4));
        }
        let len64_b = b.iconst(Ty::I64, 64);
        b.bulk(Op::Memcpy, Flags::NONE, p_words, p_bytes, len64_b, MemAttrs::aligned(6));
        for c in 0..4 {
            let off = c * 16;
            let out_w = b.load(v4i32, Flags::NONE, p_words, off, MemAttrs::aligned(4));
            b.store(Flags::NONE, out_w, dst_ptr, off, MemAttrs::aligned(4));
        }
        b.ret(&[]);

        let func = must_ok_msg(b.finish_checked(), "valid input");
        // Slot-to-slot `Op::Memcpy(64)` between `<4 x i32>` and `<16 x i8>` slots is handled
        // directly by `scalar_replace` via cross-slot field propagation + `Op::Bitcast` pun coalescing.
        let out = must_ok_msg(scalar_replace(func.view(), alloc), "sroa succeeds");
        must_ok_msg(verify(out.view()), "output verifies");
        assert_eq!(
            out.slots.len(),
            0,
            "type-punned <4 x i32>/<16 x i8> slots must promote cleanly:\n{}",
            print(out.view())
        );
        let mut saw_bitcast = false;
        for inst in 0..out.view().len() {
            let op = out.view().op(inst);
            assert!(
                !matches!(op, Op::Memcpy | Op::Memmove | Op::SlotAddr),
                "unexpected bulk/slot op {}:\n{}",
                op.name(),
                print(out.view())
            );
            if op == Op::Bitcast {
                saw_bitcast = true;
            }
        }
        assert!(saw_bitcast, "expected zero-cost Op::Bitcast for vec128 type pun:\n{}", print(out.view()));
    }

    #[test]
    fn elides_interleaved_temp_memcpys_and_dead_rodata_copy() {
        use crate::Scalar;
        use crate::simplify::memssa::scalarize_small_memops;

        let alloc = blaze_own::testing::heap().alloc();
        let v16 = must_some_msg(Ty::vector(Scalar::I8, 16), "v16i8");
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
            &[],
        );
        b.set_signature(sig);
        let ro_ref = b.data(&[0u8; 64], 4, &[]);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let p0 = b.param(Ty::PTR);
        let p1 = b.param(Ty::PTR);
        let dst = b.param(Ty::PTR);
        let a1 = b.slot(16, 4, SlotKind::Temp);
        let a2 = b.slot(16, 4, SlotKind::Temp);
        let b1 = b.slot(16, 4, SlotKind::Temp);
        let b2 = b.slot(16, 4, SlotKind::Temp);
        let dead_slot = b.slot(64, 6, SlotKind::Temp);

        let pa1 = b.slot_addr(a1);
        let pa2 = b.slot_addr(a2);
        let pb1 = b.slot_addr(b1);
        let pb2 = b.slot_addr(b2);
        let pdead = b.slot_addr(dead_slot);
        let ro = b.data_addr(ro_ref);
        let k16 = b.iconst(Ty::I64, 16);
        let k64 = b.iconst(Ty::I64, 64);

        // Interleaved temp copies (`simd_contains` shape) + dead rodata copy (`blake3` shape).
        b.bulk(Op::Memcpy, Flags::NONE, pdead, ro, k64, MemAttrs::aligned(4));
        b.bulk(Op::Memcpy, Flags::NONE, pa1, p0, k16, MemAttrs::aligned(0));
        b.bulk(Op::Memcpy, Flags::NONE, pa2, p1, k16, MemAttrs::aligned(0));
        b.bulk(Op::Memcpy, Flags::NONE, pb1, pa1, k16, MemAttrs::aligned(4));
        b.bulk(Op::Memcpy, Flags::NONE, pb2, pa2, k16, MemAttrs::aligned(4));

        let v0 = b.load(v16, Flags::NONE, pb1, 0, MemAttrs::aligned(4));
        let v1 = b.load(v16, Flags::NONE, pb2, 0, MemAttrs::aligned(4));
        let xored = b.binary(Op::Xor, Flags::NONE, v0, v1);
        b.store(Flags::NONE, xored, dst, 0, MemAttrs::aligned(0));
        b.ret(&[]);

        let func = must_ok_msg(b.finish_checked(), "valid input");
        let after_mem = must_some_msg(
            must_ok_msg(scalarize_small_memops(func.view(), alloc), "scalarize_small_memops succeeds"),
            "interleaved temp copies and dead rodata copy must simplify",
        );
        let out = must_ok_msg(scalar_replace(after_mem.view(), alloc), "sroa succeeds");
        must_ok_msg(verify(out.view()), "output verifies");
        assert_eq!(
            out.slots.len(),
            0,
            "all interleaved temp and dead rodata slots must vanish:\n{}",
            print(out.view())
        );
        for inst in 0..out.view().len() {
            let op = out.view().op(inst);
            assert!(
                !matches!(op, Op::Memcpy | Op::Memmove | Op::SlotAddr),
                "unexpected bulk/slot op {}:\n{}",
                op.name(),
                print(out.view())
            );
        }
    }

    const STAGES: usize = 64;

    #[test]
    fn promotes_many_ptr_phis_linearly_across_large_cfg() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);

        let entry = b.create_block(BlockKind::Normal);
        let wave_allocator_lefts = blaze_own::Erased::new(alloc);
        let wave_alloc_lefts = wave_allocator_lefts.handle();
        let mut lefts = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_lefts { blaze_own::cap::Vec::with_capacity(STAGES) },
            move |v: blaze_own::cap::Vec<Block>| with alloc = wave_alloc_lefts { v.free() },
        );
        let wave_allocator_rights = blaze_own::Erased::new(alloc);
        let wave_alloc_rights = wave_allocator_rights.handle();
        let mut rights = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_rights { blaze_own::cap::Vec::with_capacity(STAGES) },
            move |v: blaze_own::cap::Vec<Block>| with alloc = wave_alloc_rights { v.free() },
        );
        let wave_allocator_merges = blaze_own::Erased::new(alloc);
        let wave_alloc_merges = wave_allocator_merges.handle();
        let mut merges = blaze_own::LinearGuard::new(
            with alloc = wave_alloc_merges { blaze_own::cap::Vec::with_capacity(STAGES) },
            move |v: blaze_own::cap::Vec<Block>| with alloc = wave_alloc_merges { v.free() },
        );
        for _ in 0..STAGES {
            with alloc = wave_alloc_lefts { lefts.push(b.create_block(BlockKind::Normal)) };
            with alloc = wave_alloc_rights { rights.push(b.create_block(BlockKind::Normal)) };
            with alloc = wave_alloc_merges { merges.push(b.create_block(BlockKind::Normal)) };
        }
        let esc_left = b.create_block(BlockKind::Normal);
        let esc_right = b.create_block(BlockKind::Normal);
        let esc_merge = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let mask = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let off8 = b.iconst(Ty::I64, 8);
        let bit0 = b.binary(Op::And, Flags::NONE, mask, one);
        let c0 = b.icmp(IntCond::Ne, bit0, zero);
        b.br(Flags::NONE, c0, (lefts[0], &[]), (rights[0], &[]));

        let mut acc = zero;
        for i in 0..STAGES {
            let s_l = b.slot(16, 3, SlotKind::Temp);
            let s_r = b.slot(16, 3, SlotKind::Temp);
            let i_u128 = u128::try_from(i).unwrap_or(0);

            b.begin(lefts[i]);
            let p_l = b.slot_addr(s_l);
            let lv0 = b.iconst(Ty::I64, i_u128 * 2 + 1);
            let lv1 = b.iconst(Ty::I64, i_u128 * 2 + 2);
            b.store(Flags::NONE, lv0, p_l, 0, MemAttrs::aligned(3));
            b.store(Flags::NONE, lv1, p_l, 8, MemAttrs::aligned(3));
            b.jump((merges[i], &[p_l]));

            b.begin(rights[i]);
            let p_r = b.slot_addr(s_r);
            let rv0 = b.iconst(Ty::I64, i_u128 * 2 + 101);
            let rv1 = b.iconst(Ty::I64, i_u128 * 2 + 202);
            b.store(Flags::NONE, rv0, p_r, 0, MemAttrs::aligned(3));
            b.store(Flags::NONE, rv1, p_r, 8, MemAttrs::aligned(3));
            b.jump((merges[i], &[p_r]));

            b.begin(merges[i]);
            let p = b.param(Ty::PTR);
            let a = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
            let p8 = b.ptr_add(Flags::INBOUNDS, p, off8);
            let c = b.load(Ty::I64, Flags::NONE, p8, 0, MemAttrs::aligned(3));
            let pair = b.binary(Op::Add, Flags::NONE, a, c);
            acc = b.binary(Op::Add, Flags::NONE, acc, pair);
            let next_shift = u128::try_from((i + 1) % 63).unwrap_or(0);
            let sh = b.iconst(Ty::I64, next_shift);
            let shifted = b.binary(Op::Lshr, Flags::NONE, mask, sh);
            let bit = b.binary(Op::And, Flags::NONE, shifted, one);
            let cond = b.icmp(IntCond::Ne, bit, zero);
            if i + 1 < STAGES {
                b.br(Flags::NONE, cond, (lefts[i + 1], &[]), (rights[i + 1], &[]));
            } else {
                b.br(Flags::NONE, cond, (esc_left, &[]), (esc_right, &[]));
            }
        }

        // Trailing dynamic-offset-loaded ptr phi: must NOT be promoted (keeps its 2 slots intact)
        // while remaining evaluable under `eval::run_in` (which refuses `Flags::VOLATILE`).
        let s_el = b.slot(8, 3, SlotKind::Temp);
        let s_er = b.slot(8, 3, SlotKind::Temp);

        b.begin(esc_left);
        let p_el = b.slot_addr(s_el);
        let k7 = b.iconst(Ty::I64, 7);
        b.store(Flags::NONE, k7, p_el, 0, MemAttrs::aligned(3));
        b.jump((esc_merge, &[p_el]));

        b.begin(esc_right);
        let p_er = b.slot_addr(s_er);
        let k9 = b.iconst(Ty::I64, 9);
        b.store(Flags::NONE, k9, p_er, 0, MemAttrs::aligned(3));
        b.jump((esc_merge, &[p_er]));

        b.begin(esc_merge);
        let p_esc = b.param(Ty::PTR);
        let dyn_zero = b.binary(Op::And, Flags::NONE, mask, zero);
        let p_dyn = b.ptr_add(Flags::NONE, p_esc, dyn_zero);
        let v_esc = b.load(Ty::I64, Flags::NONE, p_dyn, 0, MemAttrs::aligned(3));
        let total = b.binary(Op::Add, Flags::NONE, acc, v_esc);
        b.ret(&[total]);

        let Ok(func) = b.finish_checked() else {
            panic!("valid multi-ptr-phi LIR");
        };
        let Ok(out) = scalar_replace(func.view(), alloc) else {
            panic!("scalar_replace failed on multi-ptr-phi CFG");
        };
        if let Err(err) = verify(out.view()) {
            panic!("multi-ptr-phi output failed verify: {err}");
        }
        assert_eq!(
            out.slots.len(),
            2,
            "all {} promotable slots must vanish while 2 volatile-used slots stay:\n{}",
            STAGES * 2,
            print(out.view())
        );

        for sample in [0u128, 1, 0x5555_5555_5555_5555, 0xffff_ffff_ffff_ffff] {
            let Ok(before) = run_in(func.view(), &[Val::Int(sample)], FUEL, alloc) else {
                panic!("eval input failed for sample={sample:#x}");
            };
            let Ok(after) = run_in(out.view(), &[Val::Int(sample)], FUEL, alloc) else {
                panic!("eval output failed for sample={sample:#x}");
            };
            assert_eq!(before, after, "semantics diverged for sample={sample:#x}");
        }
    }
}
