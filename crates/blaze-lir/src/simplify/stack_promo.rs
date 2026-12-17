//! Bounded promotion of direct allocator calls on verified SSA.
//!
//! Walk the reverse use graph in reverse RPO, cutting every retreating CFG edge
//! (including irreducible ones). A pointer passed on such an edge is refused.
//! All remaining dependencies point forward in RPO by SSA dominance, so one
//! reverse walk propagates every refusal, including through joins, to its roots.
//! A previous iteration's pointer cannot survive re-execution of its definition
//! without a loop-carried argument, a memory escape, or a capture. We reject
//! all three. The slot is per call site, and any initialization stays *at* it.

use core::alloc::Allocator;

use super::{
    SimplifyError,
    dce::{
        Item, NONE, clear_code_columns, constant_of, copy_remapped_checked, each,
        for_each_use, scratch_owners, push_iconst_at, push_inst_at,
    },
    escape::AllocRole,
    to_idx, to_u32,
};
use crate::{
    Block, Flags, Func, IntCond, Op, Ty, View,
    cfg::CfgAnalysis,
    func::{FnAttrs, ParamFactsRec, ParamKind, SlotKind, SlotRec},
    verify_in,
};

/// A trusted callee classification. Allocation and deallocation must have
/// no observable effects beyond creating and releasing the fresh storage.
/// Zeroed takes a byte count, **not** calloc's pair of factors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StackAllocRole {
    Ordinary(AllocRole),
    Zeroed { size_arg: usize, align_arg: Option<usize> },
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StackPromoStats {
    pub candidates: u32,
    pub promoted: u32,
    pub deallocs_elided: u32,
    pub refused_size_or_align: u32,
    pub refused_escape: u32,
    pub refused_loop: u32,
}

#[derive(Debug)]
pub struct StackPromoOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: StackPromoStats,
}

#[derive(Clone, Copy)]
enum Edit {
    Keep,
    Slot { size: u32, align: u8, zeroed: bool, sized_free: bool },
    Free(u32),
}

// Layout fields are usize. In particular i8(-1) must not become 255 bytes.
fn layout_word(view: &View<'_>, value: u32) -> Option<u128> {
    if Ty(*view.tys.get(to_idx(value))?) != Ty::int(view.head.ptr_bits)? {
        return None;
    }
    constant_of(view, value)
}

fn layout(
    view: &View<'_>,
    args: &[u32],
    size_arg: usize,
    align_arg: Option<usize>,
    zeroed: bool,
) -> Option<Edit> {
    let size = layout_word(view, *args.get(size_arg)?)?;
    let align = match align_arg {
        Some(index) if index != size_arg => layout_word(view, *args.get(index)?)?,
        Some(_) => return None,
        // Size-only allocators classified by the caller use a 16-byte slot alignment.
        None => 16,
    };
    if !(1..=256).contains(&size) || align > 16 || !align.is_power_of_two() {
        return None;
    }
    Some(Edit::Slot {
        size: u32::try_from(size).ok()?,
        align: u8::try_from(align.trailing_zeros()).ok()?,
        zeroed,
        sized_free: align_arg.is_some(),
    })
}

// Only the original SSA result can authorize removal. Even a select or
// block parameter with one unrelated incoming pointer must retain its free.
fn matching_free(view: &View<'_>, args: &[u32], ptr_arg: usize, edits: &[Edit]) -> Option<u32> {
    let base = *args.get(ptr_arg)?;
    let Edit::Slot { size, align, sized_free, .. } = *edits.get(to_idx(base))? else {
        return None;
    };
    // The symbol classifier maps both free and __rust_dealloc to Dealloc.
    // Require the corresponding ABI as well as the original base.
    if !sized_free {
        return (args.len() == 1).then_some(base);
    }
    if ptr_arg == 0 && args.len() == 3
        && layout_word(view, *args.get(1)?) == Some(u128::from(size))
        && layout_word(view, *args.get(2)?) == Some(1u128 << align)
    {
        return Some(base);
    }
    None
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Refusal {
    None,
    Escape,
    Loop,
}

/// The CFG's reverse postorder is the worklist. Record bad uses on their
/// operands so each definition sees the union of all its consumers' demands.
fn analyze<A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &CfgAnalysis<A>,
    edits: &[Edit],
    refused: &mut [Refusal],
    scratch: blaze_own::Alloc<'_>,
) -> Option<()> {
    // Every block on a cycle lies in the RPO interval of a retreating
    // edge. Overestimate those intervals even for irreducible control flow.
    // Confine a loan created there to its defining block, including its free.
    let mut cyclic = super::scratch_filled(view.blocks(), false, scratch);
    let mut earliest = NONE;
    for &block in cfg.rpo.iter().rev() {
        let rank = cfg.rpo_num(block);
        for &succ in cfg.succs(block) {
            earliest = earliest.min(cfg.rpo_num(succ));
        }
        *cyclic.get_mut(to_idx(block))? = earliest <= rank;
    }
    if cyclic.contains(&true) {
        let owner = scratch_owners(view, scratch);
        for inst in 0..view.len() {
            let current = *owner.get(inst)?;
            let repeated_free = *cyclic.get(to_idx(current))? && matches!(edits.get(inst)?, Edit::Free(_));
            let mut complete = true;
            for_each_use(view, inst, |v| {
                let Some((&source, reason)) = owner.get(to_idx(v)).zip(refused.get_mut(to_idx(v))) else {
                    complete = false;
                    return;
                };
                if source != current && (cyclic.get(to_idx(source)).copied().unwrap_or(true) || repeated_free) {
                    *reason = Refusal::Loop;
                }
            });
            if !complete { return None; }
        }
    }
    // Verification skips dominance checks in unreachable blocks. Treat any
    // reference from them as opaque, even a syntactically matching free.
    for b in 0..view.blocks() {
        if !cfg.is_reachable(to_u32(b)) {
            for inst in view.block(Block(to_u32(b))) {
                *refused.get_mut(inst)? = Refusal::Escape;
                let mut complete = true;
                for_each_use(view, inst, |v| {
                    if let Some(slot) = refused.get_mut(to_idx(v)) {
                        *slot = Refusal::Escape;
                    } else {
                        complete = false;
                    }
                });
                if !complete { return None; }
            }
        }
    }
    for &block in cfg.rpo.iter().rev() {
        for inst in view.block(Block(block)).rev() {
            let reason = *refused.get(inst)?;
            let mut complete = true;
            let mut reject = |v: u32, why: Refusal| {
                if let Some(slot) = refused.get_mut(to_idx(v)) {
                    *slot = (*slot).max(why);
                } else {
                    complete = false;
                }
            };
            let mut operands = view.operands(inst);
            match view.op(inst) {
                Op::PtrAdd | Op::Freeze => reject(operands.value().0, reason),
                Op::Select => {
                    let _ = operands.value();
                    reject(operands.value().0, reason);
                    reject(operands.value().0, reason);
                }
                Op::Load | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp
                    if !view.flags(inst).contains(Flags::VOLATILE) => {}
                Op::Store if !view.flags(inst).contains(Flags::VOLATILE) => {
                    reject(operands.value().0, Refusal::Escape);
                }
                Op::Icmp => {
                    let cond = operands.int_cond();
                    let a = operands.value().index();
                    let b = operands.value().index();
                    let null_check = |p: usize, q: usize| {
                        if !matches!(edits.get(p), Some(Edit::Slot { .. })) || view.op(q) != Op::Null {
                            return false;
                        }
                        // A slot always succeeds. Preserve observable OOM
                        // branches unless the callee promises a non-null result.
                        let mut call = view.operands(p);
                        let _ = call.reference();
                        let sig = view.sig(call.sig());
                        sig.rets.first().and_then(|ret| view.facts(ret)).is_some_and(|facts| {
                            facts.bits & ParamFactsRec::NONNULL != 0
                        })
                    };
                    if !matches!(cond, IntCond::Eq | IntCond::Ne)
                        || !(null_check(a, b) || null_check(b, a))
                    {
                        reject(to_u32(a), Refusal::Escape);
                        reject(to_u32(b), Refusal::Escape);
                    }
                }
                Op::Call if reason == Refusal::None && matches!(edits.get(inst)?, Edit::Free(_)) => {}
                Op::Jump | Op::Br | Op::Switch => {
                    // The condition/scrutinee is an integer. Only edge arguments
                    // can carry pointers.
                    let on_cycle = *cyclic.get(to_idx(block))?;
                    each(view, inst, |item| {
                        if let Item::Edge(edge) = item {
                            if let Some((start, count)) = edge.args {
                                let first = view.block(Block(edge.block)).start;
                                let Some(args) = view.extra.get(start..).and_then(|tail| tail.get(..count)) else {
                                    complete = false;
                                    return;
                                };
                                for (k, &v) in args.iter().enumerate() {
                                    let why = if on_cycle {
                                        Refusal::Loop
                                    } else {
                                        let Some(&why) = first.checked_add(k).and_then(|i| refused.get(i)) else {
                                            complete = false;
                                            return;
                                        };
                                        why
                                    };
                                    let Some(slot) = refused.get_mut(to_idx(v)) else {
                                        complete = false;
                                        return;
                                    };
                                    *slot = (*slot).max(why);
                                }
                            }
                        }
                    });
                }
                // LIR disallows pointer bitcasts. Exposure, address observations,
                // indirect and opaque calls (even pure calls may return aliases),
                // volatile accesses and all unsupported uses disqualify a root.
                Op::Param | Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst
                | Op::Null | Op::Uninit | Op::Add | Op::Sub | Op::Mul | Op::Neg | Op::Udiv | Op::Sdiv
                | Op::Urem | Op::Srem | Op::And | Op::Or | Op::Xor | Op::Not | Op::Shl | Op::Lshr
                | Op::Ashr | Op::Rotl | Op::Rotr | Op::Umulhi | Op::Smulhi | Op::UaddSat | Op::SaddSat
                | Op::UsubSat | Op::SsubSat | Op::Umin | Op::Umax | Op::Smin | Op::Smax
                | Op::UaddOverflow | Op::SaddOverflow | Op::UsubOverflow | Op::SsubOverflow
                | Op::UmulOverflow | Op::SmulOverflow | Op::Clz | Op::Ctz | Op::Popcnt | Op::Bswap
                | Op::Bitrev | Op::Fcmp | Op::Zext | Op::Sext | Op::Trunc | Op::Fpext | Op::Fptrunc
                | Op::FptoUi | Op::FptoSi | Op::UitoFp | Op::SitoFp | Op::Bitcast | Op::Fadd | Op::Fsub
                | Op::Fmul | Op::Fdiv | Op::Frem | Op::FminNum | Op::FmaxNum | Op::Fminimum
                | Op::Fmaximum | Op::Fcopysign | Op::Fneg | Op::Fabs | Op::Sqrt | Op::Floor | Op::Ceil
                | Op::Ftrunc | Op::Nearest | Op::Fround | Op::Fma | Op::Fmuladd | Op::Assume
                | Op::PtrAddr | Op::Expose | Op::FromExposed | Op::PtrWithAddr | Op::FuncAddr
                | Op::DataAddr | Op::TlsAddr | Op::SlotAddr | Op::SlotLive | Op::SlotDead | Op::Load
                | Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::Memcmp | Op::AtomicLoad
                | Op::AtomicStore | Op::AtomicRmw | Op::Cmpxchg | Op::Fence | Op::Splat | Op::Extract
                | Op::Insert | Op::Shuffle | Op::Swizzle | Op::ReduceAdd | Op::ReduceMul | Op::ReduceAnd
                | Op::ReduceOr | Op::ReduceXor | Op::ReduceUmin | Op::ReduceUmax | Op::ReduceSmin
                | Op::ReduceSmax | Op::ReduceFadd | Op::ReduceFmul | Op::ReduceFmin | Op::ReduceFmax
                | Op::Bitmask | Op::MaskedLoad | Op::MaskedStore | Op::Gather | Op::Scatter | Op::Call
                | Op::CallIndirect | Op::TargetIntrinsic | Op::Asm | Op::Project | Op::FrameAddress
                | Op::ReturnAddress | Op::StackPointer | Op::Return | Op::Unreachable | Op::Trap
                | Op::Resume | Op::Invoke | Op::InvokeIndirect | Op::TailCall | Op::TailCallIndirect
                | Op::AsmBr | Op::Suspend | Op::Cancelled | Op::AddrSpaceCast | Op::GpuBarrier
                | Op::SubgroupOp | Op::GpuBuiltin | Op::GpuDiscard | Op::GpuDeriv | Op::TexSample
                | Op::RayQuery | Op::DynAlloca | Op::StackSave | Op::StackRestore => {
                    for_each_use(view, inst, |v| reject(v, Refusal::Escape));
                }
            }
            if !complete { return None; }
        }
    }
    Some(())
}

/// Promote fixed layouts up to 256 bytes and alignment 16. The classifier
/// receives a function reference index and the number of actual arguments.
pub fn stack_promo<A: Allocator + Copy>(
    view: View<'_>,
    classify: impl Fn(u32, usize) -> StackAllocRole,
    alloc: A,
) -> Result<StackPromoOutput<A>, SimplifyError> {
    let invalid = |inst| SimplifyError::Refused {
        inst, what: "stack promotion index outside its column",
    };
    let mut stats = StackPromoStats::default();
    let allocator = blaze_own::Erased::new(alloc);
    let scratch = allocator.handle();
    let mut edits = super::scratch_filled(view.len(), Edit::Keep, scratch);
    for (inst, slot) in edits.iter_mut().enumerate() {
        if view.op(inst) != Op::Call {
            continue;
        }
        let mut operands = view.operands(inst);
        let callee = operands.reference().0;
        let sig = view.sig(operands.sig());
        let args = operands.values().0;
        let (size, align, zeroed) = match classify(callee, args.len()) {
            StackAllocRole::Ordinary(AllocRole::Alloc { size_arg, align_arg }) => {
                (size_arg, align_arg, false)
            }
            StackAllocRole::Zeroed { size_arg, align_arg } => (size_arg, align_arg, true),
            StackAllocRole::Ordinary(
                AllocRole::Dealloc { .. } | AllocRole::EscapingCall | AllocRole::NonEscapingCall,
            ) => continue,
        };
        stats.candidates += 1;
        if Ty(*view.tys.get(inst).ok_or_else(|| invalid(inst))?) != Ty::PTR
            || sig.rets.is_empty()
            || sig.bits != 0
            || sig.params.iter().chain(sig.rets).any(|p| p.kind != ParamKind::Value.to_byte())
        {
            stats.refused_escape += 1;
        } else if let Some(edit @ Edit::Slot { size, align, .. }) =
            layout(&view, args, size, align, zeroed)
        {
            if sig.rets.first().and_then(|ret| view.facts(ret)).is_some_and(|facts| {
                facts.align > align || facts.deref > u64::from(size) || facts.range != 0
            }) {
                stats.refused_escape += 1;
                continue;
            }
            *slot = edit;
        } else {
            stats.refused_size_or_align += 1;
        }
    }
    if stats.candidates == stats.refused_size_or_align + stats.refused_escape {
        return Ok(StackPromoOutput { func: view.to_func_in(alloc), stats });
    }
    // Definitions can follow their uses in layout order. Resolve frees only
    // after all candidates have been collected.
    for inst in 0..view.len() {
        if view.op(inst) != Op::Call || !Ty(*view.tys.get(inst).ok_or_else(|| invalid(inst))?).is_none() {
            continue;
        }
        let mut operands = view.operands(inst);
        let callee = operands.reference().0;
        let sig = view.sig(operands.sig());
        let args = operands.values().0;
        if let StackAllocRole::Ordinary(AllocRole::Dealloc { ptr_arg }) = classify(callee, args.len()) {
            if sig.bits != 0 || sig.params.iter().any(|p| p.kind != ParamKind::Value.to_byte()) {
                continue;
            }
            if let Some(base) = matching_free(&view, args, ptr_arg, &edits) {
                *edits.get_mut(inst).ok_or_else(|| invalid(inst))? = Edit::Free(base);
            }
        }
    }

    let cfg = CfgAnalysis::build(&view, alloc);
    let mut refused = super::scratch_filled(view.len(), Refusal::None, scratch);
    analyze(&view, &cfg, &edits, &mut refused, scratch).ok_or_else(|| invalid(0))?;
    // A parked coroutine needs frame storage. Naked functions have no prologue.
    let no_slot = view.ops.contains(&Op::Suspend.to_byte()) || view.head.attrs & FnAttrs::NAKED != 0;
    for (edit, reason) in edits.iter().zip(refused.iter_mut()) {
        if let Edit::Slot { .. } = edit {
            if no_slot {
                *reason = Refusal::Escape;
            }
            match *reason {
                Refusal::None => stats.promoted += 1,
                Refusal::Escape => stats.refused_escape += 1,
                Refusal::Loop => stats.refused_loop += 1,
            }
        }
    }
    if stats.promoted == 0 {
        return Ok(StackPromoOutput { func: view.to_func_in(alloc), stats });
    }

    // Number results first, including the three extra instructions for
    // zeroed allocations. This also handles forward operand references.
    let mut values = super::scratch_filled(view.len(), NONE, scratch);
    let mut next = 0u32;
    for (inst, edit) in edits.iter_mut().enumerate() {
        let width = match *edit {
            Edit::Slot { zeroed, .. } if refused.get(inst) == Some(&Refusal::None) => {
                if zeroed { 4 } else { 1 }
            }
            Edit::Free(base) if refused.get(to_idx(base)) == Some(&Refusal::None) => {
                stats.deallocs_elided += 1;
                continue;
            }
            Edit::Keep | Edit::Slot { .. } | Edit::Free(_) => {
                *edit = Edit::Keep;
                1
            }
        };
        *values.get_mut(inst).ok_or_else(|| invalid(inst))? = next;
        next = next.checked_add(width).ok_or(SimplifyError::Refused {
            inst, what: "too many values after stack promotion",
        })?;
    }
    let mut func = view.to_func_in(alloc);
    clear_code_columns(&mut func);
    for b in 0..view.blocks() {
        func.block_starts.push(to_u32(func.ops.len()));
        func.block_kinds.push(*view.block_kinds.get(b).ok_or_else(|| invalid(0))?);
        for inst in view.block(Block(to_u32(b))) {
            match *edits.get(inst).ok_or_else(|| invalid(inst))? {
                Edit::Keep => {
                    copy_remapped_checked(&view, inst, &values, None, &mut func)?;
                }
                Edit::Free(_) => {}
                Edit::Slot { size, align, zeroed, .. } => {
                    let slot = to_u32(func.slots.len());
                    func.slots.push(SlotRec { size, align, kind: SlotKind::Temp.to_byte(), pad: [0; 2] });
                    let loc = *view.locs.get(inst).ok_or_else(|| invalid(inst))?;
                    let ptr = push_inst_at(&mut func, Op::SlotAddr, Flags::NONE, Ty::PTR, slot, 0, loc);
                    if zeroed {
                        let bits = view.head.ptr_bits;
                        let byte = push_iconst_at(bits, &mut func, Ty::I8, 0, loc);
                        let count = push_iconst_at(bits, &mut func, Ty::I32, u64::from(size), loc);
                        let at = to_u32(func.extra.len());
                        func.extra.extend_from_slice(&[ptr, byte, count]);
                        push_inst_at(&mut func, Op::Memset, Flags::NONE, Ty::NONE, at, 0, loc);
                    }
                }
            }
        }
    }
    if u32::try_from(func.extra.len()).is_err() || u32::try_from(func.slots.len()).is_err() {
        return Err(SimplifyError::Refused { inst: 0, what: "stack promotion past LIR's columns" });
    }
    verify_in(func.view(), alloc).map_err(SimplifyError::Verify)?;
    Ok(StackPromoOutput { func, stats })
}

#[cfg(test)]
mod tests {
    use blaze_own::{
        DropWith, LinearGuard,
        testing::{TestHeap, heap},
    };

    use super::{StackAllocRole, stack_promo};
    use crate::{
        simplify::sound_tests::{must_ok, must_some},
        BlockKind, Builder, Flags, Func, IntCond, Op, Ty, View,
        builder::{MemAttrs, Param, Variadic},
        func::{Conv, ParamFactsRec, RefId, RefKind},
        interp::{self, CalleeProvider, EvalMem, EvalOutcome, SimVal},
        simplify::{escape::AllocRole, sroa},
        verify,
    };

    const WORD: Param = Param::of(Ty::I64);
    const PTR: Param = Param::of(Ty::PTR);
    const ALLOC_ARGS: [Param; 3] = [WORD, WORD, PTR];
    const FREE_ARGS: [Param; 3] = [PTR, WORD, WORD];

    fn builder(args: &[Param], results: &[Param]) -> Builder<TestHeap> {
        let mut b = Builder::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, args, results);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        b
    }

    // A one-cell pool for the interpreter. The private backing buffer is seeded dirty.
    // Each executed caller releases its only loan before taking another one, so release
    // needs no bookkeeping and only the caller's return value is observable.
    struct Pool {
        allocate: Func<TestHeap>,
        release: Func<TestHeap>,
    }

    impl Pool {
        fn new(zeroed: bool) -> Self {
            let mut b = builder(&ALLOC_ARGS, &[PTR]);
            let size = b.param(Ty::I64);
            let _align = b.param(Ty::I64);
            let cell = b.param(Ty::PTR);
            if zeroed {
                let zero = b.iconst(Ty::I8, 0);
                b.bulk(Op::Memset, Flags::NONE, cell, zero, size, MemAttrs::default());
            }
            b.ret(&[cell]);
            let allocate = must_ok(b.finish_checked());
            let mut b = builder(&FREE_ARGS, &[]);
            for param in FREE_ARGS {
                let _ = b.param(param.ty);
            }
            b.ret(&[]);
            Self { allocate, release: must_ok(b.finish_checked()) }
        }

        fn run(&self, view: View<'_>, input: u128) -> EvalOutcome {
            must_ok(verify::verify_in(view, TestHeap));
            let alloc = heap().alloc();
            let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
            let id = mem.alloc_bytes(&[0xa5; 32], false, 4, alloc);
            let args = [SimVal::Ptr { alloc: id.0, offset: 0 }, SimVal::Scalar(input)];
            interp::eval(view, &args, &mut mem, self, alloc).outcome
        }
    }

    impl CalleeProvider for Pool {
        fn lookup_callee_from(&self, caller: View<'_>, id: RefId) -> Option<View<'_>> {
            [self.allocate.view(), self.release.view()].get(super::to_idx(caller.reference(id).place)).copied()
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Case {
        Local,
        Zeroed,
        Return,
        Store,
        Call,
        Address,
        InteriorFree,
        SelectedFree,
        WrongSizeFree,
        ReturningFree,
        Identity,
        Layout(Option<u128>, u128),
        Carried,
        LoopExit,
        PerIteration,
    }

    fn program(case: Case) -> Func<TestHeap> {
        let mut b = builder(&[PTR, WORD], &[if case == Case::Return { PTR } else { WORD }]);
        let cell = b.param(Ty::PTR);
        let input = b.param(Ty::I64);
        let allocate = b.reference(RefKind::Func, 0);
        let free = b.reference(RefKind::Func, 1);
        let standard = matches!(case, Case::Layout(..));
        let params = if standard { &ALLOC_ARGS[..2] } else { &ALLOC_ARGS[..] };
        let get = b.sig(Conv::C, Variadic::No, params, &[PTR]);
        let put = b.sig(Conv::C, Variadic::No, &FREE_ARGS, &[]);
        let (size, align) = if let Case::Layout(size, align) = case {
            (size.map_or(input, |n| b.iconst(Ty::I64, n)), b.iconst(Ty::I64, align))
        } else {
            (b.iconst(Ty::I64, 32), b.iconst(Ty::I64, 16))
        };

        let loop_state = if matches!(case, Case::Carried | Case::LoopExit | Case::PerIteration) {
            let header = b.create_block(BlockKind::Normal);
            let zero = b.iconst(Ty::I64, 0);
            if case == Case::Carried {
                b.jump((header, &[zero, zero, cell]));
            } else {
                b.jump((header, &[zero, zero]));
            }
            b.begin(header);
            let i = b.param(Ty::I64);
            let sum = b.param(Ty::I64);
            let previous = if case == Case::Carried { Some(b.param(Ty::PTR)) } else { None };
            Some((header, i, sum, previous))
        } else {
            None
        };

        let args = [size, align, cell];
        let p = b.call(Flags::NONE, allocate, get, &args[..params.len()]);
        let offset = b.iconst(Ty::I64, 24);
        let last = b.ptr_add(Flags::NONE, p, offset);
        match case {
            Case::Return => b.ret(&[p]),
            Case::Store => {
                b.store(Flags::NONE, last, cell, 0, MemAttrs::default());
                b.ret(&[input]);
            }
            Case::Call => {
                let opaque = b.reference(RefKind::Func, 2);
                let sig = b.sig(Conv::C, Variadic::No, &[PTR], &[]);
                let next = b.create_block(BlockKind::Normal);
                b.jump((next, &[last]));
                b.begin(next);
                let alias = b.param(Ty::PTR);
                let _ = b.call(Flags::NONE, opaque, sig, &[alias]);
                b.ret(&[input]);
            }
            Case::Address => {
                let bits = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, last);
                b.ret(&[bits]);
            }
            Case::Identity => {
                let same = b.icmp(IntCond::Eq, p, cell);
                let answer = b.select(Flags::NONE, same, size, input);
                b.ret(&[answer]);
            }
            Case::SelectedFree => {
                let cond = b.icmp(IntCond::Eq, input, size);
                let alias = b.select(Flags::NONE, cond, p, cell);
                let _ = b.call(Flags::NONE, free, put, &[alias, size, align]);
                b.ret(&[input]);
            }
            Case::WrongSizeFree => {
                let _ = b.call(Flags::NONE, free, put, &[p, offset, align]);
                b.ret(&[input]);
            }
            Case::ReturningFree => {
                let returning = b.sig(Conv::C, Variadic::No, &FREE_ARGS, &[WORD]);
                let result = b.call(Flags::NONE, free, returning, &[p, size, align]);
                b.ret(&[result]);
            }
            Case::InteriorFree | Case::Layout(..) => {
                let base = if case == Case::InteriorFree { last } else { p };
                let _ = b.call(Flags::NONE, free, put, &[base, size, align]);
                b.ret(&[input]);
            }
            Case::Local | Case::Zeroed => {
                if case == Case::Local {
                    b.store(Flags::NONE, input, last, 0, MemAttrs::default());
                }
                let mut result = b.load(Ty::I64, Flags::NONE, last, 0, MemAttrs::default());
                if case == Case::Zeroed {
                    for offset in [0, 8, 16] {
                        let word = b.load(Ty::I64, Flags::NONE, p, offset, MemAttrs::default());
                        result = b.binary(Op::Or, Flags::NONE, result, word);
                    }
                }
                let _ = b.call(Flags::NONE, free, put, &[p, size, align]);
                b.ret(&[result]);
            }
            Case::Carried | Case::LoopExit | Case::PerIteration => {
                let (header, i, sum, previous) = must_some(loop_state);
                let one = b.iconst(Ty::I64, 1);
                let next = b.binary(Op::Add, Flags::NONE, i, one);
                b.store(Flags::NONE, next, last, 0, MemAttrs::default());
                let source = previous.unwrap_or(last);
                let value = b.load(Ty::I64, Flags::NONE, source, 0, MemAttrs::default());
                let total = b.binary(Op::Add, Flags::NONE, sum, value);
                let more = b.icmp(IntCond::Ult, next, input);
                let exit = b.create_block(BlockKind::Normal);
                if case == Case::Carried {
                    b.br(Flags::NONE, more, (header, &[next, total, last]), (exit, &[]));
                } else {
                    if case == Case::PerIteration {
                        let _ = b.call(Flags::NONE, free, put, &[p, size, align]);
                    }
                    b.br(Flags::NONE, more, (header, &[next, total]), (exit, &[]));
                }
                b.begin(exit);
                if case == Case::LoopExit {
                    let final_word = b.load(Ty::I64, Flags::NONE, last, 0, MemAttrs::default());
                    b.ret(&[final_word]);
                } else {
                    b.ret(&[total]);
                }
            }
        }
        must_ok(b.finish_checked())
    }

    fn role(view: View<'_>, id: u32) -> AllocRole {
        match view.reference(RefId(id)).place {
            0 => AllocRole::Alloc { size_arg: 0, align_arg: Some(1) },
            1 => AllocRole::Dealloc { ptr_arg: 0 },
            2.. => AllocRole::EscapingCall,
        }
    }

    fn classify(view: View<'_>, case: Case, id: u32) -> StackAllocRole {
        if case == Case::Zeroed && view.reference(RefId(id)).place == 0 {
            return StackAllocRole::Zeroed { size_arg: 0, align_arg: Some(1) };
        }
        StackAllocRole::Ordinary(role(view, id))
    }

    fn differential(case: Case, examples: &[(u128, u128)]) {
        let input = program(case);
        let view = input.view();
        let out = must_ok(stack_promo(view, |id, _| classify(view, case, id), TestHeap));
        assert_eq!(out.stats.candidates, 1);
        assert_eq!(out.stats.promoted, 1);
        assert_eq!(out.stats.deallocs_elided, 1);
        let promoted = out.func.view();
        assert_eq!(promoted.slots.len(), 1);
        assert_eq!((promoted.slots[0].size, promoted.slots[0].align), (32, 4));
        assert_eq!((0..promoted.len()).filter(|&i| promoted.op(i) == Op::SlotAddr).count(), 1);
        assert!(!(0..promoted.len()).any(|i| promoted.op(i) == Op::Call));
        if case == Case::Zeroed {
            assert!((0..promoted.len()).any(|i| promoted.op(i) == Op::Memset));
        }
        let scalar = must_ok(sroa::scalar_replace(promoted, TestHeap));
        let pool = Pool::new(case == Case::Zeroed);
        for &(arg, expected) in examples {
            let before = pool.run(view, arg);
            assert_eq!(before, EvalOutcome::Returned([expected, 0], 1));
            assert_eq!(pool.run(promoted, arg), before);
            assert_eq!(pool.run(scalar.view(), arg), before);
        }
    }

    fn refused(case: Case) {
        let input = program(case);
        let view = input.view();
        let out = must_ok(stack_promo(view, |id, _| classify(view, case, id), TestHeap));
        assert_eq!(out.stats.candidates, 1, "{case:?}");
        assert_eq!(out.stats.promoted, 0, "{case:?}");
        assert_eq!(out.stats.deallocs_elided, 0);
        if matches!(case, Case::Layout(..)) {
            assert_eq!(out.stats.refused_size_or_align, 1);
        } else if matches!(case, Case::Carried | Case::LoopExit) {
            assert_eq!(out.stats.refused_loop, 1);
        } else {
            assert_eq!(out.stats.refused_escape, 1);
        }
        let after = out.func.view();
        must_ok(verify::verify_in(after, TestHeap));
        assert!(after.slots.is_empty());
        assert!((0..after.len()).any(|i| {
            after.op(i) == Op::Call && after.reference(after.operands(i).reference()).place == 0
        }));
    }

    #[test]
    fn local_buffer_survives_promotion_and_sroa() {
        let max = u128::from(u64::MAX);
        differential(Case::Local, &[(0, 0), (42, 42), (max, max)]);
    }

    #[test]
    fn zeroed_allocation_initializes_every_word() {
        differential(Case::Zeroed, &[(42, 0)]);
    }

    #[test]
    fn zero_fill_and_free_remap_edge_arguments_and_keep_an_unrelated_free() {
        let mut b = builder(&[PTR], &[WORD]);
        let other = b.param(Ty::PTR);
        let allocate = b.reference(RefKind::Func, 0);
        let free = b.reference(RefKind::Func, 1);
        let get = b.sig(Conv::C, Variadic::No, &[WORD, WORD], &[PTR]);
        let put = b.sig(Conv::C, Variadic::No, &FREE_ARGS, &[]);
        let size = b.iconst(Ty::I64, 32);
        let align = b.iconst(Ty::I64, 16);
        let ptr = b.call(Flags::NONE, allocate, get, &[size, align]);
        let next = b.create_block(BlockKind::Normal);
        b.jump((next, &[ptr, other]));
        b.begin(next);
        let alias = b.param(Ty::PTR);
        let unrelated = b.param(Ty::PTR);
        let word = b.load(Ty::I64, Flags::NONE, alias, 0, MemAttrs::default());
        let _ = b.call(Flags::NONE, free, put, &[ptr, size, align]);
        let _ = b.call(Flags::NONE, free, put, &[unrelated, size, align]);
        b.ret(&[word]);
        let input = must_ok(b.finish_checked());
        let view = input.view();
        let out = must_ok(stack_promo(view, |id, _| classify(view, Case::Zeroed, id), TestHeap));
        assert_eq!(out.stats.promoted, 1);
        assert_eq!(out.stats.deallocs_elided, 1);
        let after = out.func.view();
        must_ok(verify::verify_in(after, TestHeap));
        let block = after.block(crate::Block(1));
        let mut calls = block.clone().filter(|&i| after.op(i) == Op::Call);
        let mut call = after.operands(must_some(calls.next()));
        assert!(calls.next().is_none());
        assert_eq!(call.reference(), free);
        let _ = call.sig();
        assert_eq!(call.values().0[0], super::to_u32(block.start + 1));
    }

    #[test]
    fn returned_base_escapes() {
        refused(Case::Return);
    }

    #[test]
    fn storing_derived_pointer_to_parameter_escapes() {
        refused(Case::Store);
    }

    #[test]
    fn opaque_call_captures_forwarded_pointer() {
        refused(Case::Call);
    }

    #[test]
    fn address_observations_and_unproven_frees_are_unsafe() {
        refused(Case::Address);
        refused(Case::Identity);
        refused(Case::InteriorFree);
        refused(Case::SelectedFree);
        refused(Case::WrongSizeFree);
        refused(Case::ReturningFree);
    }

    #[test]
    fn layout_must_be_constant_bounded_and_aligned() {
        for (size, alignment) in [
            (Some(257), 8), (Some(32), 32), (None, 8), (Some(u128::from(u64::MAX)), 8),
            (Some(0), 8), (Some(32), 0), (Some(32), 3),
        ] {
            refused(Case::Layout(size, alignment));
        }
    }

    fn check_size_only_allocator(nonnull: bool) {
        let mut b = builder(&[WORD], &[WORD]);
        let input = b.param(Ty::I64);
        let allocator = b.reference(RefKind::Func, 0);
        let free = b.reference(RefKind::Func, 1);
        let mut ret = PTR;
        if nonnull {
            ret.facts.bits = ParamFactsRec::NONNULL;
        }
        let get = b.sig(Conv::C, Variadic::No, &[WORD], &[ret]);
        let put = b.sig(Conv::C, Variadic::No, &[PTR], &[]);
        let size = b.iconst(Ty::I64, 32);
        let ptr = b.call(Flags::NONE, allocator, get, &[size]);
        let null = b.null();
        let oom = b.icmp(IntCond::Eq, ptr, null);
        let failure = b.create_block(BlockKind::Normal);
        let success = b.create_block(BlockKind::Normal);
        b.br(Flags::NONE, oom, (failure, &[]), (success, &[ptr]));
        b.begin(failure);
        b.ret(&[size]);
        b.begin(success);
        let alias = b.param(Ty::PTR);
        b.store(Flags::NONE, input, alias, 0, MemAttrs::default());
        let word = b.load(Ty::I64, Flags::NONE, alias, 0, MemAttrs::default());
        let _ = b.call(Flags::NONE, free, put, &[ptr]);
        b.ret(&[word]);
        let func = must_ok(b.finish_checked());
        let view = func.view();
        let classify = |id| {
            if view.reference(RefId(id)).place == 0 {
                AllocRole::Alloc { size_arg: 0, align_arg: None }
            } else {
                AllocRole::Dealloc { ptr_arg: 0 }
            }
        };
        let out = must_ok(crate::escape::promote_heap_to_stack(view, classify, TestHeap));
        if !nonnull {
            assert_eq!(out.stats.promoted_to_stack, 0);
            assert_eq!(out.stats.deallocs_elided, 0);
            assert_eq!(out.func.view().ops, view.ops);
            return;
        }
        assert_eq!(out.stats.promoted_to_stack, 1);
        assert_eq!(out.stats.deallocs_elided, 1);
        must_ok(verify::verify_in(out.func.view(), TestHeap));
        let alloc = heap().alloc();
        let mut mem = LinearGuard::new(EvalMem::new(), |mem| mem.drop_with(alloc));
        let result = interp::eval(
            out.func.view(), &[SimVal::Scalar(73)], &mut mem, &interp::NoCallees, alloc,
        );
        assert_eq!(result.outcome, EvalOutcome::Returned([73, 0], 1));
    }

    #[test]
    fn size_only_allocator_oom_branch_requires_a_nonnull_proof() {
        check_size_only_allocator(false);
        check_size_only_allocator(true);
    }

    #[test]
    fn optimizer_entry_enforces_the_same_size_limit() {
        for (size, expected) in [(256, 1), (257, 0)] {
            let input = program(Case::Layout(Some(size), 16));
            let view = input.view();
            let out = must_ok(crate::simplify::escape::promote_heap_to_stack(
                view,
                |id| role(view, id),
                TestHeap,
            ));
            assert_eq!(out.stats.promoted_to_stack, expected);
            assert_eq!(out.stats.deallocs_elided, expected);
        }
    }

    #[test]
    fn iteration_loan_cannot_cross_a_backedge_or_exit() {
        refused(Case::Carried);
        refused(Case::LoopExit);
    }

    #[test]
    fn iteration_local_loan_reuses_a_single_slot() {
        differential(Case::PerIteration, &[(1, 1), (5, 15), (17, 153)]);
    }
}
