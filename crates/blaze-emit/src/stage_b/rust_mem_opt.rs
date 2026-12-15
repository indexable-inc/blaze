//! Ownership-based elimination of Rust heap temporaries and stack-slot coloring.
#![blaze::sans_io]

use blaze_lir::cfg::CfgAnalysis;
use blaze_lir::func::{FnAttrs, SigRec, SlotId, SlotKind, SlotRec};
use blaze_lir::op::Values;
use blaze_lir::{Block, Flags, Func, IntCond, Op, Ty, Value, View};
use blaze_own::cap::{Soa, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};

use super::pgo_inline_outline::CalleeProvider;
use super::{FixupSite, FuncWriter, NONE_U32, StageBOptError, const_int_of, for_each_plain_target, guard_vec};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RustMemOptConfig {
    pub max_heap2stack_bytes: u32,
    pub max_heap2stack_align: u32,
    pub enable_heap2stack: bool,
    pub enable_heapfwd: bool,
    pub enable_stackcolor: bool,
}

impl Default for RustMemOptConfig {
    fn default() -> Self {
        Self {
            max_heap2stack_bytes: 256,
            max_heap2stack_align: 64,
            enable_heap2stack: true,
            enable_heapfwd: true,
            enable_stackcolor: true,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RustMemOptStats {
    pub heap2stack_eliminated: u32,
    pub heapfwd_eliminated: u32,
    pub stackcolor_slots_merged: u32,
    pub stackcolor_bytes_saved: u32,
}

pub struct RustMemOptOutput<'a> {
    pub func: Func<Alloc<'a>>,
    pub stats: RustMemOptStats,
    pub changed: bool,
}

pub(crate) trait RustMemOptPlantPolicy {
    #[cfg(test)]
    const PLANT_ESCAPE_UNSAFE_HEAP2STACK: bool;
    #[cfg(test)]
    const PLANT_OVERLAP_STACK_COLOR: bool;
}

pub(crate) struct NoRustMemPlant;

impl RustMemOptPlantPolicy for NoRustMemPlant {
    #[cfg(test)]
    const PLANT_ESCAPE_UNSAFE_HEAP2STACK: bool = false;
    #[cfg(test)]
    const PLANT_OVERLAP_STACK_COLOR: bool = false;
}

#[cfg(test)]
pub(crate) struct EscapeUnsafeHeap2Stack;

#[cfg(test)]
impl RustMemOptPlantPolicy for EscapeUnsafeHeap2Stack {
    const PLANT_ESCAPE_UNSAFE_HEAP2STACK: bool = true;
    const PLANT_OVERLAP_STACK_COLOR: bool = false;
}

#[cfg(test)]
pub(crate) struct OverlapStackColorSlots;

#[cfg(test)]
impl RustMemOptPlantPolicy for OverlapStackColorSlots {
    const PLANT_ESCAPE_UNSAFE_HEAP2STACK: bool = false;
    const PLANT_OVERLAP_STACK_COLOR: bool = true;
}

fn plant_escape<P: RustMemOptPlantPolicy>() -> bool {
    #[cfg(test)]
    { P::PLANT_ESCAPE_UNSAFE_HEAP2STACK }
    #[cfg(not(test))]
    { false }
}

fn plant_overlap<P: RustMemOptPlantPolicy>() -> bool {
    #[cfg(test)]
    { P::PLANT_OVERLAP_STACK_COLOR }
    #[cfg(not(test))]
    { false }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AllocCallKind {
    Alloc,
    AllocZeroed,
    Dealloc,
}

fn canonical_rust_symbol(name: &str) -> &str {
    let name = name.strip_prefix("::").unwrap_or(name);
    // Rust paths can carry a trailing legacy symbol hash.
    if let Some((path, hash)) = name.rsplit_once("::")
        && hash.len() == 17
        && hash.as_bytes()[0] == b'h'
        && hash.as_bytes()[1..].iter().all(u8::is_ascii_hexdigit)
    {
        return path;
    }
    name
}

fn allocator_call<'v, C: CalleeProvider>(
    view: View<'v>,
    inst: usize,
    callees: &C,
) -> Option<(AllocCallKind, Values<'v>)> {
    if view.op(inst) != Op::Call {
        return None;
    }
    let mut operands = view.operands(inst);
    let name = callees.lookup_callee_from(view, operands.reference())?.name;
    let sig = view.sig(operands.sig());
    let args = operands.values();
    if sig.bits & SigRec::VARIADIC != 0 || sig.params.len() != args.len() {
        return None;
    }

    let symbol = canonical_rust_symbol(name);
    let kind = if matches!(symbol,
        "__rust_alloc" | "alloc::alloc::alloc" | "alloc::alloc::__rust_alloc"
        | "core::alloc::alloc" | "core::alloc::__rust_alloc" | "std::alloc::alloc"
    ) {
        AllocCallKind::Alloc
    } else if matches!(symbol,
        "__rust_alloc_zeroed" | "alloc::alloc::alloc_zeroed" | "alloc::alloc::__rust_alloc_zeroed"
        | "core::alloc::alloc_zeroed" | "core::alloc::__rust_alloc_zeroed"
        | "std::alloc::alloc_zeroed"
    ) {
        AllocCallKind::AllocZeroed
    } else if matches!(symbol,
        "__rust_dealloc" | "alloc::alloc::dealloc" | "alloc::alloc::__rust_dealloc"
        | "core::alloc::dealloc" | "core::alloc::__rust_dealloc" | "std::alloc::dealloc"
    ) {
        AllocCallKind::Dealloc
    } else {
        return None;
    };
    let result = view.ty(Value(inst as u32));
    let integers = match kind {
        AllocCallKind::Dealloc if result == Ty::NONE && args.len() == 3
            && view.ty(args.get(0)) == Ty::PTR => &args.0[1..],
        AllocCallKind::Alloc | AllocCallKind::AllocZeroed
            if result == Ty::PTR && args.len() == 2 => args.0,
        AllocCallKind::Alloc | AllocCallKind::AllocZeroed | AllocCallKind::Dealloc => return None,
    };
    integers.iter().all(|&id| {
        let ty = view.ty(Value(id));
        ty.is_scalar() && ty.is_int()
    }).then_some((kind, args))
}

fn same_int(view: View<'_>, a: Value, b: Value) -> bool {
    a == b || const_int_of(view, a.index()).is_some_and(|(bits, _)| {
        const_int_of(view, b.index()).is_some_and(|(other, _)| bits == other)
    })
}

/// Propagate possible provenance across pointer arithmetic and explicit CFG arguments.
fn trace_pointers(view: View<'_>, tags: &mut [u64]) {
    loop {
        let mut changed = false;
        for inst in 0..view.len() {
            if view.op(inst) == Op::PtrAdd {
                let base = view.operands(inst).value().index();
                let next = tags[inst] | tags[base];
                changed |= next != tags[inst];
                tags[inst] = next;
            }
            for_each_plain_target(view, inst, |target| {
                for (param, arg) in view.params(target.block).zip(target.args.iter()) {
                    let next = tags[param] | tags[arg.index()];
                    changed |= next != tags[param];
                    tags[param] = next;
                }
            });
        }
        if !changed {
            break;
        }
    }
}

fn memory_pointer_operand(op: Op, operand: usize) -> bool {
    (operand == 0 && matches!(op, Op::Load | Op::Memset | Op::PtrAdd))
        || (operand == 1 && op == Op::Store)
        || (operand < 2 && matches!(op, Op::Memcpy | Op::Memmove | Op::Memcmp))
}

fn mutates_source(op: Op) -> bool {
    matches!(
        op,
        Op::Store | Op::Memcpy | Op::Memmove | Op::Memset | Op::AtomicStore | Op::AtomicRmw
            | Op::Cmpxchg | Op::Call | Op::CallIndirect | Op::Invoke | Op::InvokeIndirect
            | Op::Asm | Op::AsmBr | Op::MaskedStore | Op::Scatter | Op::TargetIntrinsic
            | Op::SlotLive | Op::SlotDead | Op::StackRestore | Op::Suspend | Op::Fence
            | Op::AtomicLoad | Op::GpuBarrier | Op::RayQuery
    )
}

fn aborts_on_null<C: CalleeProvider>(view: View<'_>, callees: &C, block: Block) -> bool {
    let terminator = view.terminator(block);
    if !matches!(view.op(terminator), Op::Trap | Op::Unreachable) {
        return false;
    }
    (view.block(block).start..terminator).all(|inst| {
        let op = view.op(inst);
        matches!(op, Op::Param | Op::Iconst | Op::IconstWide | Op::DataAddr)
            || op == Op::Call && inst + 1 == terminator
            && callees.lookup_callee_from(view, view.operands(inst).reference()).is_some_and(|info| {
                (view.head.attrs & FnAttrs::NOUNWIND != 0
                    || info.view.head.attrs & FnAttrs::NOUNWIND != 0)
                    && matches!(
                        canonical_rust_symbol(info.name),
                        "alloc::alloc::handle_alloc_error" | "std::alloc::handle_alloc_error"
                            | "alloc::alloc::oom" | "std::alloc::oom"
                            | "std::process::abort" | "core::intrinsics::abort"
                            | "core::panicking::panic_nounwind" | "core::panicking::panic_cannot_unwind"
                    )
            })
    })
}

fn alloc_base_address(view: View<'_>, pointer: Value, root: usize) -> bool {
    let mut pointer = pointer;
    for _ in 0..view.len() {
        if pointer.index() == root {
            return true;
        }
        if view.op(pointer.index()) != Op::PtrAdd {
            return false;
        }
        let mut operands = view.operands(pointer.index());
        pointer = operands.value();
        if !const_int_of(view, operands.value().index()).is_some_and(|(bits, _)| bits == 0) {
            return false;
        }
    }
    false
}

fn null_compare(view: View<'_>, inst: usize, root: usize) -> Option<bool> {
    if view.op(inst) != Op::Icmp {
        return None;
    }
    let mut operands = view.operands(inst);
    let cond = operands.int_cond();
    let a = operands.value().index();
    let b = operands.value().index();
    let is_address = |i| {
        view.op(i) == Op::PtrAddr && alloc_base_address(view, Value(view.data[i]), root)
    };
    let is_zero = |i| const_int_of(view, i).is_some_and(|(bits, _)| bits == 0);
    if !(is_address(a) && is_zero(b) || is_address(b) && is_zero(a)) {
        return None;
    }
    match cond {
        IntCond::Eq => Some(false),
        IntCond::Ne => Some(true),
        IntCond::Ult | IntCond::Ule | IntCond::Ugt | IntCond::Uge
        | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum HeapUse {
    None,
    Pointer,
    Address,
    Compare(bool),
    Copy(Value),
    Read,
    Derived,
    Free,
}

#[derive(Clone, Copy)]
enum Rewrite {
    Keep,
    Delete,
    Alias(Value),
    Fold(bool),
    ForwardedRead,
    ForwardedAdd,
    Stack { slot: SlotId, zeroed: bool, size: u32 },
    Dead(SlotId),
}

fn classify_heap_uses<C: CalleeProvider>(
    view: View<'_>,
    callees: &C,
    root: usize,
    args: Values<'_>,
    tags: &[u64],
    uses: &mut [HeapUse],
    forward: bool,
    allow_escape: bool,
) -> bool {
    let mut frees = 0;
    let mut copies = 0;
    let mut reads = 0;
    for inst in 0..view.len() {
        let op = view.op(inst);
        let mut tagged = false;
        let mut all_memory_operands = true;
        let mut operand = 0;
        view.each_value(inst, |id| {
            if tags[id as usize] != 0 {
                tagged = true;
                all_memory_operands &= memory_pointer_operand(op, operand);
            }
            operand += 1;
        });
        if !tagged {
            continue;
        }
        let mut operands = view.operands(inst);
        let can_forward = forward && all_memory_operands && !view.flags(inst).contains(Flags::VOLATILE);
        uses[inst] = if op == Op::Call && allocator_call(view, inst, callees).is_some_and(|(kind, free)| {
            kind == AllocCallKind::Dealloc && free.get(0).index() == root
                && same_int(view, args.get(0), free.get(1))
                && same_int(view, args.get(1), free.get(2))
        }) {
            frees += 1;
            HeapUse::Free
        } else if op == Op::PtrAddr && alloc_base_address(view, operands.value(), root) {
            HeapUse::Address
        } else if op == Op::Memcpy && can_forward {
            let dst = operands.value();
            let src = operands.value();
            let len = operands.value();
            if dst.index() != root || tags[src.index()] != 0 || view.ty(src) != Ty::PTR
                || !same_int(view, args.get(0), len)
            {
                return false;
            }
            copies += 1;
            HeapUse::Copy(src)
        } else if matches!(op, Op::Load | Op::Memcmp) && can_forward {
            reads += 1;
            HeapUse::Read
        } else if op == Op::PtrAdd && forward && all_memory_operands {
            HeapUse::Derived
        } else if !forward && (matches!(op, Op::Jump | Op::Br | Op::Switch)
            || all_memory_operands || allow_escape)
        {
            HeapUse::Pointer
        } else {
            return false;
        };
    }
    if frees == 0 || (forward && (copies != 1 || reads == 0)) {
        return false;
    }

    if !allow_escape {
        // A mixed phi can carry unrelated storage. Reject it, including an
        // incoming edge from a terminator with implicit arguments.
        for block in 0..view.blocks() {
            let term = view.terminator(Block(block as u32));
            let mut valid = true;
            for_each_plain_target(view, term, |target| {
                for (param, arg) in view.params(target.block).zip(target.args.iter()) {
                    valid &= tags[param] == 0 || tags[arg.index()] != 0;
                }
            });
            if !valid {
                return false;
            }
            if !matches!(view.op(term), Op::Jump | Op::Br | Op::Switch) {
                blaze_lir::cfg::for_each_succ(&view, block as u32, |succ| {
                    valid &= view.params(Block(succ)).all(|param| tags[param] == 0);
                });
            }
            if !valid {
                return false;
            }
        }
    }

    for inst in 0..view.len() {
        let mut address_use = false;
        view.each_value(inst, |id| address_use |= uses[id as usize] == HeapUse::Address);
        if address_use {
            let Some(nonnull) = null_compare(view, inst, root) else {
                return false;
            };
            uses[inst] = HeapUse::Compare(nonnull);
        }
    }
    for inst in 0..view.len() {
        let mut valid = true;
        view.each_value(inst, |id| {
            if let HeapUse::Compare(nonnull) = uses[id as usize] {
                if view.op(inst) != Op::Br {
                    valid = false;
                    return;
                }
                let mut operands = view.operands(inst);
                let condition = operands.value();
                let yes = operands.target();
                let no = operands.target();
                valid &= condition.0 == id && !yes.args.0.contains(&id) && !no.args.0.contains(&id)
                    && aborts_on_null(view, callees, if nonnull { no.block } else { yes.block });
            }
        });
        if !valid {
            return false;
        }
    }
    true
}

const OFF: u8 = 1;
const OWNED: u8 = 2;
const COPIED: u8 = 4;
const DIRTY: u8 = 8;

fn loop_phis_have_free(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    tags: &[u64],
    uses: &[HeapUse],
    reach: &mut [u8],
) -> bool {
    for &block in &cfg.rpo {
        let mut valid = true;
        for_each_plain_target(view, view.terminator(Block(block)), |target| {
            let header = target.block.0;
            if !valid || cfg.rpo_num(header) > cfg.rpo_num(block)
                || !target.args.iter().any(|arg| tags[arg.index()] != 0)
            {
                return;
            }
            // The intersection is the set of blocks on some path from the
            // target to the latch. A free beyond the loop cannot witness it.
            reach.fill(0);
            reach[header as usize] |= 1;
            reach[block as usize] |= 2;
            loop {
                let mut changed = false;
                for &from in &cfg.rpo {
                    for &to in cfg.succs(from) {
                        let forward = reach[to as usize] | (reach[from as usize] & 1);
                        let backward = reach[from as usize] | (reach[to as usize] & 2);
                        changed |= forward != reach[to as usize] || backward != reach[from as usize];
                        reach[to as usize] |= forward;
                        reach[from as usize] |= backward;
                    }
                }
                if !changed {
                    break;
                }
            }
            // A retreating edge in an irreducible region can still be acyclic.
            valid = reach[block as usize] & 1 == 0 || cfg.rpo.iter().any(|&inside| {
                reach[inside as usize] == 3
                    && view.block(Block(inside)).any(|inst| uses[inst] == HeapUse::Free)
            });
        });
        if !valid {
            return false;
        }
    }
    true
}

/// A union of path states. Every use requires ownership on every incoming path.
/// A fresh allocation is permitted on a backedge only after the previous free.
fn prove_heap_lifetime(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    root: usize,
    uses: &[HeapUse],
    forward: bool,
    inputs: &mut [u8],
) -> bool {
    inputs.fill(0);
    inputs[0] = OFF;
    loop {
        let mut changed = false;
        for &block in &cfg.rpo {
            let mut state = inputs[block as usize];
            if state == 0 {
                continue;
            }
            for inst in view.block(Block(block)) {
                let op = view.op(inst);
                if inst == root {
                    if state != OFF {
                        return false;
                    }
                    state = OWNED;
                    continue;
                }
                match uses[inst] {
                    HeapUse::Free if state & OFF == 0 => state = OFF,
                    HeapUse::Copy(_) if state == OWNED => state = COPIED,
                    HeapUse::Read if state == COPIED => {}
                    HeapUse::Pointer | HeapUse::Address | HeapUse::Compare(_) | HeapUse::Derived
                        if state & OFF == 0 => {}
                    HeapUse::None => {
                        if forward && state & COPIED != 0
                            && (mutates_source(op) || view.flags(inst).contains(Flags::VOLATILE))
                        {
                            state = (state & !COPIED) | DIRTY;
                        }
                    }
                    HeapUse::Free | HeapUse::Copy(_) | HeapUse::Read | HeapUse::Pointer
                    | HeapUse::Address | HeapUse::Compare(_) | HeapUse::Derived => return false,
                }
                if matches!(op, Op::Return | Op::TailCall | Op::TailCallIndirect | Op::Resume
                    | Op::Suspend | Op::Cancelled) && state != OFF
                {
                    return false;
                }
            }
            for &succ in cfg.succs(block) {
                let incoming = &mut inputs[succ as usize];
                let next = *incoming | state;
                changed |= next != *incoming;
                *incoming = next;
            }
        }
        if !changed {
            return (0..view.blocks()).all(|block| {
                inputs[block] != 0 || view.block(Block(block as u32))
                    .all(|i| i != root && uses[i] == HeapUse::None)
            });
        }
    }
}

const HEAP_PASS: &str = "rust_mem_heap";
const COLOR_PASS: &str = "rust_mem_stackcolor";

fn source_dominates_derivations(view: View<'_>, cfg: &CfgAnalysis<Alloc<'_>>, uses: &[HeapUse]) -> bool {
    let Some(source) = uses.iter().find_map(|use_kind| match use_kind {
        HeapUse::Copy(source) => Some(*source),
        HeapUse::None | HeapUse::Pointer | HeapUse::Address | HeapUse::Compare(_)
        | HeapUse::Read | HeapUse::Derived | HeapUse::Free => None,
    }) else {
        return false;
    };
    let block_of = |inst: u32| view.block_starts.partition_point(|&start| start <= inst) as u32 - 1;
    let source_block = block_of(source.0);
    uses.iter().enumerate().all(|(inst, use_kind)| {
        if *use_kind != HeapUse::Derived {
            return true;
        }
        let derived_block = block_of(inst as u32);
        if source_block == derived_block {
            source.index() < inst
        } else {
            // Some terminator results exist only on one successor edge.
            !matches!(view.op(source.index()), Op::Invoke | Op::InvokeIndirect | Op::AsmBr)
                && cfg.dom_settled && cfg.dominates(source_block, derived_block)
        }
    })
}

fn rebuild<'a>(
    view: View<'_>,
    mut writer: FuncWriter<'a>,
    rewrites: &[Rewrite],
    slots: &[u32],
    pass: &'static str,
    alloc: Alloc<'a>,
) -> Result<Func<Alloc<'a>>, StageBOptError> {
    let mut values = guard_vec(with alloc = alloc { Vec::from_elem(NONE_U32, view.len()) }, alloc);
    let mut fixups = guard_vec(with alloc = alloc { Vec::<(FixupSite, u32)>::new() }, alloc);
    let resolve = |mut old: u32| {
        while let Some(Rewrite::Alias(source)) = rewrites.get(old as usize) {
            old = source.0;
        }
        old
    };

    for block in 0..view.blocks() {
        let block = Block(block as u32);
        writer.begin_block(view.block_kind(block));
        for inst in view.block(block) {
            let loc = view.locs[inst];
            let action = rewrites.get(inst).copied().unwrap_or(Rewrite::Keep);
            let value = match action {
                Rewrite::Delete | Rewrite::Alias(_) => continue,
                Rewrite::Fold(bit) => writer.iconst(
                    view.ty(Value(inst as u32)), u128::from(bit), loc,
                ),
                Rewrite::Stack { slot, zeroed, size } => {
                    writer.push_raw(Op::SlotLive, Flags::NONE, Ty::NONE, slot.0, 0, loc);
                    let ptr = writer.slot_addr(slot, Ty::PTR, loc);
                    if zeroed {
                        let ptr_int = Ty::int(writer.ptr_bits()).ok_or(StageBOptError::Malformed {
                            pass,
                            detail: "target has no pointer-width integer type",
                        })?;
                        let zero = writer.iconst(Ty::I8, 0, loc);
                        let size = writer.iconst(ptr_int, u128::from(size), loc);
                        let start = writer.func.extra.len() as u32;
                        writer.func.extra.extend_from_slice(&[ptr.0, zero.0, size.0]);
                        writer.push_raw(Op::Memset, Flags::NONE, Ty::NONE, start, 0, loc);
                    }
                    ptr
                }
                Rewrite::Dead(slot) => {
                    writer.push_raw(Op::SlotDead, Flags::NONE, Ty::NONE, slot.0, 0, loc)
                }
                Rewrite::Keep | Rewrite::ForwardedRead | Rewrite::ForwardedAdd => writer.copy_inst_remapped(
                    view,
                    inst,
                    matches!(action, Rewrite::ForwardedAdd).then_some(Flags::NONE),
                    |old| values[resolve(old) as usize],
                    |block| block,
                    |slot| slots.get(slot as usize).copied().unwrap_or(slot),
                    |reference| reference,
                    |signature| signature,
                    |attrs| if matches!(action, Rewrite::ForwardedRead) { 0 } else { attrs },
                    |site, old| {
                        with alloc = alloc { fixups.push((site, resolve(old))); }
                    },
                    |_, _| unreachable!("block numbering is preserved"),
                ),
            };
            values[inst] = value.0;
        }
    }

    for &(site, old) in fixups.as_slice() {
        let value = values[old as usize];
        if value == NONE_U32 {
            return Err(StageBOptError::Malformed { pass, detail: "unresolved value after rewrite" });
        }
        writer.patch(site, value);
    }
    for variable in writer.func.variables.iter_mut() {
        variable.slot = slots.get(variable.slot as usize).copied().unwrap_or(variable.slot);
    }
    writer.finish_verified(pass)
}

fn optimize_heap<'a, P: RustMemOptPlantPolicy, C: CalleeProvider>(
    view: View<'_>,
    callees: &C,
    config: RustMemOptConfig,
    forward: bool,
    stats: &mut RustMemOptStats,
    alloc: Alloc<'a>,
) -> Result<Option<Func<Alloc<'a>>>, StageBOptError> {
    if !callees.models_rust_allocators() || !view.ops.contains(&Op::Call.to_byte()) || (forward && !config.enable_heapfwd)
        || (!forward && !config.enable_heap2stack)
    {
        return Ok(None);
    }
    let cfg = CfgAnalysis::build(&view, alloc);
    let mut tags = guard_vec(with alloc = alloc { Vec::from_elem(0u64, view.len()) }, alloc);
    let mut uses = guard_vec(with alloc = alloc { Vec::from_elem(HeapUse::None, view.len()) }, alloc);
    let mut inputs = guard_vec(with alloc = alloc { Vec::from_elem(0u8, view.blocks()) }, alloc);
    let mut rewrites = guard_vec(with alloc = alloc { Vec::from_elem(Rewrite::Keep, view.len()) }, alloc);
    let mut added_slots = guard_vec(with alloc = alloc { Vec::<SlotRec>::new() }, alloc);
    let mut eliminated = 0u32;
    let allow_escape = !forward && plant_escape::<P>();

    for root in 0..view.len() {
        let Some((kind, args)) = allocator_call(view, root, callees) else {
            continue;
        };
        if kind == AllocCallKind::Dealloc {
            continue;
        }
        let slot_rec = if forward {
            None
        } else {
            let Some((size, _)) = const_int_of(view, args.get(0).index()) else { continue };
            let Some((align, _)) = const_int_of(view, args.get(1).index()) else { continue };
            if size == 0 || size > u128::from(config.max_heap2stack_bytes)
                || size > super::width_mask(view.head.ptr_bits)
                || !align.is_power_of_two() || align > u128::from(config.max_heap2stack_align)
            {
                continue;
            }
            Some(SlotRec {
                size: size as u32,
                align: align.trailing_zeros() as u8,
                kind: SlotKind::Temp as u8,
                pad: [0; 2],
            })
        };

        tags.fill(0);
        uses.fill(HeapUse::None);
        tags[root] = 1;
        trace_pointers(view, &mut tags);
        if !classify_heap_uses(view, callees, root, args, &tags, &mut uses, forward, allow_escape)
            || (!forward && !allow_escape && !loop_phis_have_free(view, &cfg, &tags, &uses, &mut inputs))
            || (!allow_escape && !prove_heap_lifetime(view, &cfg, root, &uses, forward, &mut inputs))
            || (forward && !source_dominates_derivations(view, &cfg, &uses))
        {
            continue;
        }

        let slot = if let Some(rec) = slot_rec {
            let slot = SlotId((view.slots.len() + added_slots.len()) as u32);
            with alloc = alloc { added_slots.push(rec); }
            rewrites[root] = Rewrite::Stack {
                slot,
                zeroed: kind == AllocCallKind::AllocZeroed,
                size: rec.size,
            };
            Some(slot)
        } else {
            None
        };
        for (inst, &use_kind) in uses.iter().enumerate() {
            rewrites[inst] = match use_kind {
                HeapUse::Free => slot.map_or(Rewrite::Delete, Rewrite::Dead),
                HeapUse::Compare(bit) => Rewrite::Fold(bit),
                HeapUse::Address => Rewrite::Delete,
                HeapUse::Copy(source) => {
                    rewrites[root] = Rewrite::Alias(source);
                    Rewrite::Delete
                }
                HeapUse::Read => Rewrite::ForwardedRead,
                HeapUse::Derived => Rewrite::ForwardedAdd,
                HeapUse::None | HeapUse::Pointer => continue,
            };
        }
        eliminated += 1;
    }
    if eliminated == 0 {
        return Ok(None);
    }
    let mut writer = FuncWriter::from_tables(view, alloc);
    writer.func.slots.extend_from_slice(added_slots.as_slice());
    let func = rebuild(view, writer, &rewrites, &[], HEAP_PASS, alloc)?;
    if forward {
        stats.heapfwd_eliminated = eliminated;
    } else {
        stats.heap2stack_eliminated = eliminated;
    }
    Ok(Some(func))
}

const MAX_COLOR_SLOTS: usize = 64;
const EXACT_COLOR_SLOTS: usize = 16;

fn each_bit(mut mask: u64, mut visit: impl FnMut(usize)) {
    while mask != 0 {
        visit(mask.trailing_zeros() as usize);
        mask &= mask - 1;
    }
}

#[derive(Clone, Copy, Default)]
struct SlotPoint {
    uses: u64,
    live: u64,
    dead: u64,
    accesses: u64,
    calls: u64,
}

/// An explicit dead marker reserves storage on its incoming side. This also
/// covers the interval during which a call can retain the address.
impl SlotPoint {
    fn before(self, after: u64) -> u64 {
        ((after & !self.dead) | self.uses | self.dead) & !self.live
    }
}

fn slot_points(view: View<'_>, slot_bits: &[u64], tags: &[u64], points: &mut [SlotPoint]) -> u64 {
    let mut escaped = 0;
    for (inst, point) in points.iter_mut().enumerate() {
        let op = view.op(inst);
        if op == Op::SlotAddr {
            point.uses = tags[inst];
        } else if op == Op::SlotLive {
            point.live = slot_bits[view.data[inst] as usize];
        } else if op == Op::SlotDead {
            point.dead = slot_bits[view.data[inst] as usize];
        }
        let mut operand = 0;
        view.each_value(inst, |id| {
            let mask = tags[id as usize];
            point.uses |= mask;
            if op == Op::Call {
                point.calls |= mask;
                point.accesses |= mask;
            } else if !matches!(op, Op::Jump | Op::Br | Op::Switch | Op::PtrAdd) {
                if memory_pointer_operand(op, operand) {
                    point.accesses |= mask;
                } else {
                    escaped |= mask;
                }
            }
            operand += 1;
        });
    }
    escaped
}

#[derive(Clone, Copy, Default)]
struct BlockSlots {
    live_in: u64,
    live_out: u64,
    must_end: u64,
    must_be_open: u64,
}

fn solve_slot_liveness(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    points: &[SlotPoint],
    blocks: &mut [BlockSlots],
) -> bool {
    for _ in 0..view.blocks().saturating_mul(4) {
        let mut changed = false;
        for &block in cfg.rpo.iter().rev() {
            let successors = cfg.succs(block);
            let mut out = 0;
            let mut ends = if successors.is_empty() { 0 } else { u64::MAX };
            for &succ in successors {
                out |= blocks[succ as usize].live_in;
                ends &= blocks[succ as usize].must_end;
            }
            let mut live = out;
            for inst in view.block(Block(block)).rev() {
                let point = points[inst];
                live = point.before(live);
                ends = (ends & !point.live) | point.dead;
            }
            let row = &mut blocks[block as usize];
            changed |= (row.live_in, row.live_out, row.must_end) != (live, out, ends);
            row.live_in = live;
            row.live_out = out;
            row.must_end = ends;
        }
        if !changed {
            return true;
        }
    }
    false
}

/// Check that explicitly scoped memory accesses are inside their scopes on
/// every path. A call also requires a dead marker on every continuation.
fn unbracketed_slots(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    points: &[SlotPoint],
    blocks: &mut [BlockSlots],
) -> u64 {
    let scoped = points.iter().fold(0, |mask, point| mask | point.live | point.dead);
    for &block in &cfg.rpo {
        blocks[block as usize].must_be_open = if block == 0 { 0 } else { scoped };
    }
    for _ in 0..view.blocks().saturating_mul(4) {
        let mut changed = false;
        for &block in &cfg.rpo {
            let mut open = blocks[block as usize].must_be_open;
            for inst in view.block(Block(block)) {
                let point = points[inst];
                open = (open | point.live) & !point.dead;
            }
            for &succ in cfg.succs(block) {
                let incoming = &mut blocks[succ as usize].must_be_open;
                let next = *incoming & open;
                changed |= next != *incoming;
                *incoming = next;
            }
        }
        if changed {
            continue;
        }
        let mut rejected = 0;
        for &block in &cfg.rpo {
            let range = view.block(Block(block));
            let mut open = blocks[block as usize].must_be_open;
            for inst in range.clone() {
                let point = points[inst];
                rejected |= point.accesses & (scoped | point.calls) & !open;
                open = (open | point.live) & !point.dead;
            }
            let successors = cfg.succs(block);
            let mut ends = if successors.is_empty() { 0 } else { u64::MAX };
            for &succ in successors {
                ends &= blocks[succ as usize].must_end;
            }
            for inst in range.rev() {
                let point = points[inst];
                rejected |= point.calls & !ends;
                ends = (ends & !point.live) | point.dead;
            }
        }
        for block in 0..view.blocks() as u32 {
            if !cfg.is_reachable(block) {
                for inst in view.block(Block(block)) {
                    let point = points[inst];
                    rejected |= point.uses | point.live | point.dead;
                }
            }
        }
        return rejected;
    }
    u64::MAX
}

fn slot_intervals(
    view: View<'_>,
    cfg: &CfgAnalysis<Alloc<'_>>,
    points: &[SlotPoint],
    blocks: &[BlockSlots],
    intervals: &mut Soa<(usize, usize)>,
    interference: &mut [u64],
) {
    let (starts, ends) = intervals.columns_mut();
    let mut end = view.len();
    for &block in cfg.rpo.iter().rev() {
        let range = view.block(Block(block));
        let start = end - range.len();
        let mut live = blocks[block as usize].live_out;
        for (inst, pos) in range.zip(start..end).rev() {
            let point = points[inst];
            let before = point.before(live);
            let at_point = live | before | point.uses | point.live | point.dead;
            each_bit(at_point, |slot| {
                starts[slot] = starts[slot].min(pos);
                ends[slot] = ends[slot].max(pos);
                interference[slot] |= at_point & !(1u64 << slot);
            });
            live = before;
        }
        end = start;
    }
}

fn aligned_bytes(rec: SlotRec) -> u64 {
    let mask = (1u64 << rec.align) - 1;
    (u64::from(rec.size) + mask) & !mask
}

fn merged_slot(a: SlotRec, b: SlotRec) -> SlotRec {
    SlotRec {
        size: a.size.max(b.size),
        align: a.align.max(b.align),
        kind: if a.kind == SlotKind::Named as u8 || b.kind == SlotKind::Named as u8 {
            SlotKind::Named as u8
        } else {
            SlotKind::Temp as u8
        },
        pad: [0; 2],
    }
}

#[derive(Clone, Copy, Default)]
struct Color {
    members: u64,
    slot: SlotRec,
}

#[derive(Clone, Copy)]
struct ColorCandidate {
    id: usize,
    slot: SlotRec,
    conflicts: u64,
}

fn greedy_colors(candidates: &[ColorCandidate], colors: &mut [Color]) -> usize {
    let mut count = 0;
    for &candidate in candidates {
        let mut best = count;
        let mut growth = aligned_bytes(candidate.slot);
        for (id, color) in colors[..count].iter().enumerate() {
            if color.members & candidate.conflicts == 0 {
                let extra = aligned_bytes(merged_slot(color.slot, candidate.slot))
                    - aligned_bytes(color.slot);
                if extra <= growth {
                    best = id;
                    growth = extra;
                }
            }
        }
        if best == count {
            count += 1;
        }
        let color = &mut colors[best];
        color.slot = merged_slot(color.slot, candidate.slot);
        color.members |= 1u64 << candidate.id;
    }
    count
}

struct ColorSearch {
    best: [Color; MAX_COLOR_SLOTS],
    count: usize,
    bytes: u64,
}

impl ColorSearch {
    fn visit(&mut self, pending: &[ColorCandidate], colors: &mut [Color], count: usize, bytes: u64) {
        if bytes >= self.bytes {
            return;
        }
        let Some((&candidate, rest)) = pending.split_first() else {
            self.best[..count].copy_from_slice(&colors[..count]);
            self.count = count;
            self.bytes = bytes;
            return;
        };
        for id in 0..=count {
            let prior = colors[id];
            if prior.members & candidate.conflicts != 0 {
                continue;
            }
            let slot = merged_slot(prior.slot, candidate.slot);
            colors[id] = Color { members: prior.members | (1u64 << candidate.id), slot };
            let next_count = count + usize::from(id == count);
            self.visit(rest, colors, next_count, bytes + aligned_bytes(slot) - aligned_bytes(prior.slot));
            colors[id] = prior;
        }
    }
}

fn color_stack<'a, P: RustMemOptPlantPolicy>(
    view: View<'_>,
    stats: &mut RustMemOptStats,
    alloc: Alloc<'a>,
) -> Result<Option<Func<Alloc<'a>>>, StageBOptError> {
    if view.is_empty() || view.slots.len() < 2 {
        return Ok(None);
    }
    let mut slot_bits = guard_vec(with alloc = alloc { Vec::from_elem(0u64, view.slots.len()) }, alloc);
    let mut old_slots = [0usize; MAX_COLOR_SLOTS];
    let mut len = 0;
    for (old, rec) in view.slots.iter().enumerate() {
        if rec.size != 0 && matches!(SlotKind::from_byte(rec.kind), Some(SlotKind::Temp | SlotKind::Named)) {
            slot_bits[old] = 1u64 << len;
            old_slots[len] = old;
            len += 1;
            if len == MAX_COLOR_SLOTS {
                break;
            }
        }
    }
    if len < 2 {
        return Ok(None);
    }
    let mut tags = guard_vec(with alloc = alloc { Vec::from_elem(0u64, view.len()) }, alloc);
    for (inst, tag) in tags.iter_mut().enumerate() {
        if view.op(inst) == Op::SlotAddr {
            *tag = slot_bits[view.data[inst] as usize];
        }
    }
    trace_pointers(view, &mut tags);
    let mut points = guard_vec(
        with alloc = alloc { Vec::from_elem(SlotPoint::default(), view.len()) },
        alloc,
    );
    let escaped = slot_points(view, &slot_bits, &tags, &mut points);
    let (has_explicit_live, has_explicit_dead) = points.iter().fold(
        (0u64, 0u64),
        |(live, dead), point| (live | point.live, dead | point.dead),
    );
    let cfg = CfgAnalysis::build(&view, alloc);
    let mut blocks = guard_vec(
        with alloc = alloc { Vec::from_elem(BlockSlots::default(), view.blocks()) },
        alloc,
    );
    if !solve_slot_liveness(view, &cfg, &points, &mut blocks) {
        return Ok(None);
    }
    let excluded = escaped | unbracketed_slots(view, &cfg, &points, &mut blocks);
    let mut intervals = LinearGuard::new(
        with alloc = alloc { Soa::<(usize, usize)>::with_capacity(len) },
        move |rows| rows.drop_with(alloc),
    );
    with alloc = alloc {
        for _ in 0..len {
            intervals.push((usize::MAX, 0));
        }
    }
    let mut interference = [0u64; MAX_COLOR_SLOTS];
    slot_intervals(view, &cfg, &points, &blocks, &mut intervals, &mut interference);
    let (starts, ends) = intervals.columns();

    // Taking the hull of every live set gives a chordal interval graph.
    // Every simultaneous pair therefore appears in the conflict masks too.
    let mut candidates = guard_vec(
        with alloc = alloc { Vec::<ColorCandidate>::with_capacity(len) },
        alloc,
    );
    for id in 0..len {
        if excluded & (1u64 << id) != 0 {
            continue;
        }
        let mut conflicts = 0;
        if !plant_overlap::<P>() {
            let bit = 1u64 << id;
            conflicts = interference[id];
            // A dead marker on shared storage would end an implicit lifetime.
            if has_explicit_dead & bit != 0 {
                conflicts |= !has_explicit_live & !bit;
            }
            if has_explicit_live & bit == 0 {
                conflicts |= has_explicit_dead & !bit;
            }
            for other in 0..len {
                if id != other && starts[id] <= ends[other] && starts[other] <= ends[id] {
                    conflicts |= 1u64 << other;
                }
            }
        }
        with alloc = alloc {
            candidates.push(ColorCandidate { id, slot: view.slots[old_slots[id]], conflicts });
        }
    }
    if candidates.len() < 2 {
        return Ok(None);
    }
    candidates.sort_unstable_by_key(|candidate| (
        core::cmp::Reverse(candidate.slot.size),
        core::cmp::Reverse(candidate.slot.align),
        starts[candidate.id],
        candidate.id,
    ));
    let mut colors = [Color::default(); MAX_COLOR_SLOTS];
    let mut count = greedy_colors(&candidates, &mut colors);
    if candidates.len() <= EXACT_COLOR_SLOTS {
        let mut search = ColorSearch {
            best: colors,
            count,
            bytes: colors[..count].iter().map(|color| aligned_bytes(color.slot)).sum(),
        };
        let mut partial = [Color::default(); EXACT_COLOR_SLOTS];
        search.visit(&candidates, &mut partial, 0, 0);
        colors = search.best;
        count = search.count;
    }
    if count == candidates.len() {
        return Ok(None);
    }

    // Record a backing slot at the oldest table index in each group.
    let mut backing = [NONE_U32; MAX_COLOR_SLOTS];
    let mut records = [SlotRec::default(); MAX_COLOR_SLOTS];
    for color in &colors[..count] {
        let first = color.members.trailing_zeros() as usize;
        records[first] = color.slot;
        each_bit(color.members, |id| backing[id] = old_slots[first] as u32);
    }
    let mut remap = guard_vec(
        with alloc = alloc { Vec::from_elem(NONE_U32, view.slots.len()) },
        alloc,
    );
    let mut writer = FuncWriter::from_tables(view, alloc);
    writer.func.slots.clear();
    for (old, &rec) in view.slots.iter().enumerate() {
        let mask = slot_bits[old];
        let mut record = rec;
        if mask != 0 {
            let id = mask.trailing_zeros() as usize;
            if backing[id] != NONE_U32 {
                if backing[id] as usize != old {
                    remap[old] = remap[backing[id] as usize];
                    continue;
                }
                record = records[id];
            }
        }
        remap[old] = writer.func.slots.len() as u32;
        writer.func.slots.push(record);
    }
    let before: u64 = view.slots.iter().copied().map(aligned_bytes).sum();
    let after: u64 = writer.func.slots.iter().copied().map(aligned_bytes).sum();
    let merged = (view.slots.len() - writer.func.slots.len()) as u32;
    let func = rebuild(view, writer, &[], &remap, COLOR_PASS, alloc)?;
    stats.stackcolor_slots_merged = merged;
    stats.stackcolor_bytes_saved = before.saturating_sub(after).min(u64::from(u32::MAX)) as u32;
    Ok(Some(func))
}

pub fn optimize_rust_mem<'a, C: CalleeProvider>(
    view: View<'_>,
    callees: &C,
    config: RustMemOptConfig,
    alloc: Alloc<'a>,
) -> Result<RustMemOptOutput<'a>, StageBOptError> {
    optimize_rust_mem_with_policy::<NoRustMemPlant, C>(view, callees, config, alloc)
}

pub(crate) fn optimize_rust_mem_with_policy<'a, P: RustMemOptPlantPolicy, C: CalleeProvider>(
    view: View<'_>,
    callees: &C,
    config: RustMemOptConfig,
    alloc: Alloc<'a>,
) -> Result<RustMemOptOutput<'a>, StageBOptError> {
    let (output, stats) = rust_mem_changes::<P, C>(view, callees, config, alloc)?;
    Ok(RustMemOptOutput {
        changed: output.is_some(),
        func: output.unwrap_or_else(|| view.to_func_in(alloc)),
        stats,
    })
}

pub(super) fn rust_mem_changes<'a, P: RustMemOptPlantPolicy, C: CalleeProvider>(
    view: View<'_>,
    callees: &C,
    config: RustMemOptConfig,
    alloc: Alloc<'a>,
) -> super::PassResult<'a, RustMemOptStats> {
    let mut stats = RustMemOptStats::default();
    let forwarded = optimize_heap::<P, C>(view, callees, config, true, &mut stats, alloc)?;
    let input = forwarded.as_ref().map_or(view, |body| body.view());
    let promoted = optimize_heap::<P, C>(input, callees, config, false, &mut stats, alloc)?;
    let input = promoted.as_ref().map_or(input, |body| body.view());
    let colored = if config.enable_stackcolor {
        color_stack::<P>(input, &mut stats, alloc)?
    } else {
        None
    };
    Ok((colored.or(promoted).or(forwarded), stats))
}
