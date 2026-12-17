//! Dead code and trivial branches (docs/plan/design/backend-next.md, D100 point 1: the
//! last pass of the linear simplify stage), and the one rewrite every pass of the stage makes
//! its output with.
//!
//! [`dead`]: a `br` on a constant, a `br` whose two targets are one block with one argument
//! list, and a `switch` on a constant become a `jump`; blocks no edge from the entry reaches
//! go; an instruction whose value nothing live uses goes when it has no effect (a list of
//! operations by name, [`removable`]: an operation not on it is kept, never guessed at); a
//! block parameter nothing live uses goes with its argument on every edge, when every edge
//! into its block is a `jump`/`br`/`switch` target (an unwind or `invoke` edge's block and
//! the entry keep theirs). Liveness is one mark from the effects over a work list, a
//! parameter's arguments marked only when the parameter is.
//!
//! [`rebuild`]: the function's tables copied whole, its instruction and block columns made
//! again from an [`Edit`]: which blocks and instructions stay, which value stands for which,
//! which instructions become an integer constant, which terminators become a `jump`. A kept
//! instruction is one instruction of the output, so every value's new number is known before
//! the copy and no use waits on a fixup. The output is verified ([`verify`]) before it is
//! returned.

use core::alloc::Allocator;

use super::{SimplifyError, to_idx, to_u32, trunc_u32, trunc_u64};
use crate::{
    Block, Flags, Func, Op, Ty, View,
    arith::{sext, wide_value},
    op::{Field, Layout, RewriteSink, rewrite_fields},
    verify,
};

/// No value, block or target.
pub(crate) const NONE: u32 = u32::MAX;

/// One edge out of a terminator.
#[derive(Clone, Copy, Debug)]
pub(super) struct Edge {
    /// The block it leads to.
    pub(super) block: u32,
    /// For a block-and-arguments target: where its arguments start in `extra`, and how many.
    /// `None` for an edge with no arguments (an unwind edge, an `invoke`'s normal edge, an
    /// `asm_br` label).
    pub(super) args: Option<(usize, usize)>,
    /// For a target: its place among the instruction's targets (a `br`'s `then` 0 and
    /// `otherwise` 1; a `switch`'s default 0 and case `k` `k + 1`). [`NONE`] otherwise.
    pub(super) ordinal: u32,
}

/// One operand of an instruction, as [`each`] hands it on.
#[derive(Clone, Copy, Debug)]
pub(super) enum Item {
    /// A value read by the instruction itself (not a target's argument).
    Value(u32),
    /// An edge, its arguments with it.
    Edge(Edge),
}

/// Hands `f` every value the instruction `inst` reads and every edge it has, in operand
/// order. The mirror of [`crate::op::walk`] with positions, on a verified function.
pub(super) fn each(view: &View<'_>, inst: usize, mut f: impl FnMut(Item)) {
    let Some(&data) = view.data.get(inst) else { return };
    let fields = match view.op(inst).info().layout {
        Layout::None => return,
        Layout::Data(Field::Value) => return f(Item::Value(data)),
        Layout::Data(
            Field::Block | Field::Imm | Field::Offset | Field::IntCond | Field::FloatCond
            | Field::Rmw | Field::Ref | Field::Sig | Field::Slot | Field::Intrinsic | Field::Asm
            | Field::Target | Field::Values | Field::Blocks | Field::Mask | Field::Const | Field::Cases,
        ) => return,
        Layout::Extra(fields) => fields,
    };
    let Some(mut words) = view.extra.get(to_idx(data)..) else { return };
    let mut ordinal = 0u32;
    let mut scrutinee = None;
    let mut target = |words: &mut &[u32], f: &mut dyn FnMut(Item)| {
        let remaining = *words;
        let [block, count, tail @ ..] = remaining else { return false };
        let n = to_idx(*count);
        let Some(rest) = tail.get(n..) else { return false };
        let start = view.extra.len() - tail.len();
        f(Item::Edge(Edge { block: *block, args: Some((start, n)), ordinal }));
        ordinal += 1;
        *words = rest;
        true
    };
    for &field in fields {
        match field {
            Field::Value | Field::Block | Field::Imm | Field::Offset | Field::IntCond
            | Field::FloatCond | Field::Rmw | Field::Ref | Field::Sig | Field::Slot
            | Field::Intrinsic | Field::Asm => {
                let Some((&word, rest)) = words.split_first() else { return };
                if field == Field::Value {
                    scrutinee = Some(word);
                    f(Item::Value(word));
                } else if field == Field::Block {
                    f(Item::Edge(Edge { block: word, args: None, ordinal: NONE }));
                }
                words = rest;
            }
            Field::Target => {
                if !target(&mut words, &mut f) { return }
            }
            Field::Values | Field::Blocks | Field::Mask => {
                let Some((&count, tail)) = words.split_first() else { return };
                let Some(list) = tail.get(..to_idx(count)) else { return };
                if field == Field::Values {
                    for &value in list {
                        f(Item::Value(value));
                    }
                } else if field == Field::Blocks {
                    for &block in list {
                        f(Item::Edge(Edge { block, args: None, ordinal: NONE }));
                    }
                }
                let Some(rest) = tail.get(list.len()..) else { return };
                words = rest;
            }
            Field::Const => {
                let Some(&ty) = view.tys.get(inst) else { return };
                let Some(rest) = words.get(to_idx(Ty(ty).const_words())..) else { return };
                words = rest;
            }
            Field::Cases => {
                let Some(&ty) = scrutinee.and_then(|v| view.tys.get(to_idx(v))) else { return };
                let width = to_idx(Ty(ty).const_words());
                let Some((&count, tail)) = words.split_first() else { return };
                words = tail;
                for _ in 0..count {
                    let Some(rest) = words.get(width..) else { return };
                    words = rest;
                    if !target(&mut words, &mut f) { return }
                }
            }
        }
    }
}

/// Hands `f` every value the instruction `inst` reads, its targets' arguments included (a
/// `jump`'s, a `br`'s and a `switch`'s block arguments): the walk a use, escape or liveness
/// scan needs. [`each`] alone hands a target's arguments inside [`Item::Edge`], so a scan that
/// matches only [`Item::Value`] misses every value passed on an edge (the `rotate_loops` bug
/// of 2026-11-28: a header parameter passed on the exit block's `jump` was not seen escaping).
/// The one home of this walk; passes do not keep copies.
pub(super) fn for_each_use(view: &View<'_>, inst: usize, mut f: impl FnMut(u32)) {
    each(view, inst, |item| match item {
        Item::Value(v) => f(v),
        Item::Edge(edge) => {
            if let Some((start, count)) = edge.args {
                let Some(args) = view.extra.get(start..).and_then(|tail| tail.get(..count)) else { return };
                for &arg in args {
                    f(arg);
                }
            }
        }
    });
}

/// Hands `f` every value the instruction `inst` reads in its own operand positions and NOT the
/// block arguments its targets pass (those are the target block's parameters' business). For
/// a scan that by design asks only about operands: a data-dependence edge between two
/// instructions of one block, an operand's type or width, a liveness mark that reaches a block
/// argument through its parameter (as [`dead`] does). A scan that asks "is this value used
/// anywhere / outside this loop / after this point" wants [`for_each_use`]: the name says which
/// question a scan asks, so no reader has to notice a missing `match` arm. Outside this file
/// no pass matches [`Item::Value`] from [`each`] by hand.
pub(super) fn for_each_operand_use(view: &View<'_>, inst: usize, mut f: impl FnMut(u32)) {
    each(view, inst, |item| {
        if let Item::Value(v) = item {
            f(v);
        }
    });
}

/// Per block, whether an edge path from the entry reaches it; a terminator with a `jump`
/// choice (`jump[inst] != NONE`) has only that target as an edge. A work list.
pub(super) fn reachable<'a>(view: &View<'_>, jump: &[u32], wave_alloc: blaze_own::Alloc<'a>) -> crate::GuardedVec<'a, bool> {
    let mut seen = super::scratch_filled(view.blocks(), false, wave_alloc);
    let mut work = super::scratch_vec(view.blocks(), wave_alloc);
    let Some(entry) = seen.first_mut() else { return seen };
    *entry = true;
    work.push(0);
    while let Some(b) = work.pop() {
        let end = view.terminator(Block(b));
        let chosen = jump.get(end).copied().unwrap_or(NONE);
        each(view, end, |item| {
            if let Item::Edge(edge) = item {
                if chosen != NONE && edge.ordinal != chosen { return }
                if let Some(slot) = seen.get_mut(to_idx(edge.block)) {
                    if *slot { return }
                    *slot = true;
                    work.push(edge.block);
                }
            }
        });
    }
    seen
}

/// The edges into each block from the reached blocks, as their arguments' places in `extra`
/// (CSR), and whether every such edge is a target with arguments.
pub(crate) struct Incoming<'a> {
    starts: crate::GuardedVec<'a, u32>,
    args: crate::GuardedVec<'a, u32>,
    /// Per block: every edge into it is a target with arguments, and it is not the entry: its
    /// parameters may be dropped with their arguments.
    pub(crate) targets_only: crate::GuardedVec<'a, bool>,
}

impl Incoming<'_> {
    /// Where the arguments of each edge into `block` start in `extra`.
    pub(crate) fn edges_into(&self, block: usize) -> &[u32] {
        let Some([start, end, ..]) = self.starts.get(block..) else { return &[] };
        self.args.get(to_idx(*start)..to_idx(*end)).unwrap_or_default()
    }
}

pub(crate) fn incoming<'a>(
    view: &View<'_>,
    reached: &[bool],
    jump: &[u32],
    alloc: blaze_own::Alloc<'a>,
) -> Result<Incoming<'a>, SimplifyError> {
    let blocks = view.blocks();
    if reached.len() != blocks || jump.len() != view.len() {
        return Err(SimplifyError::Refused { inst: 0, what: "incomplete incoming edge inputs" });
    }
    let offsets = blocks.checked_add(1).ok_or(SimplifyError::Refused {
        inst: 0, what: "incoming edge offset count exceeds address space",
    })?;
    if core::alloc::Layout::array::<u32>(offsets).is_err() {
        return Err(SimplifyError::Refused { inst: 0, what: "incoming edge offsets exceed allocation range" });
    }
    let mut starts = crate::guard_vec(
        (with alloc = alloc { blaze_own::cap::Vec::try_from_elem(0u32, offsets) })
            .map_err(|cause| SimplifyError::allocation(0, "incoming edge offsets", cause))?,
        alloc,
    );
    let mut args = super::scratch_vec(0, alloc);
    let mut targets_only = crate::guard_vec(
        (with alloc = alloc { blaze_own::cap::Vec::try_from_elem(true, blocks) })
            .map_err(|cause| SimplifyError::allocation(0, "incoming edge kinds", cause))?,
        alloc,
    );
    super::set_at(&mut targets_only, 0, false);
    let mut allocation = Ok(());
    let mut invalid = None;
    let complete = crate::cfg::build_csr::<u32, _>(&mut starts, &mut args, |v, n| {
        // build_csr requests a final resize to zero on failure. Preserve
        // the original refusal when it observes the missing storage.
        if allocation.is_ok() {
            allocation = with alloc = alloc { v.try_resize(n, 0u32) };
        }
    }, |emit| {
        for b in 0..blocks {
            if reached.get(b) != Some(&true) {
                continue;
            }
            let term = view.terminator(Block(to_u32(b)));
            let chosen = jump.get(term).copied().unwrap_or(NONE);
            each(view, term, |item| {
                if let Item::Edge(edge) = item {
                    if chosen != NONE && edge.ordinal != chosen {
                        return;
                    }
                    let to = to_idx(edge.block);
                    if to >= blocks {
                        invalid = Some(term);
                        return;
                    }
                    match edge.args {
                        Some((at, _)) => emit(to, to_u32(at)),
                        None => super::set_at(&mut targets_only, to, false),
                    }
                }
            });
        }
    });
    allocation.map_err(|cause| SimplifyError::allocation(0, "incoming edge arguments", cause))?;
    if let Some(inst) = invalid {
        return Err(SimplifyError::Refused { inst, what: "incoming edge outside the block table" });
    }
    if !complete {
        return Err(SimplifyError::Refused { inst: 0, what: "incoming edge count exceeds CSR bounds" });
    }
    Ok(Incoming { starts, args, targets_only })
}

/// Per instruction, its block.
pub(super) fn scratch_owners<'a>(view: &View<'_>, alloc: blaze_own::Alloc<'a>) -> crate::GuardedVec<'a, u32> {
    let mut owner = super::scratch_filled(view.len(), NONE, alloc);
    for b in 0..view.blocks() {
        if let Some(slots) = owner.get_mut(view.block(Block(to_u32(b)))) {
            slots.fill(to_u32(b));
        }
    }
    owner
}

/// Read only flagless scalar integer literals, with the evaluator's width rules.
pub(super) fn constant_of(view: &View<'_>, value: u32) -> Option<u128> {
    let at = to_idx(value);
    if *view.flags.get(at)? != Flags::NONE.0 {
        return None;
    }
    super::decode::const_int(view, at).map(|(value, _)| value)
}

/// What a rewrite keeps and changes: [`rebuild`]'s input.
pub(super) struct Edit<'a> {
    /// Per block: it stays.
    pub(super) block_kept: crate::GuardedVec<'a, bool>,
    /// Per instruction: it stays (a parameter's arguments go with it).
    pub(super) inst_kept: crate::GuardedVec<'a, bool>,
    /// Per value: the value every use of it reads instead, itself if none; never a value
    /// that itself stands for another.
    pub(super) stands: crate::GuardedVec<'a, u32>,
    /// Per instruction: the integer it becomes (an `iconst` or `iconst_wide` of its type).
    pub(super) constant: crate::GuardedVec<'a, Option<u128>>,
    /// Per instruction: [`NONE`], or for a `br` or `switch` the target ([`Edge::ordinal`])
    /// it becomes a `jump` to.
    pub(super) jump: crate::GuardedVec<'a, u32>,
    /// Per instruction: [`NONE`], or for a `call_indirect` the `RefId` (of `RefKind::Func`)
    /// it devirtualizes into a direct `call` of.
    pub(super) devirt: crate::GuardedVec<'a, u32>,
    /// Per block: [`NONE`], or the sole-predecessor block `B` coalesced into this block across
    /// its `jump` terminator (dropping this block's `jump` and `B`'s parameters).
    pub(super) merge_next: crate::GuardedVec<'a, u32>,
    /// Per instruction: `Some([a, b, c])` when an `fadd(fmul(a, b), c)` with `Flags::CONTRACT`
    /// is fused into a single hardware `Op::Fma(a, b, c)`.
    pub(super) fma_fuse: crate::GuardedVec<'a, Option<[u32; 3]>>,
    /// Per instruction: bitmask ANDed into `view.flags[inst]` (`0xFF` keeps all flags; GVN
    /// clears promise flags not shared by all merged duplicates, matching LLVM's `andIRFlags`).
    pub(super) flags_and: crate::GuardedVec<'a, u8>,
}

/// The function `view` with `edit` made, in `alloc`, verified.
pub(super) fn rebuild<A: Allocator + Copy>(view: View<'_>, edit: &Edit<'_>, alloc: A) -> Result<Func<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    if edit.block_kept.first() != Some(&true) {
        return Err(SimplifyError::Refused { inst: 0, what: "a rewrite without the entry block" });
    }
    let blocks = view.blocks();
    let len = view.len();
    let invalid = SimplifyError::Refused { inst: 0, what: "rewrite index outside the function columns" };
    if edit.block_kept.len() != blocks || edit.inst_kept.len() != len || edit.stands.len() != len {
        return Err(invalid);
    }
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

    let has_merges = edit.merge_next.iter().any(|&m| m != NONE);
    if !has_merges {
        // Fast path: kept instructions and blocks keep their order: their new numbers are their ranks.
        let mut new_inst = super::scratch_filled(len, NONE, wave_alloc);
        let mut next = 0u32;
        for (slot, &keep) in new_inst.iter_mut().zip(edit.inst_kept.iter()) {
            if keep {
                *slot = next;
                next += 1;
            }
        }
        let mut new_block = super::scratch_filled(blocks, NONE, wave_alloc);
        let mut next = 0u32;
        for (slot, &keep) in new_block.iter_mut().zip(edit.block_kept.iter()) {
            if keep {
                *slot = next;
                next += 1;
            }
        }
        let mut out = Out { view, edit, stands: &edit.stands, new_inst, new_block, func };
        for b in (0..blocks).filter(|&b| edit.block_kept.get(b) == Some(&true)) {
            out.func.block_starts.push(to_u32(out.func.ops.len()));
            out.func.block_kinds.push(*view.block_kinds.get(b).ok_or(invalid)?);
            for inst in view.block(Block(to_u32(b))).filter(|&inst| edit.inst_kept.get(inst) == Some(&true)) {
                out.inst(inst)?;
            }
        }
        let func = out.func;
        verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
        return Ok(func);
    }

    // Coalescing path: merge `A -> Jump(B, args)` chains into single blocks.
    let mut merged_into_pred = super::scratch_filled(blocks, false, wave_alloc);
    let mut resolved_stands = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(len) },
        move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
    );
    with alloc = wave_alloc { resolved_stands.extend_from_slice(&edit.stands) };

    for a in 0..blocks {
        if !*edit.block_kept.get(a).ok_or(invalid)? {
            continue;
        }
        let b = *edit.merge_next.get(a).ok_or(invalid)?;
        if b == NONE {
            continue;
        }
        let b_idx = to_idx(b);
        *merged_into_pred.get_mut(b_idx).ok_or(invalid)? = true;
        // Redirect `B`'s parameters to `A`'s `Jump` arguments.
        let term = view.terminator(Block(to_u32(a)));
        let jump_at = to_idx(*view.data.get(term).ok_or(invalid)?);
        let Some([_, count, tail @ ..]) = view.extra.get(jump_at..) else { return Err(invalid) };
        let arg_count = to_idx(*count);
        let params = view.params(Block(b));
        if params.len() != arg_count {
            return Err(SimplifyError::Refused {
                inst: term,
                what: "a coalesced jump given another number of arguments than its target's parameters",
            });
        }
        let slots = resolved_stands.get_mut(params).ok_or(invalid)?;
        for (slot, &arg) in slots.iter_mut().zip(tail.get(..arg_count).ok_or(invalid)?) {
            *slot = *edit.stands.get(to_idx(arg)).ok_or(invalid)?;
        }
    }
    // Compress the entire path. Updating only v revisits every suffix of a reverse-layout chain.
    for v in 0..len {
        let mut cur = *resolved_stands.get(v).ok_or(invalid)?;
        let mut steps = 0;
        while *resolved_stands.get(to_idx(cur)).ok_or(invalid)? != cur {
            if steps == len {
                return Err(SimplifyError::Refused { inst: v, what: "cyclic coalesced parameter aliases" });
            }
            steps += 1;
            cur = *resolved_stands.get(to_idx(cur)).ok_or(invalid)?;
        }
        let root = cur;
        cur = to_u32(v);
        while *resolved_stands.get(to_idx(cur)).ok_or(invalid)? != root {
            let next = *resolved_stands.get(to_idx(cur)).ok_or(invalid)?;
            *resolved_stands.get_mut(to_idx(cur)).ok_or(invalid)? = root;
            cur = next;
        }
    }

    let mut new_block = super::scratch_filled(blocks, NONE, wave_alloc);
    let mut new_inst = super::scratch_filled(len, NONE, wave_alloc);
    let mut next_block = 0u32;
    let mut next_inst = 0u32;
    for head in 0..blocks {
        if !*edit.block_kept.get(head).ok_or(invalid)? || *merged_into_pred.get(head).ok_or(invalid)? {
            continue;
        }
        *new_block.get_mut(head).ok_or(invalid)? = next_block;
        next_block += 1;
        let mut cur = head;
        for _ in 0..blocks {
            let range = view.block(Block(to_u32(cur)));
            let start = if cur == head { range.start } else { view.params(Block(to_u32(cur))).end };
            let next = *edit.merge_next.get(cur).ok_or(invalid)?;
            let end = if next != NONE { range.end - 1 } else { range.end };
            for inst in start..end {
                if *edit.inst_kept.get(inst).ok_or(invalid)? {
                    *new_inst.get_mut(inst).ok_or(invalid)? = next_inst;
                    next_inst += 1;
                }
            }
            if next == NONE {
                break;
            }
            cur = to_idx(next);
        }
    }

    let mut out = Out { view, edit, stands: &resolved_stands, new_inst, new_block, func };
    for head in 0..blocks {
        if !*edit.block_kept.get(head).ok_or(invalid)? || *merged_into_pred.get(head).ok_or(invalid)? {
            continue;
        }
        out.func.block_starts.push(to_u32(out.func.ops.len()));
        out.func.block_kinds.push(*view.block_kinds.get(head).ok_or(invalid)?);
        let mut cur = head;
        for _ in 0..blocks {
            let range = view.block(Block(to_u32(cur)));
            let start = if cur == head { range.start } else { view.params(Block(to_u32(cur))).end };
            let next = *edit.merge_next.get(cur).ok_or(invalid)?;
            let end = if next != NONE { range.end - 1 } else { range.end };
            for inst in start..end {
                if *edit.inst_kept.get(inst).ok_or(invalid)? {
                    out.inst(inst)?;
                }
            }
            if next == NONE {
                break;
            }
            cur = to_idx(next);
        }
    }
    let func = out.func;
    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok(func)
}

/// The output being made by [`rebuild`].
struct Out<'v, 'e, 'a, 's, A: Allocator + Copy> {
    view: View<'v>,
    edit: &'e Edit<'a>,
    stands: &'e [u32],
    new_inst: crate::GuardedVec<'s, u32>,
    new_block: crate::GuardedVec<'s, u32>,
    func: Func<A>,
}

impl<A: Allocator + Copy> Out<'_, '_, '_, '_, A> {
    fn raw(&mut self, op: Op, flags: u8, ty: u16, data: u32, attrs: u32, loc: u32) {
        self.func.ops.push(op.to_byte());
        self.func.flags.push(flags);
        self.func.tys.push(ty);
        self.func.data.push(data);
        self.func.attrs.push(attrs);
        self.func.locs.push(loc);
    }

    /// The output's number of the value a use of `value` in `inst` reads.
    fn value(&self, inst: usize, value: u32) -> Result<u32, SimplifyError> {
        let mapped = self.stands.get(to_idx(value)).and_then(|&v| self.new_inst.get(to_idx(v)));
        match mapped.copied().unwrap_or(NONE) {
            NONE => Err(SimplifyError::Refused { inst, what: "a use of a value the rewrite removed" }),
            it => Ok(it),
        }
    }

    /// Appends the target to `block` with the arguments at `extra[at..at + n]`, the arguments
    /// of removed parameters left out.
    fn target(&mut self, inst: usize, block: u32, at: usize, n: usize) -> Result<(), SimplifyError> {
        let to = self.new_block.get(to_idx(block)).copied().unwrap_or(NONE);
        if to == NONE {
            return Err(SimplifyError::Refused { inst, what: "an edge to a block the rewrite removed" });
        }
        let params = self.view.params(Block(block));
        if params.len() != n {
            return Err(SimplifyError::Refused { inst, what: "a target given another number of arguments than its parameters" });
        }
        self.func.extra.push(to);
        let count_at = self.func.extra.len();
        self.func.extra.push(0);
        let mut kept = 0u32;
        let invalid = SimplifyError::Refused { inst, what: "target arguments outside the rewrite columns" };
        let args = self.view.extra.get(at..).and_then(|tail| tail.get(..n)).ok_or(invalid)?;
        for (&keep, &arg) in self.edit.inst_kept.get(params).ok_or(invalid)?.iter().zip(args) {
            if keep {
                let value = self.value(inst, arg)?;
                self.func.extra.push(value);
                kept += 1;
            }
        }
        *self.func.extra.get_mut(count_at).ok_or(invalid)? = kept;
        Ok(())
    }

    /// Appends the operands `fields` of `inst`, from `extra[at..]`, as the output names them.
    fn rewrite(&mut self, inst: usize, fields: &[Field]) -> Result<(), SimplifyError> {
        let view = self.view;
        let words = view.extra;
        let invalid = SimplifyError::Refused { inst, what: "operand outside the rewrite columns" };
        let word = |i: usize| words.get(i).copied().ok_or(invalid);
        let mut at = to_idx(*view.data.get(inst).ok_or(invalid)?);
        let mut scrutinee = None;
        for &field in fields {
            match field {
                Field::Value => {
                    scrutinee = Some(word(at)?);
                    let value = self.value(inst, word(at)?)?;
                    self.func.extra.push(value);
                    at += 1;
                }
                Field::Block => {
                    let to = *self.new_block.get(to_idx(word(at)?)).ok_or(invalid)?;
                    if to == NONE {
                        return Err(SimplifyError::Refused { inst, what: "an edge to a block the rewrite removed" });
                    }
                    self.func.extra.push(to);
                    at += 1;
                }
                Field::Imm
                | Field::Offset
                | Field::IntCond
                | Field::FloatCond
                | Field::Rmw
                | Field::Ref
                | Field::Sig
                | Field::Slot
                | Field::Intrinsic
                | Field::Asm => {
                    self.func.extra.push(word(at)?);
                    at += 1;
                }
                Field::Target => {
                    let (block, n) = (word(at)?, to_idx(word(at + 1)?));
                    self.target(inst, block, at + 2, n)?;
                    at += 2 + n;
                }
                Field::Values => {
                    let n = to_idx(word(at)?);
                    self.func.extra.push(to_u32(n));
                    for k in 0..n {
                        let value = self.value(inst, word(at + 1 + k)?)?;
                        self.func.extra.push(value);
                    }
                    at += 1 + n;
                }
                Field::Blocks => {
                    let n = to_idx(word(at)?);
                    self.func.extra.push(to_u32(n));
                    for k in 0..n {
                        let to = *self.new_block.get(to_idx(word(at + 1 + k)?)).ok_or(invalid)?;
                        if to == NONE {
                            return Err(SimplifyError::Refused { inst, what: "an edge to a block the rewrite removed" });
                        }
                        self.func.extra.push(to);
                    }
                    at += 1 + n;
                }
                Field::Mask => {
                    let n = to_idx(word(at)?);
                    let end = (at + 1).checked_add(n).ok_or(invalid)?;
                    self.func.extra.extend_from_slice(words.get(at..end).ok_or(invalid)?);
                    at = end;
                }
                Field::Const => {
                    let n = to_idx(Ty(*view.tys.get(inst).ok_or(invalid)?).const_words());
                    self.func.extra.extend_from_slice(words.get(at..at + n).ok_or(invalid)?);
                    at += n;
                }
                Field::Cases => {
                    let v = scrutinee.ok_or(invalid)?;
                    let width = to_idx(Ty(*view.tys.get(to_idx(v)).ok_or(invalid)?).const_words());
                    let n = to_idx(word(at)?);
                    self.func.extra.push(to_u32(n));
                    at += 1;
                    for _ in 0..n {
                        self.func.extra.extend_from_slice(words.get(at..at + width).ok_or(invalid)?);
                        at += width;
                        let (block, args) = (word(at)?, to_idx(word(at + 1)?));
                        self.target(inst, block, at + 2, args)?;
                        at += 2 + args;
                    }
                }
            }
        }
        Ok(())
    }

    /// A scalar integer or float constant `value` of type `ty`, encoded as [`crate::Builder::iconst`]
    /// / [`crate::Builder::fconst`] encode one.
    fn constant(&mut self, ty: Ty, value: u128, loc: u32) {
        if ty.is_float() {
            let bits = ty.bits(self.view.head.ptr_bits);
            let le = value.to_le_bytes();
            let word0 = trunc_u32(trunc_u64(value));
            if bits <= 32 {
                return self.raw(Op::Fconst, 0, ty.0, word0, 0, loc);
            }
            let start = u32::try_from(self.func.extra.len()).unwrap_or(u32::MAX);
            let words = usize::try_from(ty.const_words()).unwrap_or(0);
            for chunk in le.chunks_exact(4).take(words) {
                if let [b0, b1, b2, b3] = *chunk {
                    self.func.extra.push(u32::from_le_bytes([b0, b1, b2, b3]));
                }
            }
            return self.raw(Op::FconstWide, 0, ty.0, start, 0, loc);
        }
        let bits = ty.bits(self.view.head.ptr_bits);
        let value = mask_for_ty(ty, self.view.head.ptr_bits, value);
        if bits <= 32 {
            return self.raw(Op::Iconst, 0, ty.0, trunc_u32(trunc_u64(value)), 0, loc);
        }
        match i32::try_from(sext(value, bits)) {
            Ok(small) => self.raw(Op::Iconst, 0, ty.0, u32::from_ne_bytes(small.to_ne_bytes()), 0, loc),
            Err(_) => {
                let start = to_u32(self.func.extra.len());
                for word in 0..ty.const_words() {
                    self.func.extra.push(trunc_u32(trunc_u64(value >> (32 * word))));
                }
                self.raw(Op::IconstWide, 0, ty.0, start, 0, loc);
            }
        }
    }

    /// Copies instruction `inst` as the edit says.
    fn inst(&mut self, inst: usize) -> Result<(), SimplifyError> {
        let view = self.view;
        let op = view.op(inst);
        let invalid = SimplifyError::Refused { inst, what: "instruction outside the rewrite columns" };
        let flags = *view.flags.get(inst).ok_or(invalid)? & self.edit.flags_and.get(inst).copied().unwrap_or(u8::MAX);
        let ty = *view.tys.get(inst).ok_or(invalid)?;
        let attrs = *view.attrs.get(inst).ok_or(invalid)?;
        let loc = *view.locs.get(inst).ok_or(invalid)?;
        if let Some(value) = *self.edit.constant.get(inst).ok_or(invalid)? {
            self.constant(Ty(ty), value, loc);
            return Ok(());
        }
        if let Some(&Some([a, b, c])) = self.edit.fma_fuse.get(inst) {
            let va = self.value(inst, a)?;
            let vb = self.value(inst, b)?;
            let vc = self.value(inst, c)?;
            let start = u32::try_from(self.func.extra.len()).unwrap_or(u32::MAX);
            self.func.extra.push(va);
            self.func.extra.push(vb);
            self.func.extra.push(vc);
            // `Flags::CONTRACT` has been consumed by emitting `Op::Fma`; dropping a promise refines the IR.
            let fma_flags = Flags(flags).without(Flags::CONTRACT).bits();
            self.raw(Op::Fma, fma_flags, ty, start, 0, loc);
            return Ok(());
        }
        let target_ref = *self.edit.devirt.get(inst).ok_or(invalid)?;
        if target_ref != NONE {
            let words = view.extra;
            let at = to_idx(*view.data.get(inst).ok_or(invalid)?);
            let Some([_, sig, count, tail @ ..]) = words.get(at..) else { return Err(invalid) };
            let args = tail.get(..to_idx(*count)).ok_or(invalid)?;
            let start = to_u32(self.func.extra.len());
            self.func.extra.push(target_ref);
            self.func.extra.push(*sig);
            self.func.extra.push(*count);
            for &arg in args {
                let value = self.value(inst, arg)?;
                self.func.extra.push(value);
            }
            self.raw(Op::Call, flags, ty, start, attrs, loc);
            return Ok(());
        }
        let chosen = *self.edit.jump.get(inst).ok_or(invalid)?;
        if chosen != NONE {
            let mut taken = None;
            each(&view, inst, |item| {
                if let Item::Edge(edge @ Edge { args: Some(_), .. }) = item {
                    if edge.ordinal == chosen {
                        taken = Some(edge);
                    }
                }
            });
            let Some(Edge { block, args: Some((at, n)), .. }) = taken else {
                return Err(SimplifyError::Refused { inst, what: "a jump to a target the terminator does not have" });
            };
            let start = to_u32(self.func.extra.len());
            self.target(inst, block, at, n)?;
            self.raw(Op::Jump, 0, Ty::NONE.0, start, 0, loc);
            return Ok(());
        }
        let data = match op.info().layout {
            Layout::None => 0,
            Layout::Data(Field::Value) => self.value(inst, *view.data.get(inst).ok_or(invalid)?)?,
            Layout::Data(
                Field::Block | Field::Imm | Field::Offset | Field::IntCond | Field::FloatCond
                | Field::Rmw | Field::Ref | Field::Sig | Field::Slot | Field::Intrinsic | Field::Asm
                | Field::Target | Field::Values | Field::Blocks | Field::Mask | Field::Const | Field::Cases,
            ) => *view.data.get(inst).ok_or(invalid)?,
            Layout::Extra(fields) => {
                let start = to_u32(self.func.extra.len());
                self.rewrite(inst, fields)?;
                start
            }
        };
        self.raw(op, flags, ty, data, attrs, loc);
        Ok(())
    }
}

/// A freeze can consume unspecified bytes directly from a load. Replacing
/// that use with an ordinary use can introduce an initialization requirement.
pub(super) fn frozen_load(view: &View<'_>, inst: usize) -> Option<usize> {
    if view.checked_op(inst)? != Op::Freeze {
        return None;
    }
    let source = to_idx(*view.data.get(inst)?);
    (view.checked_op(source)? == Op::Load
        && !view.mem_attrs(source).is_some_and(|a| a.bits & crate::func::MemAttrsRec::NOUNDEF != 0))
        .then_some(source)
}

/// Whether an instruction of `op` whose value nothing uses may go: it writes nothing, calls
/// nothing, traps never, and its only undefined behaviour is a promise (`nsw`, `in_range`, a
/// lane past the end) whose removal makes the program more defined. Division and remainder
/// trap, loads may be volatile or fault, `expose` exposes, `assume` states a fact: all stay.
pub(crate) fn removable(op: Op) -> bool {
    match op {
        Op::Iconst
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
        | Op::Fdiv
        | Op::Frem
        | Op::FminNum
        | Op::FmaxNum
        | Op::Fminimum
        | Op::Fmaximum
        | Op::Fcopysign
        | Op::Fneg
        | Op::Fabs
        | Op::Sqrt
        | Op::Floor
        | Op::Ceil
        | Op::Ftrunc
        | Op::Nearest
        | Op::Fround
        | Op::Fma
        | Op::Fmuladd
        | Op::Freeze
        | Op::PtrAdd
        | Op::PtrAddr
        | Op::PtrWithAddr
        | Op::FuncAddr
        | Op::DataAddr
        | Op::SlotAddr
        | Op::Splat
        | Op::Extract
        | Op::Insert
        | Op::Shuffle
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
        | Op::Project => true,
        Op::Param
        | Op::Udiv
        | Op::Sdiv
        | Op::Urem
        | Op::Srem
        | Op::Assume
        | Op::Expose
        | Op::FromExposed
        | Op::TlsAddr
        | Op::SlotLive
        | Op::SlotDead
        | Op::Load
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
        | Op::Swizzle
        | Op::MaskedLoad
        | Op::MaskedStore
        | Op::Gather
        | Op::Scatter
        | Op::Call
        | Op::CallIndirect
        | Op::TargetIntrinsic
        | Op::Asm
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
        | Op::Invoke
        | Op::InvokeIndirect
        | Op::TailCall
        | Op::TailCallIndirect
        | Op::AsmBr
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
        | Op::StackRestore => false,
    }
}

/// The whole observable result of a direct call. The constant index belongs to the callee.
pub(crate) enum EmptyReturn {
    Void,
    Constant(usize),
}

/// Recognize only verified entry parameters, an optional literal and a return of that
/// literal. Even an unused byval argument implies a memory copy at the call boundary.
pub(crate) fn empty_return(view: View<'_>) -> Option<EmptyReturn> {
    use crate::func::{Conv, FnAttrs, ParamKind, SigId};

    if view.blocks() != 1
        || view.head.attrs & (FnAttrs::NAKED | FnAttrs::NORETURN | FnAttrs::GPU_CONVERGENT) != 0
    {
        return None;
    }
    let sig = view.try_sig(SigId(view.head.sig))?;
    let first = sig.params.len();
    if sig.bits != 0
        || !matches!(
            Conv::from_byte(sig.conv),
            Some(Conv::C | Conv::SysV64 | Conv::Win64 | Conv::Aapcs | Conv::PreserveMost)
        )
        || sig.rets.len() > 1
        || view.len() != first.checked_add(sig.rets.len() + 1)?
        || view.checked_op(view.len() - 1)? != Op::Return
        || sig.params.iter().chain(sig.rets).any(|p| p.kind != ParamKind::Value.to_byte())
    {
        return None;
    }
    let ret = to_idx(*view.data.get(view.len() - 1)?);
    let words = view.extra.get(ret..)?;
    if sig.rets.is_empty() {
        return (*words.first()? == 0).then_some(EmptyReturn::Void);
    }
    let literal = matches!(
        view.checked_op(first)?,
        Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null
    );
    (literal && *words.first()? == 1 && to_idx(*words.get(1)?) == first)
        .then_some(EmptyReturn::Constant(first))
}

/// Purity covers the callee, but not an implicit byval copy or sret output at the call site.
fn is_pure_removable_call(view: &View<'_>, inst: usize) -> bool {
    if view.ops.get(inst).copied().and_then(Op::from_byte) != Some(Op::Call) {
        return false;
    }
    let Some(flags) = view.flags.get(inst).copied().map(Flags) else {
        return false;
    };
    if !flags.contains(Flags::PURE) {
        return false;
    }
    let Some(at) = view.data.get(inst).copied().and_then(|d| usize::try_from(d).ok()) else {
        return false;
    };
    let Some(&sig_word) = at.checked_add(1).and_then(|i| view.extra.get(i)) else {
        return false;
    };
    let Some(sig) = view.try_sig(crate::func::SigId(sig_word)) else {
        return false;
    };
    sig.params.iter().all(|p| p.kind == crate::func::ParamKind::Value.to_byte())
}

/// Whether `inst` is a scalar integer division or remainder whose compile-time constant divisor
/// cannot trap:
/// - `Op::Udiv | Op::Urem`: `rhs != 0` (masked to type width)
/// - `Op::Sdiv | Op::Srem`: signed `rhs != 0 && rhs != -1` (neither div-by-zero nor `INT_MIN / -1`)
fn is_trap_free_div_rem(view: &View<'_>, inst: usize) -> bool {
    let Some(op) = view.ops.get(inst).copied().and_then(Op::from_byte) else {
        return false;
    };
    if !matches!(op, Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem) {
        return false;
    }
    let Some(ty) = view.tys.get(inst).copied().map(Ty) else {
        return false;
    };
    if !ty.is_scalar() || !ty.is_int() {
        return false;
    }
    let Some(at) = view.data.get(inst).copied().and_then(|d| usize::try_from(d).ok()) else {
        return false;
    };
    let Some(rhs_inst) = at.checked_add(1).and_then(|i| view.extra.get(i).copied()) else {
        return false;
    };
    let Some(rhs) = constant_of(view, rhs_inst) else {
        return false;
    };
    rhs != 0 && (!matches!(op, Op::Sdiv | Op::Srem) || sext(rhs, ty.bits(view.head.ptr_bits)) != -1)
}

/// The target a trivial terminator becomes a `jump` to, [`NONE`] if it is not trivial: a
/// `br` on a constant, a `br` whose two targets are the same block with the same arguments,
/// a `switch` on a constant (its matching case, else its default).
pub(super) fn trivial(view: &View<'_>, inst: usize) -> u32 {
    let op = view.op(inst);
    if op == Op::Br {
        let mut o = view.operands(inst);
        let cond = o.value();
        let (then, otherwise) = (o.target(), o.target());
        match constant_of(view, cond.0) {
            Some(value) => match value != 0 {
                true => 0,
                false => 1,
            },
            None if then.block == otherwise.block && then.args.0 == otherwise.args.0 => 0,
            None => NONE,
        }
    } else if op == Op::Switch {
        let mut o = view.operands(inst);
        let scrutinee = o.value();
        let Some(value) = constant_of(view, scrutinee.0) else { return NONE };
        let Some(&ty) = view.tys.get(scrutinee.index()) else { return NONE };
        let width = Ty(ty).bits(view.head.ptr_bits);
        o.target();
        let found = o.cases(scrutinee).position(|(words, _)| wide_value(words, width) == value);
        match found {
            Some(case) => to_u32(case).saturating_add(1),
            None => 0,
        }
    } else {
        NONE
    }
}

/// The function `view` without its dead code and trivial branches, in `alloc`, verified:
/// the module's [`dead`] pass.
pub fn dead<A: Allocator + Copy>(view: View<'_>, alloc: A) -> Result<Func<A>, SimplifyError> {
    dead_inner(view, false, |_| None, alloc)
}

/// Fold proven branch conditions during the normal reachability walk.
/// The input retains its original operand spans until the verified rebuild.
pub(super) fn dead_with_branches<A: Allocator + Copy>(
    view: View<'_>,
    choose: impl Fn(usize) -> Option<bool>,
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    dead_inner(view, false, choose, alloc)
}

/// Like [`dead`], but also treats `Op::Assume` as removable so pure proof computations that
/// exist solely to feed `Op::Assume` (e.g. `core::simd::Mask::from_simd` / `assert_unchecked`
/// precondition checks) are eliminated right before machine code generation after all LIR
/// analyses have already consumed them.
pub fn dead_strip_assumes<A: Allocator + Copy>(view: View<'_>, alloc: A) -> Result<Func<A>, SimplifyError> {
    dead_inner(view, true, |_| None, alloc)
}

// A jump takes a snapshot. Substituting Uninit at each use could pick
// different bits, and a later poll supplies new entry parameters.
fn merge_target(view: &View<'_>, term: usize, poll_params: usize) -> Option<u32> {
    if view.op(term) != Op::Jump {
        return None;
    }
    let target = view.operands(term).target();
    if target.args.0.iter().any(|&v| to_idx(v) < poll_params || view.op(to_idx(v)) == Op::Uninit) {
        return None;
    }
    Some(target.block.0)
}

fn dead_inner<A: Allocator + Copy>(
    view: View<'_>,
    strip_assumes: bool,
    choose: impl Fn(usize) -> Option<bool>,
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    verify::verify_in(view, alloc).map_err(SimplifyError::Verify)?;
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let len = view.len();
    let mut jump = super::scratch_filled(len, NONE, wave_alloc);
    let mut any_jump = false;
    for b in 0..view.blocks() {
        let end = view.terminator(Block(to_u32(b)));
        let proven = if view.op(end) == Op::Br { choose(end) } else { None };
        let chosen = match proven {
            Some(true) => 0,
            Some(false) => 1,
            None => trivial(&view, end),
        };
        if chosen != NONE {
            *jump.get_mut(end).ok_or(SimplifyError::Refused { inst: end, what: "missing terminator" })? = chosen;
            any_jump = true;
        }
    }
    let reached = reachable(&view, &jump, wave_alloc);
    let into = incoming(&view, &reached, &jump, wave_alloc)?;
    let owner = scratch_owners(&view, wave_alloc);
    let mut live = super::scratch_filled(len, false, wave_alloc);
    let mut live_count = 0usize;
    let mut work = super::scratch_vec(len, wave_alloc);
    let mark = |live: &mut [bool], work: &mut crate::GuardedVec<'_, u32>, live_count: &mut usize, value: u32| {
        if let Some(slot) = live.get_mut(to_idx(value)) {
            if *slot { return }
            *slot = true;
            *live_count += 1;
            work.push(value);
        }
    };
    // The roots: every effect of a reached block, and the parameters that must stay.
    for b in (0..view.blocks()).filter(|&b| reached.get(b) == Some(&true)) {
        let block = Block(to_u32(b));
        for inst in view.block(block) {
            let op = view.op(inst);
            let root = if op == Op::Param {
                into.targets_only.get(b) != Some(&true)
            } else if op == Op::Assume && strip_assumes {
                false
            } else if op == Op::Freeze && frozen_load(&view, inst).is_some() {
                // A load used exclusively by freezes may read unspecified
                // bytes. A retained load with no users requires initialization.
                true
            } else {
                !removable(op)
                    && !is_trap_free_div_rem(&view, inst)
                    && !is_pure_removable_call(&view, inst)
            };
            if root {
                mark(&mut live, &mut work, &mut live_count, to_u32(inst));
            }
        }
    }
    while let Some(value) = work.pop() {
        let at = to_idx(value);
        if view.op(at) == Op::Param {
            // A live parameter makes its argument on every edge into its block live.
            let invalid = SimplifyError::Refused { inst: at, what: "missing live parameter or argument" };
            let b = to_idx(*owner.get(at).ok_or(invalid)?);
            let k = at.checked_sub(view.block(Block(to_u32(b))).start).ok_or(invalid)?;
            for &args in into.edges_into(b) {
                let arg = *view.extra.get(to_idx(args)..).and_then(|tail| tail.get(k)).ok_or(invalid)?;
                mark(&mut live, &mut work, &mut live_count, arg);
            }
            continue;
        }
        if jump.get(at) != Some(&NONE) {
            // A `jump` now: it reads only its target's arguments, live by their parameters.
            continue;
        }
        // Operands only, by design: a target's argument is live through its parameter (above),
        // so an unused parameter's arguments stay dead and go with it.
        for_each_operand_use(&view, at, |used| mark(&mut live, &mut work, &mut live_count, used));
    }
    let blocks = view.blocks();
    let mut merge_next = super::scratch_filled(blocks, NONE, wave_alloc);
    let mut any_merge = false;
    let poll_params = if view.ops.contains(&Op::Suspend.to_byte()) { view.params(Block(0)).len() } else { 0 };
    for (a, slot) in merge_next.iter_mut().enumerate() {
        if reached.get(a) != Some(&true) {
            continue;
        }
        let term = view.terminator(Block(to_u32(a)));
        let Some(b) = merge_target(&view, term, poll_params) else { continue };
        let b_idx = to_idx(b);
        if b != 0
            && b_idx != a
            && reached.get(b_idx) == Some(&true)
            && into.targets_only.get(b_idx) == Some(&true)
            && into.edges_into(b_idx).len() == 1
            && !view.block_kind(Block(b)).is_landing()
        {
            *slot = b;
            any_merge = true;
        }
    }
    if !any_jump && !any_merge && live_count == len && reached.iter().all(|&r| r) {
        return Ok(view.to_func_in(alloc));
    }
    let mut stands = super::scratch_vec(len, wave_alloc);
    for value in 0..to_u32(len) {
        stands.push(value);
    }
    let edit = Edit {
        block_kept: reached,
        inst_kept: live,
        stands,
        constant: super::scratch_filled(len, None, wave_alloc),
        jump,
        devirt: super::scratch_filled(len, NONE, wave_alloc),
        merge_next,
        fma_fuse: super::scratch_filled(len, None, wave_alloc),
        flags_and: super::scratch_filled(len, u8::MAX, wave_alloc),
    };
    rebuild(view, &edit, alloc)
}

/// Coalesces single-predecessor `jump` chains (`A -> Jump(B, args)` when `B` has `A` as its
/// sole reached predecessor) without altering any live computation, in `alloc`, verified.
pub fn coalesce_cfg<A: Allocator + Copy>(view: View<'_>, alloc: A) -> Result<Func<A>, SimplifyError> {
    verify::verify_in(view, alloc).map_err(SimplifyError::Verify)?;
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    let blocks = view.blocks();
    let len = view.len();
    let no_jumps = super::scratch_filled(len, NONE, wave_alloc);
    let reached = reachable(&view, &no_jumps, wave_alloc);
    let into = incoming(&view, &reached, &no_jumps, wave_alloc)?;
    let mut merge_next = super::scratch_filled(blocks, NONE, wave_alloc);
    let mut any_merge = false;
    let poll_params = if view.ops.contains(&Op::Suspend.to_byte()) { view.params(Block(0)).len() } else { 0 };
    for (a, slot) in merge_next.iter_mut().enumerate() {
        if reached.get(a) != Some(&true) {
            continue;
        }
        let term = view.terminator(Block(to_u32(a)));
        let Some(b) = merge_target(&view, term, poll_params) else { continue };
        let b_idx = to_idx(b);
        if b != 0
            && b_idx != a
            && reached.get(b_idx) == Some(&true)
            && into.targets_only.get(b_idx) == Some(&true)
            && into.edges_into(b_idx).len() == 1
            && !view.block_kind(Block(b)).is_landing()
        {
            *slot = b;
            any_merge = true;
        }
    }
    if !any_merge && reached.iter().all(|&r| r) {
        return Ok(view.to_func_in(alloc));
    }
    let mut stands = super::scratch_vec(len, wave_alloc);
    for value in 0..to_u32(len) {
        stands.push(value);
    }
    let mut inst_kept = super::scratch_filled(len, false, wave_alloc);
    for b in 0..blocks {
        if reached.get(b) == Some(&true) {
            let range = view.block(Block(to_u32(b)));
            let invalid = SimplifyError::Refused { inst: range.start, what: "invalid block range" };
            inst_kept.get_mut(range).ok_or(invalid)?.fill(true);
        }
    }
    let edit = Edit {
        block_kept: reached,
        inst_kept,
        stands,
        constant: super::scratch_filled(len, None, wave_alloc),
        jump: no_jumps,
        devirt: super::scratch_filled(len, NONE, wave_alloc),
        merge_next,
        fma_fuse: super::scratch_filled(len, None, wave_alloc),
        flags_and: super::scratch_filled(len, u8::MAX, wave_alloc),
    };
    rebuild(view, &edit, alloc)
}

/// Masks `value` to `ty`'s scalar integer bit width at `ptr_bits`, ensuring narrow `Op::Iconst`
/// immediates (`I1`, `I8`, `I16`, ...) never carry stray high bits past `ty.bits(ptr_bits)`.
#[inline]
pub(crate) fn mask_for_ty(ty: Ty, ptr_bits: u32, value: u128) -> u128 {
    let bits = ty.bits(ptr_bits);
    value & crate::arith::mask(bits)
}

/// Deferred value-operand fixup recorded by [`copy_remapped_with_fixups`] when an operand
/// references a value not yet emitted into `val_map` (`val_map[old] == NONE`).
#[derive(Clone, Copy, Debug)]
pub(crate) enum ValFixup {
    Data { inst: usize, old_val: u32 },
    Extra { pos: usize, old_val: u32 },
}

/// Either an already-emitted output instruction index or an old value index whose remapped output
/// instruction has not yet been emitted (to be resolved via [`ValFixup`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum EmitVal {
    New(u32),
    Pending(u32),
}

impl EmitVal {
    /// Resolves `old_val` through `val_map`, returning `Pending(old_val)` when not yet emitted.
    #[inline]
    pub(crate) fn resolve(val_map: &[u32], old_val: u32) -> Self {
        let mapped = val_map.get(usize::try_from(old_val).unwrap_or(usize::MAX)).copied().unwrap_or(NONE);
        if mapped == NONE { Self::Pending(old_val) } else { Self::New(mapped) }
    }
}

/// Appends `val` to `func.extra`, recording a [`ValFixup::Extra`] if it is still [`EmitVal::Pending`].
#[inline]
pub(crate) fn push_emit_val<A: Allocator>(
    func: &mut Func<A>,
    val: EmitVal,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) {
    match val {
        EmitVal::New(v) => func.extra.push(v),
        EmitVal::Pending(old_val) => {
            let pos = func.extra.len();
            fixups.push(ValFixup::Extra { pos, old_val });
            func.extra.push(0);
        }
    }
}

/// Looks up `old_val` in `val_map` and appends it to `func.extra`, recording a [`ValFixup::Extra`]
/// when `val_map[old_val] == NONE`.
#[inline]
pub(crate) fn push_mapped_extra<A: Allocator>(
    func: &mut Func<A>,
    val_map: &[u32],
    old_val: u32,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) {
    push_emit_val(func, EmitVal::resolve(val_map, old_val), fixups);
}

/// Looks up `old_val` in `val_map` for a `Layout::Data(Field::Value)` instruction at `out_inst`,
/// recording a [`ValFixup::Data`] when `val_map[old_val] == NONE`.
#[inline]
pub(crate) fn map_data_val(
    out_inst: usize,
    val_map: &[u32],
    old_val: u32,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) -> u32 {
    match EmitVal::resolve(val_map, old_val) {
        EmitVal::New(v) => v,
        EmitVal::Pending(old) => {
            fixups.push(ValFixup::Data { inst: out_inst, old_val: old });
            0
        }
    }
}

/// Converts an [`EmitVal`] into a `data` word for a `Layout::Data(Field::Value)` instruction at
/// `out_inst`, recording a [`ValFixup::Data`] when still [`EmitVal::Pending`].
#[inline]
pub(crate) fn emit_data_val(
    out_inst: usize,
    val: EmitVal,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) -> u32 {
    match val {
        EmitVal::New(v) => v,
        EmitVal::Pending(old) => {
            fixups.push(ValFixup::Data { inst: out_inst, old_val: old });
            0
        }
    }
}

/// Start a fresh body while retaining the function's side tables.
pub(super) fn clear_code_columns<A: Allocator>(func: &mut Func<A>) {
    func.ops.clear();
    func.flags.clear();
    func.tys.clear();
    func.data.clear();
    func.extra.clear();
    func.attrs.clear();
    func.locs.clear();
    func.block_starts.clear();
    func.block_kinds.clear();
}

pub(super) fn push_inst_at<A: Allocator>(
    func: &mut Func<A>,
    op: Op,
    flags: Flags,
    ty: Ty,
    data: u32,
    attrs: u32,
    loc: u32,
) -> u32 {
    let idx = to_u32(func.ops.len());
    func.ops.push(op.to_byte());
    func.flags.push(flags.0);
    func.tys.push(ty.0);
    func.data.push(data);
    func.attrs.push(attrs);
    func.locs.push(loc);
    idx
}

pub(super) fn push_inst<A: Allocator>(
    func: &mut Func<A>,
    op: Op,
    flags: Flags,
    ty: Ty,
    data: u32,
    attrs: u32,
) -> u32 {
    push_inst_at(func, op, flags, ty, data, attrs, 0)
}

pub(super) fn push_raw_inst<A: Allocator>(func: &mut Func<A>, op: Op, flags: Flags, ty: Ty, data: u32) -> u32 {
    push_inst_at(func, op, flags, ty, data, 0, 0)
}

/// Encode the unsigned input at the destination width. In particular, a u64 with
/// bit 63 set is positive at i128, even if its low word fits a signed i32.
pub(super) fn push_iconst_at<A: Allocator>(
    ptr_bits: u32,
    func: &mut Func<A>,
    ty: Ty,
    val: u64,
    loc: u32,
) -> u32 {
    let bits = ty.bits(ptr_bits);
    let data = if bits <= 32 {
        trunc_u32(val & ((1u64 << bits) - 1))
    } else if let Ok(v32) = i32::try_from(sext(u128::from(val), bits)) {
        u32::from_ne_bytes(v32.to_ne_bytes())
    } else {
        let idx = to_u32(func.extra.len());
        func.extra.push(trunc_u32(val));
        func.extra.push(trunc_u32(val >> 32));
        if bits == 128 {
            func.extra.push(0);
            func.extra.push(0);
        }
        return push_inst_at(func, Op::IconstWide, Flags::NONE, ty, idx, 0, loc);
    };
    push_inst_at(func, Op::Iconst, Flags::NONE, ty, data, 0, loc)
}

pub(super) use self::push_iconst as push_iconst_full;

pub(super) fn push_iconst<A: Allocator>(func: &mut Func<A>, ty: Ty, val: u64) -> u32 {
    push_iconst_at(64, func, ty, val, 0)
}

pub(super) fn push_bin_at<A: Allocator>(
    func: &mut Func<A>,
    op: Op,
    flags: Flags,
    ty: Ty,
    a: u32,
    b: u32,
    loc: u32,
) -> u32 {
    let idx = to_u32(func.extra.len());
    func.extra.push(a);
    func.extra.push(b);
    push_inst_at(func, op, flags, ty, idx, 0, loc)
}

pub(super) fn push_bin<A: Allocator>(func: &mut Func<A>, op: Op, flags: Flags, ty: Ty, a: u32, b: u32) -> u32 {
    push_bin_at(func, op, flags, ty, a, b, 0)
}

pub(super) fn push_icmp_at<A: Allocator>(
    func: &mut Func<A>,
    cond: crate::IntCond,
    ty: Ty,
    a: u32,
    b: u32,
    loc: u32,
) -> u32 {
    let idx = to_u32(func.extra.len());
    func.extra.push(cond.word());
    func.extra.push(a);
    func.extra.push(b);
    push_inst_at(func, Op::Icmp, Flags::NONE, ty, idx, 0, loc)
}

pub(super) fn push_icmp<A: Allocator>(func: &mut Func<A>, cond: crate::IntCond, a: u32, b: u32) -> u32 {
    push_icmp_at(func, cond, Ty::I1, a, b, 0)
}

pub(super) fn push_br_at<A: Allocator>(
    func: &mut Func<A>,
    cond: u32,
    t_blk: u32,
    t_args: &[u32],
    e_blk: u32,
    e_args: &[u32],
    loc: u32,
) -> u32 {
    let idx = to_u32(func.extra.len());
    func.extra.push(cond);
    func.extra.push(t_blk);
    func.extra.push(to_u32(t_args.len()));
    for &arg in t_args {
        func.extra.push(arg);
    }
    func.extra.push(e_blk);
    func.extra.push(to_u32(e_args.len()));
    for &arg in e_args {
        func.extra.push(arg);
    }
    push_inst_at(func, Op::Br, Flags::NONE, Ty::NONE, idx, 0, loc)
}

pub(super) fn push_br<A: Allocator>(
    func: &mut Func<A>,
    cond: u32,
    t_blk: u32,
    t_args: &[u32],
    e_blk: u32,
    e_args: &[u32],
) -> u32 {
    push_br_at(func, cond, t_blk, t_args, e_blk, e_args, 0)
}

/// Emits a 1-value (`Layout::Data(Field::Value)`) instruction whose operand may be
/// [`EmitVal::Pending`].
pub(crate) fn push_unary_emit<A: Allocator>(
    func: &mut Func<A>,
    op: Op,
    ty: Ty,
    a: EmitVal,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) -> u32 {
    let data = emit_data_val(func.ops.len(), a, fixups);
    push_raw_inst(func, op, Flags::NONE, ty, data)
}

/// Emits a binary instruction whose operands may be [`EmitVal::Pending`].
pub(crate) fn push_bin_emit<A: Allocator>(
    func: &mut Func<A>,
    op: Op,
    flags: Flags,
    ty: Ty,
    a: EmitVal,
    b: EmitVal,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) -> u32 {
    let idx = u32::try_from(func.extra.len()).unwrap_or(u32::MAX);
    push_emit_val(func, a, fixups);
    push_emit_val(func, b, fixups);
    push_raw_inst(func, op, flags, ty, idx)
}

/// Emits an `Op::Icmp` whose operands may be [`EmitVal::Pending`].
pub(crate) fn push_icmp_emit<A: Allocator>(
    func: &mut Func<A>,
    cond: crate::IntCond,
    a: EmitVal,
    b: EmitVal,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) -> u32 {
    let idx = u32::try_from(func.extra.len()).unwrap_or(u32::MAX);
    func.extra.push(cond.word());
    push_emit_val(func, a, fixups);
    push_emit_val(func, b, fixups);
    push_raw_inst(func, Op::Icmp, Flags::NONE, Ty::I1, idx)
}

/// Emits an `Op::Jump` whose edge arguments may be [`EmitVal::Pending`].
pub(crate) fn push_jump_emit<A: Allocator>(
    func: &mut Func<A>,
    target: u32,
    args: &[EmitVal],
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) {
    let idx = u32::try_from(func.extra.len()).unwrap_or(u32::MAX);
    func.extra.push(target);
    func.extra.push(u32::try_from(args.len()).unwrap_or(u32::MAX));
    for &a in args {
        push_emit_val(func, a, fixups);
    }
    push_raw_inst(func, Op::Jump, Flags::NONE, Ty::NONE, idx);
}

/// Emits an `Op::Br` whose condition and edge arguments may be [`EmitVal::Pending`].
pub(crate) fn push_br_emit<A: Allocator>(
    func: &mut Func<A>,
    cond: EmitVal,
    t_blk: u32,
    t_args: &[EmitVal],
    e_blk: u32,
    e_args: &[EmitVal],
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) {
    let idx = u32::try_from(func.extra.len()).unwrap_or(u32::MAX);
    push_emit_val(func, cond, fixups);
    func.extra.push(t_blk);
    func.extra.push(u32::try_from(t_args.len()).unwrap_or(u32::MAX));
    for &a in t_args {
        push_emit_val(func, a, fixups);
    }
    func.extra.push(e_blk);
    func.extra.push(u32::try_from(e_args.len()).unwrap_or(u32::MAX));
    for &a in e_args {
        push_emit_val(func, a, fixups);
    }
    push_raw_inst(func, Op::Br, Flags::NONE, Ty::NONE, idx);
}

/// Drains `local_fixups` into `outer_fixups`, rewriting any `old_val` matching an `(from, to)`
/// alias entry (latest entry wins) to `to`.
pub(crate) fn forward_fixups_with_aliases(
    local_fixups: &mut crate::GuardedVec<'_, ValFixup>,
    aliases: &[(u32, u32)],
    outer_fixups: &mut crate::GuardedVec<'_, ValFixup>,
) {
    for fix in local_fixups.iter().copied() {
        let remap = |v: u32| -> u32 {
            for &(from, to) in aliases.iter().rev() {
                if from == v {
                    return to;
                }
            }
            v
        };
        outer_fixups.push(match fix {
            ValFixup::Data { inst, old_val } => ValFixup::Data { inst, old_val: remap(old_val) },
            ValFixup::Extra { pos, old_val } => ValFixup::Extra { pos, old_val: remap(old_val) },
        });
    }
    local_fixups.clear();
}

impl ValFixup {
    pub(super) const fn old_val(self) -> u32 {
        match self {
            Self::Data { old_val, .. } | Self::Extra { old_val, .. } => old_val,
        }
    }

    pub(super) fn write<A: Allocator>(self, func: &mut Func<A>, mapped: u32) {
        let slot = match self {
            Self::Data { inst, .. } => func.data.get_mut(inst),
            Self::Extra { pos, .. } => func.extra.get_mut(pos),
        };
        if let Some(dst) = slot {
            *dst = mapped;
        }
    }

    /// Final fixup batches must validate both ends before the first write.
    fn ready<A: Allocator>(self, func: &Func<A>, val_map: &[u32]) -> bool {
        let value = match EmitVal::resolve(val_map, self.old_val()) {
            EmitVal::New(value) => value,
            EmitVal::Pending(_) => return false,
        };
        to_idx(value) < func.ops.len() && match self {
            Self::Data { inst, .. } => inst < func.data.len(),
            Self::Extra { pos, .. } => pos < func.extra.len(),
        }
    }

    /// Returns false only when the definition still needs to be emitted.
    fn try_apply<A: Allocator>(self, func: &mut Func<A>, val_map: &[u32]) -> bool {
        let EmitVal::New(mapped) = EmitVal::resolve(val_map, self.old_val()) else {
            return false;
        };
        self.write(func, mapped);
        true
    }
}

pub(super) fn apply_fixups_with<A: Allocator>(
    func: &mut Func<A>,
    val_map: &[u32],
    fixups: &[ValFixup],
    mut unmapped: impl FnMut(ValFixup) -> SimplifyError,
) -> Result<(), SimplifyError> {
    for &fix in fixups {
        if !fix.ready(func, val_map) {
            return Err(unmapped(fix));
        }
    }
    for &fix in fixups {
        fix.try_apply(func, val_map);
    }
    Ok(())
}

/// Resolves every deferred [`ValFixup`] against the final `val_map`, returning
/// [`SimplifyError::Refused`] if any operand remains unmapped (`NONE`).
pub(crate) fn apply_val_fixups<A: Allocator>(
    func: &mut Func<A>,
    val_map: &[u32],
    fixups: &[ValFixup],
    what: &'static str,
) -> Result<(), SimplifyError> {
    apply_fixups_with(func, val_map, fixups, |fix| {
        let inst = match fix {
            ValFixup::Data { inst, .. } => inst,
            ValFixup::Extra { pos, .. } => pos,
        };
        SimplifyError::Refused { inst, what }
    })
}

/// E-graph extraction reorders instructions, so retain the input instruction for diagnostics
/// even when the operand belongs to a variable-length extra field.
#[must_use]
pub(super) fn copy_with_source_fixups<A: Allocator>(
    view: &View<'_>,
    inst: usize,
    val_map: &[u32],
    func: &mut Func<A>,
    fixups: &mut crate::GuardedVec<'_, (ValFixup, usize)>,
) -> u32 {
    copy_recording_fixups(
        view, inst, |v| EmitVal::resolve(val_map, v), None, func, |fix| fixups.push((fix, inst)), EdgeEdit::Keep,
    )
}

pub(super) fn apply_source_fixups<A: Allocator>(
    func: &mut Func<A>,
    val_map: &[u32],
    fixups: &[(ValFixup, usize)],
    what: &'static str,
) -> Result<(), SimplifyError> {
    for &(fix, inst) in fixups {
        if !fix.ready(func, val_map) {
            return Err(SimplifyError::Refused { inst, what });
        }
    }
    for &(fix, _) in fixups {
        fix.try_apply(func, val_map);
    }
    Ok(())
}

/// Resolves fixups recorded for a cloned region against `local_map`; any fixup still unmapped
/// (`NONE`, i.e. referencing an outer block not yet emitted) is forwarded to `outer_fixups`.
pub(crate) fn resolve_or_forward_fixups<A: Allocator>(
    func: &mut Func<A>,
    local_map: &[u32],
    local_fixups: &[ValFixup],
    outer_fixups: &mut crate::GuardedVec<'_, ValFixup>,
) {
    for &fix in local_fixups {
        if !fix.try_apply(func, local_map) {
            outer_fixups.push(fix);
        }
    }
}

/// Edits apply only to targets, never to plain block operands such as unwind labels.
#[derive(Clone, Copy)]
pub(super) enum EdgeEdit<'a> {
    Keep,
    /// Replace the target at this ordinal with an already mapped block.
    Redirect { ordinal: u32, block: u32, drop_args: bool },
    /// Append old values to edges entering this original exit block.
    Append { exit: u32, values: &'a [u32] },
    /// Sorted (target ordinal, old value) pairs. Two arms to the same
    /// block may pass different arguments, even on a single terminator.
    AppendByOrdinal(&'a [(u32, u32)]),
}

struct RemapSink<'a, A: Allocator, V, B, E> {
    extra: &'a mut alloc::vec::Vec<u32, A>,
    map_val: V,
    map_blk: B,
    edges: EdgeEdit<'a>,
    ordinal: u32,
    // Stage-0 projects RewriteSink::Error from the sink type before checking callback bounds.
    error: core::marker::PhantomData<E>,
}

impl<A, V, B, E> RewriteSink for RemapSink<'_, A, V, B, E>
where
    A: Allocator,
    V: FnMut(u32, bool, usize) -> Result<u32, E>,
    B: FnMut(u32, bool, usize) -> Result<u32, E>,
{
    type Error = E;

    fn put_value(&mut self, value: u32) -> Result<(), E> {
        let mapped = (self.map_val)(value, true, self.extra.len())?;
        self.extra.push(mapped);
        Ok(())
    }

    fn put_block(&mut self, block: u32) -> Result<(), E> {
        let mapped = (self.map_blk)(block, true, self.extra.len())?;
        self.extra.push(mapped);
        Ok(())
    }

    fn put_target(&mut self, block: u32, args: &[u32]) -> Result<(), E> {
        let current = self.ordinal;
        self.ordinal += 1;
        let mut appended: &[u32] = &[];
        let mut arm_args: &[(u32, u32)] = &[];
        match self.edges {
            EdgeEdit::Redirect { ordinal, block: target, drop_args } if current == ordinal => {
                self.extra.push(target);
                if drop_args {
                    self.extra.push(0);
                    return Ok(());
                }
            }
            EdgeEdit::Append { exit, values } if block == exit => {
                self.put_block(block)?;
                appended = values;
            }
            EdgeEdit::AppendByOrdinal(rest) => {
                self.put_block(block)?;
                let n = rest.iter().take_while(|pair| pair.0 == current).count();
                let (current_args, remaining) = rest.split_at(n);
                arm_args = current_args;
                self.edges = EdgeEdit::AppendByOrdinal(remaining);
            }
            EdgeEdit::Keep | EdgeEdit::Redirect { .. } | EdgeEdit::Append { .. } => self.put_block(block)?,
        }
        self.extra.push(to_u32(args.len() + appended.len() + arm_args.len()));
        for &arg in args {
            self.put_value(arg)?;
        }
        for &arg in appended {
            self.put_value(arg)?;
        }
        for &(_, arg) in arm_args {
            self.put_value(arg)?;
        }
        Ok(())
    }

    fn put_slot(&mut self, slot: u32) -> Result<(), E> {
        self.extra.push(slot);
        Ok(())
    }

    fn push_word(&mut self, word: u32) {
        self.extra.push(word);
    }

    fn push_words(&mut self, words: &[u32]) {
        self.extra.extend_from_slice(words);
    }
}

/// Append a verified instruction. Both callbacks receive `(old_id, is_extra, pos)`
/// so forward references can be patched in `func.extra[pos]` or `func.data[pos]`.
pub(super) fn copy_remapped_impl<A: Allocator, E>(
    view: &View<'_>,
    inst: usize,
    func: &mut Func<A>,
    mut map_val: impl FnMut(u32, bool, usize) -> Result<u32, E>,
    mut map_blk: impl FnMut(u32, bool, usize) -> Result<u32, E>,
    edges: EdgeEdit<'_>,
) -> Result<u32, E> {
    let op = view.op(inst);
    let (Some(&flags), Some(&ty), Some(&attr), Some(&loc), Some(&inst_data)) = (
        view.flags.get(inst), view.tys.get(inst), view.attrs.get(inst),
        view.locs.get(inst), view.data.get(inst),
    ) else {
        return Ok(NONE);
    };
    let new_inst = func.ops.len();
    let data = match op.info().layout {
        Layout::None => 0,
        Layout::Data(Field::Value) => map_val(inst_data, false, new_inst)?,
        Layout::Data(Field::Block) => map_blk(inst_data, false, new_inst)?,
        Layout::Data(
            Field::Imm | Field::Offset | Field::IntCond | Field::FloatCond | Field::Rmw
            | Field::Ref | Field::Sig | Field::Slot | Field::Intrinsic | Field::Asm
            | Field::Target | Field::Values | Field::Blocks | Field::Mask | Field::Const | Field::Cases,
        ) => inst_data,
        Layout::Extra(fields) => {
            let src = super::to_idx(inst_data);
            let start = func.extra.len();
            let dst = to_u32(start);
            let error: core::marker::PhantomData<E> = core::marker::PhantomData;
            let mut sink = RemapSink { extra: &mut func.extra, map_val, map_blk, edges, ordinal: 0, error };
            let Some(words) = view.extra.get(src..) else { return Ok(NONE) };
            if let Err(error) = rewrite_fields(words, fields, Ty(ty), view.tys, &mut sink) {
                sink.extra.truncate(start);
                return Err(error);
            }
            dst
        }
    };
    Ok(push_inst_at(func, op, Flags(flags), Ty(ty), data, attr, loc))
}

/// Copies instruction `inst` of `view` into `func`, recording a [`ValFixup`] whenever a value
/// operand maps to [`NONE`] in `val_map`.
#[must_use = "record the remapped instruction index in val_map so value-producing terminators (Invoke, InvokeIndirect, AsmBr) never leave unresolved ValFixups"]
pub(crate) fn copy_remapped_with_fixups<A: Allocator>(
    view: &View<'_>,
    inst: usize,
    val_map: &[u32],
    blk_map: Option<&[u32]>,
    func: &mut Func<A>,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) -> u32 {
    copy_remapped_with_edges(view, inst, val_map, blk_map, func, fixups, EdgeEdit::Keep)
}

/// Copy with deferred operands and a target edit.
#[must_use]
pub(super) fn copy_remapped_with_edges<A: Allocator>(
    view: &View<'_>,
    inst: usize,
    val_map: &[u32],
    blk_map: Option<&[u32]>,
    func: &mut Func<A>,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
    edges: EdgeEdit<'_>,
) -> u32 {
    copy_recording_fixups(
        view, inst, |v| EmitVal::resolve(val_map, v), blk_map, func, |fix| fixups.push(fix), edges,
    )
}

#[inline]
pub(super) fn br_arm_target(
    view: &View<'_>,
    br_inst: usize,
    take_then: bool,
    to_idx: impl Fn(u32) -> usize,
) -> (u32, usize, usize) {
    use super::at;

    let idx = to_idx(at(view.data, br_inst));
    let t_blk = at(view.extra, idx + 1);
    let t_argc = to_idx(at(view.extra, idx + 2));
    let e_at = idx + 3 + t_argc;
    let e_blk = at(view.extra, e_at);
    let e_argc = to_idx(at(view.extra, e_at + 1));
    if take_then { (t_blk, idx + 3, t_argc) } else { (e_blk, e_at + 2, e_argc) }
}

pub(super) fn emit_folded_br<A: Allocator>(
    view: &View<'_>,
    br_inst: usize,
    take_then: bool,
    to_idx: impl Fn(u32) -> usize + Copy,
    val_map: &[u32],
    blk_map: &[u32],
    direct_exit: Option<u32>,
    escaped_vals: &[u32],
    func: &mut Func<A>,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) {
    use super::at;

    let (tgt_old, args_start, argc) = br_arm_target(view, br_inst, take_then, to_idx);
    let appended = if direct_exit == Some(tgt_old) { escaped_vals } else { &[] };
    let dst_at = to_u32(func.extra.len());
    func.extra.push(at(blk_map, to_idx(tgt_old)));
    func.extra.push(to_u32(argc + appended.len()));
    for k in 0..argc {
        push_mapped_extra(func, val_map, at(view.extra, args_start + k), fixups);
    }
    for &ev in appended {
        push_mapped_extra(func, val_map, ev, fixups);
    }
    push_inst_at(func, Op::Jump, Flags::NONE, Ty::NONE, dst_at, 0, at(view.locs, br_inst));
}

/// Copy a loop version, forwarding escaped values to its direct exit.
#[must_use]
pub(super) fn copy_with_exit_args<A: Allocator>(
    view: &View<'_>,
    inst: usize,
    val_map: &[u32],
    blk_map: &[u32],
    direct_exit: Option<u32>,
    escaped_vals: &[u32],
    func: &mut Func<A>,
    fixups: &mut crate::GuardedVec<'_, ValFixup>,
) -> u32 {
    let edges = match direct_exit {
        Some(exit) => EdgeEdit::Append { exit, values: escaped_vals },
        None => EdgeEdit::Keep,
    };
    copy_remapped_with_edges(view, inst, val_map, Some(blk_map), func, fixups, edges)
}

pub(super) fn copy_recording_fixups<A: Allocator>(
    view: &View<'_>,
    inst: usize,
    mut resolve: impl FnMut(u32) -> EmitVal,
    blk_map: Option<&[u32]>,
    func: &mut Func<A>,
    mut record: impl FnMut(ValFixup),
    edges: EdgeEdit<'_>,
) -> u32 {
    match copy_remapped_impl::<A, core::convert::Infallible>(
        view,
        inst,
        func,
        |v, is_extra, pos| match resolve(v) {
            EmitVal::New(mapped) => Ok(mapped),
            EmitVal::Pending(old_val) => {
                record(if is_extra {
                    ValFixup::Extra { pos, old_val }
                } else {
                    ValFixup::Data { inst: pos, old_val }
                });
                Ok(0)
            }
        },
        |b, _, _| {
            Ok(match blk_map {
                Some(m) => m.get(to_idx(b)).copied().unwrap_or(NONE),
                None => b,
            })
        },
        edges,
    ) {
        Ok(out) => out,
        Err(never) => match never {},
    }
}

/// Copies instruction `inst` of `view` into `func`, returning [`SimplifyError::Refused`] if any
/// referenced value or block maps to [`NONE`].
pub(crate) fn copy_remapped_checked<A: Allocator>(
    view: &View<'_>,
    inst: usize,
    val_map: &[u32],
    blk_map: Option<&[u32]>,
    func: &mut Func<A>,
) -> Result<u32, SimplifyError> {
    let mapped = copy_remapped_impl(
        view,
        inst,
        func,
        |v, _, _| match val_map.get(usize::try_from(v).unwrap_or(usize::MAX)).copied() {
            Some(NONE) | None => Err(SimplifyError::Refused { inst, what: "a use of an unmapped value" }),
            Some(mapped) => Ok(mapped),
        },
        |b, _, _| match blk_map {
            Some(m) => match m.get(usize::try_from(b).unwrap_or(usize::MAX)).copied() {
                Some(NONE) | None => Err(SimplifyError::Refused { inst, what: "an edge to an unmapped block" }),
                Some(mapped) => Ok(mapped),
            },
            None => Ok(b),
        },
        EdgeEdit::Keep,
    )?;
    if mapped == NONE {
        return Err(SimplifyError::Refused { inst, what: "unrepresentable instruction or missing input column" });
    }
    Ok(mapped)
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::{
        EdgeEdit, NONE, ValFixup, apply_source_fixups, apply_val_fixups, copy_remapped_checked,
        copy_remapped_impl, dead, incoming,
    };
    use crate::{
        Flags, Op, Ty,
        builder::{Builder, Full, Param, Variadic},
        eval::{self, Outcome, Trap, Val},
        func::{BlockKind, Conv},
        simplify::{must_ok, to_u32},
    };

    #[test]
    fn dead_keeps_the_freeze_of_a_retained_load() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let ptr = b.param(Ty::PTR);
        let byte = b.load(Ty::I8, Flags::VOLATILE, ptr, 0, crate::builder::MemAttrs::default());
        let _discarded = b.unary(Op::Freeze, Flags::NONE, byte);
        b.ret(&[]);
        let input = must_ok(b.finish_checked());
        let out = must_ok(dead(input.view(), TestHeap));
        assert_eq!(out.view(), input.view());
    }

    #[test]
    fn incoming_refuses_each_failed_column_and_bad_targets() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let exit = b.create_block(BlockKind::Normal);
        b.begin(entry);
        b.jump((exit, &[]));
        b.begin(exit);
        b.ret(&[]);
        let input = must_ok(b.finish_checked());
        let view = input.view();
        for index in 0..3 {
            let fail = blaze_own::testing::FailAt::at(TestHeap, index);
            let provider = blaze_own::Erased::new(&fail);
            assert!(matches!(
                incoming(&view, &[true; 2], &[NONE; 2], provider.handle()),
                Err(crate::simplify::SimplifyError::Build(crate::BuildError::Allocation {
                    cause: blaze_own::AllocFailure::Refused { .. }, ..
                }))
            ));
        }
        let provider = blaze_own::Erased::new(TestHeap);
        assert!(incoming(&view, &[true], &[NONE; 2], provider.handle()).is_err());
        let mut bad = view;
        bad.extra = &[2, 0, 0];
        assert!(incoming(&bad, &[true; 2], &[NONE; 2], provider.handle()).is_err());
    }

    #[test]
    fn failed_operand_remap_leaves_output_intact() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64); 2], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        b.ret(&[x]);
        let input = must_ok(b.finish_checked());
        let view = input.view();
        let mut out = view.to_func_in(TestHeap);
        assert!(copy_remapped_checked(&view, view.terminator(entry), &[], None, &mut out).is_err());
        assert_eq!(out.view(), view);
        let first = ValFixup::Extra { pos: 1, old_val: 0 };
        let map = [y.0, NONE, to_u32(view.len())];
        for second in [
            ValFixup::Extra { pos: 1, old_val: 1 },
            ValFixup::Extra { pos: 1, old_val: 2 },
            ValFixup::Extra { pos: view.extra.len(), old_val: 0 },
            ValFixup::Data { inst: view.len(), old_val: 0 },
        ] {
            assert!(apply_val_fixups(&mut out, &map, &[first, second], "bad fixup").is_err());
            assert_eq!(out.view(), view);
            assert!(apply_source_fixups(&mut out, &map, &[(first, 0), (second, 1)], "bad fixup").is_err());
            assert_eq!(out.view(), view);
        }
        must_ok(apply_val_fixups(&mut out, &map, &[first], "valid fixup"));
        assert_eq!(out.view().extra, &[1, y.0]);
    }

    #[test]
    fn block_fixups_point_to_output_words_after_edge_arguments() {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1)], &[Param::of(Ty::I1)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let yes = b.create_block(BlockKind::Normal);
        let no = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let flag = b.param(Ty::I1);
        b.br(Flags::NONE, flag, (yes, &[flag]), (no, &[]));
        b.begin(yes);
        let arg = b.param(Ty::I1);
        b.ret(&[arg]);
        b.begin(no);
        b.ret(&[flag]);
        let input = must_ok(b.finish_checked());
        let view = input.view();
        let mut out = view.to_func_in(TestHeap);
        let start = out.extra.len();
        let scratch = blaze_own::Erased::new(TestHeap);
        let mut sites = super::super::scratch_vec(0, scratch.handle());
        must_ok(copy_remapped_impl::<_, core::convert::Infallible>(
            &view, view.terminator(entry), &mut out,
            |v, _, _| Ok(v),
            |block, extra, pos| {
                sites.push((block, extra, pos));
                Ok(NONE)
            },
            EdgeEdit::Keep,
        ));
        assert_eq!(sites.as_slice(), &[(yes.0, true, start + 1), (no.0, true, start + 4)]);
        assert_eq!(&out.extra[start..], &[flag.0, NONE, 1, flag.0, NONE, 0]);
    }

    #[test]
    fn dead_eliminates_trap_free_const_div_rem_and_preserves_trapping_div_rem() {
        let alloc = TestHeap;

        // 1. Dead trap-free constant divisors (`Udiv(x, 1)`, wide `Udiv(x, 1<<32)`, `Urem(x, 8)`,
        //    `Sdiv(x, 1)`, `Sdiv(x, -2)`, `Srem(x, 4)`, including `Flags::EXACT | Flags::NONZERO`)
        //    must all be eliminated by `dead()`.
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
        let _y = b.param(Ty::I64);
        let c1 = b.iconst(Ty::I64, 1);
        let c4 = b.iconst(Ty::I64, 4);
        let c8 = b.iconst(Ty::I64, 8);
        let c_neg2 = b.iconst(Ty::I64, u128::from(u64::from_ne_bytes((-2_i64).to_ne_bytes())));
        let c_wide = b.iconst(Ty::I64, 1u128 << 32);
        let _d1 = b.binary(Op::Udiv, Flags::EXACT | Flags::NONZERO, x, c1);
        let _d2 = b.binary(Op::Udiv, Flags::NONE, x, c_wide);
        let _d3 = b.binary(Op::Urem, Flags::NONE, x, c8);
        let _d4 = b.binary(Op::Sdiv, Flags::NONE, x, c1);
        let _d5 = b.binary(Op::Sdiv, Flags::NONE, x, c_neg2);
        let _d6 = b.binary(Op::Srem, Flags::NONE, x, c4);
        b.ret(&[x]);
        let func = must_ok(b.finish_checked());

        let cleaned = must_ok(dead(func.view(), alloc));
        let v = cleaned.view();
        for i in 0..v.len() {
            assert!(
                !matches!(v.op(i), Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem),
                "expected all dead trap-free div/rem removed, found {:?} at {i}",
                v.op(i)
            );
        }
        match must_ok(eval::run_in(v, &[Val::Int(42), Val::Int(0)], 10_000, alloc)) {
            Outcome::Returned(vals) => assert_eq!(vals.as_slice(), &[Val::Int(42)]),
            other @ (Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) => {
                panic!("expected Returned([42]), got {other:?}")
            }
        }

        // 2. Dead trapping or runtime-divisor ops MUST be preserved:
        //    - `Udiv(x, 0)`, `Urem(x, 0)`, `Sdiv(x, 0)`, `Srem(x, 0)` (div-by-zero)
        //    - `Sdiv(x, -1)`, `Srem(x, -1)` (signed MIN / -1 overflow hazard)
        //    - `Udiv(x, y)` (unknown runtime divisor `y`)
        let check_preserved = |op: Op, rhs_const: Option<u128>, test_x: u64, test_y: u64, expect_trap: Option<Trap>| {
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
            let rhs = match rhs_const {
                Some(c) => b.iconst(Ty::I64, c),
                None => y,
            };
            let _dead_div = b.binary(op, Flags::NONE, x, rhs);
            b.ret(&[x]);
            let f = must_ok(b.finish_checked());

            let out = must_ok(dead(f.view(), alloc));
            let count = (0..out.view().len()).filter(|&i| out.view().op(i) == op).count();
            assert_eq!(count, 1, "expected potentially-trapping dead {op:?} (rhs={rhs_const:?}) preserved");

            let args = [Val::Int(u128::from(test_x)), Val::Int(u128::from(test_y))];
            let before = must_ok(eval::run_in(f.view(), &args, 10_000, alloc));
            let after = must_ok(eval::run_in(out.view(), &args, 10_000, alloc));
            assert_eq!(before, after);
            if let Some(trap) = expect_trap {
                assert_eq!(after, Outcome::<TestHeap>::Trapped(trap));
            }
        };

        let neg1_u64 = u128::from(u64::MAX);
        let smin_u64 = u64::from_ne_bytes(i64::MIN.to_ne_bytes());
        check_preserved(Op::Udiv, Some(0), 10, 1, Some(Trap::DivByZero));
        check_preserved(Op::Urem, Some(0), 10, 1, Some(Trap::DivByZero));
        check_preserved(Op::Sdiv, Some(0), 10, 1, Some(Trap::DivByZero));
        check_preserved(Op::Srem, Some(0), 10, 1, Some(Trap::DivByZero));
        check_preserved(Op::Sdiv, Some(neg1_u64), smin_u64, 1, Some(Trap::DivOverflow));
        check_preserved(Op::Srem, Some(neg1_u64), smin_u64, 1, None);
        check_preserved(Op::Udiv, None, 10, 0, Some(Trap::DivByZero));

        // 3. `i1` edge case: in `i1`, `1` is signed `-1` (`MIN / -1` overflows for `sdiv`),
        //    so dead `sdiv i1 x, 1` is preserved while dead `udiv i1 x, 1` is removed.
        let mut bi1 = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig_i1 = bi1.sig(Conv::C, Variadic::No, &[Param::of(Ty::I1)], &[Param::of(Ty::I1)]);
        bi1.set_signature(sig_i1);
        let e = bi1.create_block(BlockKind::Normal);
        bi1.begin(e);
        let x1 = bi1.param(Ty::I1);
        let one1 = bi1.iconst(Ty::I1, 1);
        let _u1 = bi1.binary(Op::Udiv, Flags::NONE, x1, one1);
        let _s1 = bi1.binary(Op::Sdiv, Flags::NONE, x1, one1);
        bi1.ret(&[x1]);
        let fi1 = must_ok(bi1.finish_checked());
        let out_i1 = must_ok(dead(fi1.view(), alloc));
        let udiv_cnt = (0..out_i1.view().len()).filter(|&i| out_i1.view().op(i) == Op::Udiv).count();
        let sdiv_cnt = (0..out_i1.view().len()).filter(|&i| out_i1.view().op(i) == Op::Sdiv).count();
        assert_eq!(udiv_cnt, 0, "expected dead `udiv i1 x, 1` removed");
        assert_eq!(sdiv_cnt, 1, "expected dead `sdiv i1 x, 1` (signed -1) preserved");
    }
}
