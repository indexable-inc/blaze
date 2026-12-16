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

use blaze_own::Vec;

use super::{SimplifyError, to_u32, trunc_u32};
use crate::{
    Block, Flags, Func, Op, Ty, View,
    arith::{iconst_value, sext, wide_value},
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
    let fields = match view.op(inst).info().layout {
        Layout::None => return,
        Layout::Data(Field::Value) => return f(Item::Value(view.data[inst])),
        Layout::Data(_) => return,
        Layout::Extra(fields) => fields,
    };
    let words = view.extra;
    let mut at = view.data[inst] as usize;
    let mut ordinal = 0u32;
    let mut scrutinee = None;
    let target = |at: &mut usize, ordinal: &mut u32, f: &mut dyn FnMut(Item)| {
        let block = words[*at];
        let n = words[*at + 1] as usize;
        f(Item::Edge(Edge { block, args: Some((*at + 2, n)), ordinal: *ordinal }));
        *ordinal += 1;
        *at += 2 + n;
    };
    for &field in fields {
        match field {
            Field::Value => {
                scrutinee = Some(words[at]);
                f(Item::Value(words[at]));
                at += 1;
            }
            Field::Block => {
                f(Item::Edge(Edge { block: words[at], args: None, ordinal: NONE }));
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
            | Field::Asm => at += 1,
            Field::Target => target(&mut at, &mut ordinal, &mut f),
            Field::Values => {
                let n = words[at] as usize;
                for k in 0..n {
                    f(Item::Value(words[at + 1 + k]));
                }
                at += 1 + n;
            }
            Field::Blocks => {
                let n = words[at] as usize;
                for k in 0..n {
                    f(Item::Edge(Edge { block: words[at + 1 + k], args: None, ordinal: NONE }));
                }
                at += 1 + n;
            }
            Field::Mask => at += 1 + words[at] as usize,
            Field::Const => at += Ty(view.tys[inst]).const_words() as usize,
            Field::Cases => {
                let width = scrutinee.map_or(0, |it: u32| Ty(view.tys[it as usize]).const_words()) as usize;
                let n = words[at] as usize;
                at += 1;
                for _ in 0..n {
                    at += width;
                    target(&mut at, &mut ordinal, &mut f);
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
                for &arg in &view.extra[start..start + count] {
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

/// `len` copies of `item` in `alloc`.
pub(crate) fn filled<T: Clone, A: Allocator + Copy>(len: usize, item: T, alloc: &A) -> Vec<T, A> {
    Vec::from_elem_in(item, len, *alloc)
}

/// Per block, whether an edge path from the entry reaches it; a terminator with a `jump`
/// choice (`jump[inst] != NONE`) has only that target as an edge. A work list.
pub(super) fn reachable<A: Allocator + Copy>(view: &View<'_>, jump: &[u32], alloc: &A) -> Vec<bool, A> {
    let wave_allocator = blaze_own::Erased::new(*alloc);
    let wave_alloc = wave_allocator.handle();
    let mut seen = filled(view.blocks(), false, alloc);
    let mut work = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(view.blocks()) },
        move |v: blaze_own::cap::Vec<u32>| with alloc = wave_alloc { v.free() },
    );
    seen[0] = true;
    with alloc = wave_alloc { work.push(0) };
    while let Some(b) = work.pop() {
        let end = view.terminator(Block(b));
        let chosen = jump[end];
        each(view, end, |item| {
            if let Item::Edge(edge) = item {
                if (chosen == NONE || edge.ordinal == chosen) && !seen[edge.block as usize] {
                    seen[edge.block as usize] = true;
                    with alloc = wave_alloc { work.push(edge.block) };
                }
            }
        });
    }
    seen
}

/// The edges into each block from the reached blocks, as their arguments' places in `extra`
/// (CSR), and whether every such edge is a target with arguments.
pub(super) struct Incoming<A: Allocator> {
    starts: Vec<u32, A>,
    args: Vec<u32, A>,
    /// Per block: every edge into it is a target with arguments, and it is not the entry: its
    /// parameters may be dropped with their arguments.
    pub(super) targets_only: Vec<bool, A>,
}

impl<A: Allocator> Incoming<A> {
    /// Where the arguments of each edge into `block` start in `extra`.
    pub(super) fn edges_into(&self, block: usize) -> &[u32] {
        &self.args[self.starts[block] as usize..self.starts[block + 1] as usize]
    }
}

pub(super) fn incoming<A: Allocator + Copy>(
    view: &View<'_>,
    reached: &[bool],
    jump: &[u32],
    alloc: &A,
) -> Incoming<A> {
    let blocks = view.blocks();
    let mut starts = filled(blocks + 1, 0u32, alloc);
    let mut args = Vec::new_in(*alloc);
    let mut targets_only = filled(blocks, true, alloc);
    targets_only[0] = false;
    crate::cfg::build_csr::<u32, _>(&mut starts, &mut args, |v, n| v.resize(n, 0u32), |emit| {
        for b in 0..blocks {
            if !reached[b] {
                continue;
            }
            let term = view.terminator(Block(to_u32(b)));
            let chosen = jump[term];
            each(view, term, |item| {
                if let Item::Edge(edge) = item
                    && (chosen == NONE || edge.ordinal == chosen)
                {
                    let to = edge.block as usize;
                    match edge.args {
                        Some((at, _)) => emit(to, to_u32(at)),
                        None => targets_only[to] = false,
                    }
                }
            });
        }
    });
    Incoming { starts, args, targets_only }
}

/// Per instruction, its block.
pub(super) fn owners<A: Allocator + Copy>(view: &View<'_>, alloc: &A) -> Vec<u32, A> {
    let mut owner = filled(view.len(), NONE, alloc);
    for b in 0..view.blocks() {
        for inst in view.block(Block(b as u32)) {
            owner[inst] = b as u32;
        }
    }
    owner
}

/// The integer value of `value` when an `iconst` or `iconst_wide` of a scalar integer type
/// makes it: the evaluator's reading of the constant ([`iconst_value`], [`wide_value`]).
pub(super) fn constant_of(view: &View<'_>, value: u32) -> Option<u128> {
    let at = value as usize;
    let ty = Ty(view.tys[at]);
    if !ty.is_scalar() || !ty.is_int() || view.flags(at) != Flags::NONE {
        return None;
    }
    let width = ty.bits(view.head.ptr_bits);
    match view.op(at) {
        Op::Iconst => Some(iconst_value(view.data[at], width)),
        Op::IconstWide => {
            let start = view.data[at] as usize;
            Some(wide_value(&view.extra[start..start + ty.const_words() as usize], width))
        }
        _ => None,
    }
}

/// What a rewrite keeps and changes: [`rebuild`]'s input.
pub(super) struct Edit<A: Allocator> {
    /// Per block: it stays.
    pub(super) block_kept: Vec<bool, A>,
    /// Per instruction: it stays (a parameter's arguments go with it).
    pub(super) inst_kept: Vec<bool, A>,
    /// Per value: the value every use of it reads instead, itself if none; never a value
    /// that itself stands for another.
    pub(super) stands: Vec<u32, A>,
    /// Per instruction: the integer it becomes (an `iconst` or `iconst_wide` of its type).
    pub(super) constant: Vec<Option<u128>, A>,
    /// Per instruction: [`NONE`], or for a `br` or `switch` the target ([`Edge::ordinal`])
    /// it becomes a `jump` to.
    pub(super) jump: Vec<u32, A>,
    /// Per instruction: [`NONE`], or for a `call_indirect` the `RefId` (of `RefKind::Func`)
    /// it devirtualizes into a direct `call` of.
    pub(super) devirt: Vec<u32, A>,
    /// Per block: [`NONE`], or the sole-predecessor block `B` coalesced into this block across
    /// its `jump` terminator (dropping this block's `jump` and `B`'s parameters).
    pub(super) merge_next: Vec<u32, A>,
    /// Per instruction: `Some([a, b, c])` when an `fadd(fmul(a, b), c)` with `Flags::CONTRACT`
    /// is fused into a single hardware `Op::Fma(a, b, c)`.
    pub(super) fma_fuse: Vec<Option<[u32; 3]>, A>,
    /// Per instruction: bitmask ANDed into `view.flags[inst]` (`0xFF` keeps all flags; GVN
    /// clears promise flags not shared by all merged duplicates, matching LLVM's `andIRFlags`).
    pub(super) flags_and: Vec<u8, A>,
}

/// The function `view` with `edit` made, in `alloc`, verified.
pub(super) fn rebuild<A: Allocator + Copy>(view: View<'_>, edit: &Edit<A>, alloc: A) -> Result<Func<A>, SimplifyError> {
    let wave_allocator = blaze_own::Erased::new(alloc);
    let wave_alloc = wave_allocator.handle();
    if !edit.block_kept[0] {
        return Err(SimplifyError::Refused { inst: 0, what: "a rewrite without the entry block" });
    }
    let blocks = view.blocks();
    let len = view.len();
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
        let mut new_inst = filled(len, NONE, &alloc);
        let mut next = 0u32;
        for inst in 0..len {
            if edit.inst_kept[inst] {
                new_inst[inst] = next;
                next += 1;
            }
        }
        let mut new_block = filled(blocks, NONE, &alloc);
        let mut next = 0u32;
        for b in 0..blocks {
            if edit.block_kept[b] {
                new_block[b] = next;
                next += 1;
            }
        }
        let mut out = Out { view, edit, stands: &edit.stands, new_inst, new_block, func };
        for b in (0..blocks).filter(|&b| edit.block_kept[b]) {
            out.func.block_starts.push(out.func.ops.len() as u32);
            out.func.block_kinds.push(view.block_kinds[b]);
            for inst in view.block(Block(b as u32)).filter(|&inst| edit.inst_kept[inst]) {
                out.inst(inst)?;
            }
        }
        let func = out.func;
        verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
        return Ok(func);
    }

    // Coalescing path: merge `A -> Jump(B, args)` chains into single blocks.
    let mut merged_into_pred = filled(blocks, false, &alloc);
    let mut resolved_stands = blaze_own::LinearGuard::new(
        with alloc = wave_alloc { blaze_own::cap::Vec::with_capacity(len) },
        move |v: blaze_own::cap::Vec<_>| with alloc = wave_alloc { v.free() },
    );
    with alloc = wave_alloc { resolved_stands.extend_from_slice(&edit.stands) };

    for a in 0..blocks {
        if !edit.block_kept[a] {
            continue;
        }
        let b = edit.merge_next[a];
        if b == NONE {
            continue;
        }
        let b_idx = b as usize;
        merged_into_pred[b_idx] = true;
        // Redirect `B`'s parameters to `A`'s `Jump` arguments.
        let term = view.terminator(Block(a as u32));
        let jump_at = view.data[term] as usize;
        let arg_count = view.extra[jump_at + 1] as usize;
        let params = view.params(Block(b));
        if params.len() != arg_count {
            return Err(SimplifyError::Refused {
                inst: term,
                what: "a coalesced jump given another number of arguments than its target's parameters",
            });
        }
        for k in 0..arg_count {
            let arg = view.extra[jump_at + 2 + k];
            resolved_stands[params.start + k] = edit.stands[arg as usize];
        }
    }
    // Path-compress `resolved_stands` so transitive chains across arbitrary block order resolve in O(1).
    for v in 0..len {
        let mut cur = resolved_stands[v];
        for _ in 0..=len {
            let next = resolved_stands[cur as usize];
            if next == cur {
                break;
            }
            cur = next;
        }
        resolved_stands[v] = cur;
    }

    let mut new_block = filled(blocks, NONE, &alloc);
    let mut new_inst = filled(len, NONE, &alloc);
    let mut next_block = 0u32;
    let mut next_inst = 0u32;
    for head in 0..blocks {
        if !edit.block_kept[head] || merged_into_pred[head] {
            continue;
        }
        new_block[head] = next_block;
        next_block += 1;
        let mut cur = head;
        for _ in 0..blocks {
            let range = view.block(Block(cur as u32));
            let start = if cur == head { range.start } else { view.params(Block(cur as u32)).end };
            let next = edit.merge_next[cur];
            let end = if next != NONE { range.end - 1 } else { range.end };
            for inst in start..end {
                if edit.inst_kept[inst] {
                    new_inst[inst] = next_inst;
                    next_inst += 1;
                }
            }
            if next == NONE {
                break;
            }
            cur = next as usize;
        }
    }

    let mut out = Out { view, edit, stands: &resolved_stands, new_inst, new_block, func };
    for head in 0..blocks {
        if !edit.block_kept[head] || merged_into_pred[head] {
            continue;
        }
        out.func.block_starts.push(out.func.ops.len() as u32);
        out.func.block_kinds.push(view.block_kinds[head]);
        let mut cur = head;
        for _ in 0..blocks {
            let range = view.block(Block(cur as u32));
            let start = if cur == head { range.start } else { view.params(Block(cur as u32)).end };
            let next = edit.merge_next[cur];
            let end = if next != NONE { range.end - 1 } else { range.end };
            for inst in start..end {
                if edit.inst_kept[inst] {
                    out.inst(inst)?;
                }
            }
            if next == NONE {
                break;
            }
            cur = next as usize;
        }
    }
    let func = out.func;
    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok(func)
}

/// The output being made by [`rebuild`].
struct Out<'v, 'e, A: Allocator + Copy> {
    view: View<'v>,
    edit: &'e Edit<A>,
    stands: &'e [u32],
    new_inst: Vec<u32, A>,
    new_block: Vec<u32, A>,
    func: Func<A>,
}

impl<A: Allocator + Copy> Out<'_, '_, A> {
    fn raw(&mut self, op: Op, flags: u8, ty: u16, data: u32, attrs: u32, loc: u32) {
        self.func.ops.push(op as u8);
        self.func.flags.push(flags);
        self.func.tys.push(ty);
        self.func.data.push(data);
        self.func.attrs.push(attrs);
        self.func.locs.push(loc);
    }

    /// The output's number of the value a use of `value` in `inst` reads.
    fn value(&self, inst: usize, value: u32) -> Result<u32, SimplifyError> {
        let reads = self.stands[value as usize];
        match self.new_inst[reads as usize] {
            NONE => Err(SimplifyError::Refused { inst, what: "a use of a value the rewrite removed" }),
            it => Ok(it),
        }
    }

    /// Appends the target to `block` with the arguments at `extra[at..at + n]`, the arguments
    /// of removed parameters left out.
    fn target(&mut self, inst: usize, block: u32, at: usize, n: usize) -> Result<(), SimplifyError> {
        let to = self.new_block[block as usize];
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
        for k in 0..n {
            if self.edit.inst_kept[params.start + k] {
                let value = self.value(inst, self.view.extra[at + k])?;
                self.func.extra.push(value);
                kept += 1;
            }
        }
        self.func.extra[count_at] = kept;
        Ok(())
    }

    /// Appends the operands `fields` of `inst`, from `extra[at..]`, as the output names them.
    fn rewrite(&mut self, inst: usize, fields: &[Field]) -> Result<(), SimplifyError> {
        let view = self.view;
        let words = view.extra;
        let mut at = view.data[inst] as usize;
        let mut scrutinee = None;
        for &field in fields {
            match field {
                Field::Value => {
                    scrutinee = Some(words[at]);
                    let value = self.value(inst, words[at])?;
                    self.func.extra.push(value);
                    at += 1;
                }
                Field::Block => {
                    let to = self.new_block[words[at] as usize];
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
                    self.func.extra.push(words[at]);
                    at += 1;
                }
                Field::Target => {
                    let (block, n) = (words[at], words[at + 1] as usize);
                    self.target(inst, block, at + 2, n)?;
                    at += 2 + n;
                }
                Field::Values => {
                    let n = words[at] as usize;
                    self.func.extra.push(n as u32);
                    for k in 0..n {
                        let value = self.value(inst, words[at + 1 + k])?;
                        self.func.extra.push(value);
                    }
                    at += 1 + n;
                }
                Field::Blocks => {
                    let n = words[at] as usize;
                    self.func.extra.push(n as u32);
                    for k in 0..n {
                        let to = self.new_block[words[at + 1 + k] as usize];
                        if to == NONE {
                            return Err(SimplifyError::Refused { inst, what: "an edge to a block the rewrite removed" });
                        }
                        self.func.extra.push(to);
                    }
                    at += 1 + n;
                }
                Field::Mask => {
                    let n = words[at] as usize;
                    self.func.extra.extend_from_slice(&words[at..at + 1 + n]);
                    at += 1 + n;
                }
                Field::Const => {
                    let n = Ty(view.tys[inst]).const_words() as usize;
                    self.func.extra.extend_from_slice(&words[at..at + n]);
                    at += n;
                }
                Field::Cases => {
                    let width = scrutinee.map_or(0, |it: u32| Ty(view.tys[it as usize]).const_words()) as usize;
                    let n = words[at] as usize;
                    self.func.extra.push(n as u32);
                    at += 1;
                    for _ in 0..n {
                        self.func.extra.extend_from_slice(&words[at..at + width]);
                        at += width;
                        let (block, args) = (words[at], words[at + 1] as usize);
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
            let word0 = u32::from_le_bytes([le[0], le[1], le[2], le[3]]);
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
            return self.raw(Op::Iconst, 0, ty.0, value as u32, 0, loc);
        }
        match i32::try_from(sext(value, bits)) {
            Ok(small) => self.raw(Op::Iconst, 0, ty.0, small as u32, 0, loc),
            Err(_) => {
                let start = self.func.extra.len() as u32;
                for word in 0..ty.const_words() {
                    self.func.extra.push((value >> (32 * word)) as u32);
                }
                self.raw(Op::IconstWide, 0, ty.0, start, 0, loc);
            }
        }
    }

    /// Copies instruction `inst` as the edit says.
    fn inst(&mut self, inst: usize) -> Result<(), SimplifyError> {
        let view = self.view;
        let op = view.op(inst);
        let flags = view.flags[inst] & self.edit.flags_and.get(inst).copied().unwrap_or(u8::MAX);
        let (ty, attrs, loc) = (view.tys[inst], view.attrs[inst], view.locs[inst]);
        if let Some(value) = self.edit.constant[inst] {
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
        let target_ref = self.edit.devirt[inst];
        if target_ref != NONE {
            let words = view.extra;
            let at = view.data[inst] as usize;
            let sig = words[at + 1];
            let n = words[at + 2] as usize;
            let start = self.func.extra.len() as u32;
            self.func.extra.push(target_ref);
            self.func.extra.push(sig);
            self.func.extra.push(n as u32);
            for k in 0..n {
                let value = self.value(inst, words[at + 3 + k])?;
                self.func.extra.push(value);
            }
            self.raw(Op::Call, flags, ty, start, attrs, loc);
            return Ok(());
        }
        let chosen = self.edit.jump[inst];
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
            let start = self.func.extra.len() as u32;
            self.target(inst, block, at, n)?;
            self.raw(Op::Jump, 0, Ty::NONE.0, start, 0, loc);
            return Ok(());
        }
        let data = match op.info().layout {
            Layout::None => 0,
            Layout::Data(Field::Value) => self.value(inst, view.data[inst])?,
            Layout::Data(_) => view.data[inst],
            Layout::Extra(fields) => {
                let start = self.func.extra.len() as u32;
                self.rewrite(inst, fields)?;
                start
            }
        };
        self.raw(op, flags, ty, data, attrs, loc);
        Ok(())
    }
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

/// Extracts `(value, width)` when `rhs_inst` is a scalar integer `Iconst` or `IconstWide`,
/// with `value` masked to `width` bits via [`iconst_value`] / [`wide_value`].
fn const_rhs_int(view: &View<'_>, rhs_inst: u32) -> Option<(u128, u32)> {
    let at = usize::try_from(rhs_inst).ok()?;
    let ty = view.tys.get(at).copied().map(Ty)?;
    if !ty.is_scalar() || !ty.is_int() || view.flags.get(at).copied()? != 0 {
        return None;
    }
    let width = ty.bits(view.head.ptr_bits);
    if width == 0 {
        return None;
    }
    match view.ops.get(at).copied().and_then(Op::from_byte)? {
        Op::Iconst => {
            let word = view.data.get(at).copied()?;
            Some((iconst_value(word, width), width))
        }
        Op::IconstWide => {
            let start = view.data.get(at).copied().and_then(|d| usize::try_from(d).ok())?;
            let words = usize::try_from(ty.const_words()).ok()?;
            let end = start.checked_add(words)?;
            let slice = view.extra.get(start..end)?;
            Some((wide_value(slice, width), width))
        }
        _ => None,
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
    let sig = view.sig(SigId(view.head.sig));
    let first = sig.params.len();
    if sig.bits != 0
        || !matches!(
            Conv::from_byte(sig.conv),
            Some(Conv::C | Conv::SysV64 | Conv::Win64 | Conv::Aapcs | Conv::PreserveMost)
        )
        || sig.rets.len() > 1
        || view.len() != first + sig.rets.len() + 1
        || view.op(view.len() - 1) != Op::Return
        || sig.params.iter().chain(sig.rets).any(|p| p.kind != ParamKind::Value.to_byte())
    {
        return None;
    }
    let ret = view.data[view.len() - 1] as usize;
    if sig.rets.is_empty() {
        return (view.extra[ret] == 0).then_some(EmptyReturn::Void);
    }
    let literal = matches!(
        view.op(first),
        Op::Iconst | Op::IconstWide | Op::Fconst | Op::FconstWide | Op::Vconst | Op::Null
    );
    (literal && view.extra[ret] == 1 && view.extra[ret + 1] as usize == first)
        .then_some(EmptyReturn::Constant(first))
}

/// Whether `inst` is a verified `#[blaze::pure]` direct `Op::Call` (`Flags::PURE`) with no `sret`
/// output parameter: total, non-trapping, zero side effects, and safe to drop when unused.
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
    let sig = view.sig(crate::func::SigId(sig_word));
    !sig.params
        .iter()
        .any(|p| crate::func::ParamKind::from_byte(p.kind) == Some(crate::func::ParamKind::Sret))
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
    let Some((rhs, width)) = const_rhs_int(view, rhs_inst) else {
        return false;
    };
    match op {
        Op::Udiv | Op::Urem => rhs != 0,
        Op::Sdiv | Op::Srem => {
            let signed = sext(rhs, width);
            signed != 0 && signed != -1
        }
        _ => false,
    }
}

/// The target a trivial terminator becomes a `jump` to, [`NONE`] if it is not trivial: a
/// `br` on a constant, a `br` whose two targets are the same block with the same arguments,
/// a `switch` on a constant (its matching case, else its default).
fn trivial(view: &View<'_>, inst: usize) -> u32 {
    match view.op(inst) {
        Op::Br => {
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
        }
        Op::Switch => {
            let mut o = view.operands(inst);
            let scrutinee = o.value();
            let Some(value) = constant_of(view, scrutinee.0) else { return NONE };
            let width = Ty(view.tys[scrutinee.index()]).bits(view.head.ptr_bits);
            o.target();
            let found = o.cases(scrutinee).position(|(words, _)| wide_value(words, width) == value);
            match found {
                Some(case) => 1 + case as u32,
                None => 0,
            }
        }
        _ => NONE,
    }
}

/// The function `view` without its dead code and trivial branches, in `alloc`, verified:
/// the module's [`dead`] pass.
pub fn dead<A: Allocator + Copy>(view: View<'_>, alloc: A) -> Result<Func<A>, SimplifyError> {
    dead_inner(view, false, alloc)
}

/// Like [`dead`], but also treats `Op::Assume` as removable so pure proof computations that
/// exist solely to feed `Op::Assume` (e.g. `core::simd::Mask::from_simd` / `assert_unchecked`
/// precondition checks) are eliminated right before machine code generation after all LIR
/// analyses have already consumed them.
pub fn dead_strip_assumes<A: Allocator + Copy>(view: View<'_>, alloc: A) -> Result<Func<A>, SimplifyError> {
    dead_inner(view, true, alloc)
}

fn dead_inner<A: Allocator + Copy>(
    view: View<'_>,
    strip_assumes: bool,
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    if view.blocks() == 0 {
        return Err(SimplifyError::Refused { inst: 0, what: "a function with no blocks" });
    }
    let len = view.len();
    let mut jump = filled(len, NONE, &alloc);
    let mut any_jump = false;
    for b in 0..view.blocks() {
        let end = view.terminator(Block(b as u32));
        let chosen = trivial(&view, end);
        if chosen != NONE {
            jump[end] = chosen;
            any_jump = true;
        }
    }
    let reached = reachable(&view, &jump, &alloc);
    let into = incoming(&view, &reached, &jump, &alloc);
    let owner = owners(&view, &alloc);
    let mut live = filled(len, false, &alloc);
    let mut live_count = 0usize;
    let mut work: Vec<u32, A> = Vec::with_capacity_in(len, alloc);
    let mark = |live: &mut Vec<bool, A>, work: &mut Vec<u32, A>, live_count: &mut usize, value: u32| {
        if !live[value as usize] {
            live[value as usize] = true;
            *live_count += 1;
            work.push(value);
        }
    };
    // The roots: every effect of a reached block, and the parameters that must stay.
    for b in (0..view.blocks()).filter(|&b| reached[b]) {
        let block = Block(b as u32);
        for inst in view.block(block) {
            let root = match view.op(inst) {
                Op::Param => !into.targets_only[b],
                Op::Assume if strip_assumes => false,
                op => {
                    !removable(op)
                        && !is_trap_free_div_rem(&view, inst)
                        && !is_pure_removable_call(&view, inst)
                }
            };
            if root {
                mark(&mut live, &mut work, &mut live_count, inst as u32);
            }
        }
    }
    while let Some(value) = work.pop() {
        let at = value as usize;
        if view.op(at) == Op::Param {
            // A live parameter makes its argument on every edge into its block live.
            let b = owner[at] as usize;
            let k = at - view.params(Block(b as u32)).start;
            for &args in into.edges_into(b) {
                mark(&mut live, &mut work, &mut live_count, view.extra[args as usize + k]);
            }
            continue;
        }
        if jump[at] != NONE {
            // A `jump` now: it reads only its target's arguments, live by their parameters.
            continue;
        }
        // Operands only, by design: a target's argument is live through its parameter (above),
        // so an unused parameter's arguments stay dead and go with it.
        for_each_operand_use(&view, at, |used| mark(&mut live, &mut work, &mut live_count, used));
    }
    let blocks = view.blocks();
    let mut merge_next = filled(blocks, NONE, &alloc);
    let mut any_merge = false;
    for a in 0..blocks {
        if !reached[a] {
            continue;
        }
        let term = view.terminator(Block(a as u32));
        if view.op(term) != Op::Jump {
            continue;
        }
        let b = view.extra[view.data[term] as usize];
        let b_idx = b as usize;
        if b != 0
            && b_idx != a
            && reached[b_idx]
            && into.targets_only[b_idx]
            && into.edges_into(b_idx).len() == 1
            && !view.block_kind(Block(b)).is_landing()
        {
            merge_next[a] = b;
            any_merge = true;
        }
    }
    if !any_jump && !any_merge && live_count == len && reached.iter().all(|&r| r) {
        verify::verify_in(view, alloc).map_err(SimplifyError::Verify)?;
        return Ok(view.to_func_in(alloc));
    }
    let mut stands = Vec::with_capacity_in(len, alloc);
    for value in 0..len as u32 {
        stands.push(value);
    }
    let edit = Edit {
        block_kept: reached,
        inst_kept: live,
        stands,
        constant: filled(len, None, &alloc),
        jump,
        devirt: filled(len, NONE, &alloc),
        merge_next,
        fma_fuse: filled(len, None, &alloc),
        flags_and: filled(len, u8::MAX, &alloc),
    };
    rebuild(view, &edit, alloc)
}

/// Coalesces single-predecessor `jump` chains (`A -> Jump(B, args)` when `B` has `A` as its
/// sole reached predecessor) without altering any live computation, in `alloc`, verified.
pub fn coalesce_cfg<A: Allocator + Copy>(view: View<'_>, alloc: A) -> Result<Func<A>, SimplifyError> {
    if view.blocks() == 0 {
        return Err(SimplifyError::Refused { inst: 0, what: "a function with no blocks" });
    }
    let blocks = view.blocks();
    let len = view.len();
    let no_jumps = filled(len, NONE, &alloc);
    let reached = reachable(&view, &no_jumps, &alloc);
    let into = incoming(&view, &reached, &no_jumps, &alloc);
    let mut merge_next = filled(blocks, NONE, &alloc);
    let mut any_merge = false;
    for a in 0..blocks {
        if !reached[a] {
            continue;
        }
        let term = view.terminator(Block(a as u32));
        if view.op(term) != Op::Jump {
            continue;
        }
        let b = view.extra[view.data[term] as usize];
        let b_idx = b as usize;
        if b != 0
            && b_idx != a
            && reached[b_idx]
            && into.targets_only[b_idx]
            && into.edges_into(b_idx).len() == 1
            && !view.block_kind(Block(b)).is_landing()
        {
            merge_next[a] = b;
            any_merge = true;
        }
    }
    if !any_merge && reached.iter().all(|&r| r) {
        verify::verify_in(view, alloc).map_err(SimplifyError::Verify)?;
        return Ok(view.to_func_in(alloc));
    }
    let mut stands = Vec::with_capacity_in(len, alloc);
    for value in 0..len as u32 {
        stands.push(value);
    }
    let mut inst_kept = filled(len, false, &alloc);
    for b in 0..blocks {
        if reached.get(b).copied().unwrap_or(false)
            && let Ok(b_u32) = u32::try_from(b)
        {
            for inst in view.block(Block(b_u32)) {
                if let Some(slot) = inst_kept.get_mut(inst) {
                    *slot = true;
                }
            }
        }
    }
    let edit = Edit {
        block_kept: reached,
        inst_kept,
        stands,
        constant: filled(len, None, &alloc),
        jump: no_jumps,
        devirt: filled(len, NONE, &alloc),
        merge_next,
        fma_fuse: filled(len, None, &alloc),
        flags_and: filled(len, u8::MAX, &alloc),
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
    fixups: &mut Vec<ValFixup, A>,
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
    fixups: &mut Vec<ValFixup, A>,
) {
    push_emit_val(func, EmitVal::resolve(val_map, old_val), fixups);
}

/// Looks up `old_val` in `val_map` for a `Layout::Data(Field::Value)` instruction at `out_inst`,
/// recording a [`ValFixup::Data`] when `val_map[old_val] == NONE`.
#[inline]
pub(crate) fn map_data_val<A: Allocator>(
    out_inst: usize,
    val_map: &[u32],
    old_val: u32,
    fixups: &mut Vec<ValFixup, A>,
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
pub(crate) fn emit_data_val<A: Allocator>(
    out_inst: usize,
    val: EmitVal,
    fixups: &mut Vec<ValFixup, A>,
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

enum WidePayload {
    TwoWords,
    ZeroExtendToType,
}

/// Narrow integers store their low bits inline. Wider integers can use the
/// inline form only when sign-extending the immediate recovers the value.
fn emit_iconst<A: Allocator>(
    ptr_bits: u32,
    func: &mut Func<A>,
    ty: Ty,
    val: u64,
    loc: u32,
    payload: WidePayload,
) -> u32 {
    let bits = ty.bits(ptr_bits);
    let data = if bits <= 32 {
        trunc_u32(val & ((1u64 << bits) - 1))
    } else if let Ok(v32) = i32::try_from(val.cast_signed()) {
        v32.cast_unsigned()
    } else {
        let idx = to_u32(func.extra.len());
        func.extra.push(trunc_u32(val));
        func.extra.push(trunc_u32(val >> 32));
        if bits == 128 && matches!(payload, WidePayload::ZeroExtendToType) {
            func.extra.push(0);
            func.extra.push(0);
        }
        return push_inst_at(func, Op::IconstWide, Flags::NONE, ty, idx, 0, loc);
    };
    push_inst_at(func, Op::Iconst, Flags::NONE, ty, data, 0, loc)
}

pub(super) fn push_iconst_at<A: Allocator>(
    ptr_bits: u32,
    func: &mut Func<A>,
    ty: Ty,
    val: u64,
    loc: u32,
) -> u32 {
    emit_iconst(ptr_bits, func, ty, val, loc, WidePayload::TwoWords)
}

/// AMAC also emits 128-bit constants with a zero upper half.
pub(super) fn push_iconst_full<A: Allocator>(func: &mut Func<A>, ty: Ty, val: u64) -> u32 {
    emit_iconst(64, func, ty, val, 0, WidePayload::ZeroExtendToType)
}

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
    fixups: &mut Vec<ValFixup, A>,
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
    fixups: &mut Vec<ValFixup, A>,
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
    fixups: &mut Vec<ValFixup, A>,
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
    fixups: &mut Vec<ValFixup, A>,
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
    fixups: &mut Vec<ValFixup, A>,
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
pub(crate) fn forward_fixups_with_aliases<A: Allocator>(
    local_fixups: &mut Vec<ValFixup, A>,
    aliases: &[(u32, u32)],
    outer_fixups: &mut Vec<ValFixup, A>,
) {
    for fix in local_fixups.drain(..) {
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
        if !fix.try_apply(func, val_map) {
            return Err(unmapped(fix));
        }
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
    fixups: &mut Vec<(ValFixup, usize), A>,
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
        if !fix.try_apply(func, val_map) {
            return Err(SimplifyError::Refused { inst, what });
        }
    }
    Ok(())
}

/// Resolves fixups recorded for a cloned region against `local_map`; any fixup still unmapped
/// (`NONE`, i.e. referencing an outer block not yet emitted) is forwarded to `outer_fixups`.
pub(crate) fn resolve_or_forward_fixups<A: Allocator>(
    func: &mut Func<A>,
    local_map: &[u32],
    local_fixups: &[ValFixup],
    outer_fixups: &mut Vec<ValFixup, A>,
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
                arm_args = &rest[..n];
                self.edges = EdgeEdit::AppendByOrdinal(&rest[n..]);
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
    let flags = view.flags[inst];
    let ty = view.tys[inst];
    let attr = view.attrs[inst];
    let loc = view.locs[inst];
    let inst_data = view.data[inst];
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
            let dst = to_u32(func.extra.len());
            let error: core::marker::PhantomData<E> = core::marker::PhantomData;
            let mut sink = RemapSink { extra: &mut func.extra, map_val, map_blk, edges, ordinal: 0, error };
            rewrite_fields(&view.extra[src..], fields, Ty(ty), view.tys, &mut sink)?;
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
    fixups: &mut Vec<ValFixup, A>,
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
    fixups: &mut Vec<ValFixup, A>,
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
    fixups: &mut Vec<ValFixup, A>,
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
    fixups: &mut Vec<ValFixup, A>,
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
                Some(m) => m[super::to_idx(b)],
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
    copy_remapped_impl(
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
    )
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::TestHeap;

    use super::*;
    use crate::{
        builder::{Builder, Full, Param, Variadic},
        eval::{self, Outcome, Trap, Val},
        func::{BlockKind, Conv},
    };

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
        let input = b.finish_checked().expect("valid branch");
        let view = input.view();
        let mut out = view.to_func_in(TestHeap);
        let start = out.extra.len();
        let mut sites = Vec::new_in(TestHeap);
        copy_remapped_impl::<_, core::convert::Infallible>(
            &view, view.terminator(entry), &mut out,
            |v, _, _| Ok(v),
            |block, extra, pos| {
                sites.push((block, extra, pos));
                Ok(NONE)
            },
            EdgeEdit::Keep,
        ).expect("copy branch");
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
        let c_neg2 = b.iconst(Ty::I64, u128::from((-2_i64).cast_unsigned()));
        let c_wide = b.iconst(Ty::I64, 1u128 << 32);
        let _d1 = b.binary(Op::Udiv, Flags::EXACT | Flags::NONZERO, x, c1);
        let _d2 = b.binary(Op::Udiv, Flags::NONE, x, c_wide);
        let _d3 = b.binary(Op::Urem, Flags::NONE, x, c8);
        let _d4 = b.binary(Op::Sdiv, Flags::NONE, x, c1);
        let _d5 = b.binary(Op::Sdiv, Flags::NONE, x, c_neg2);
        let _d6 = b.binary(Op::Srem, Flags::NONE, x, c4);
        b.ret(&[x]);
        let func = b.finish_checked().unwrap();

        let cleaned = dead(func.view(), alloc).unwrap();
        let v = cleaned.view();
        for i in 0..v.len() {
            assert!(
                !matches!(v.op(i), Op::Udiv | Op::Urem | Op::Sdiv | Op::Srem),
                "expected all dead trap-free div/rem removed, found {:?} at {i}",
                v.op(i)
            );
        }
        match eval::run_in(v, &[Val::Int(42), Val::Int(0)], 10_000, alloc).unwrap() {
            Outcome::Returned(vals) => assert_eq!(vals.as_slice(), &[Val::Int(42)]),
            other => panic!("expected Returned([42]), got {other:?}"),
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
            let f = b.finish_checked().unwrap();

            let out = dead(f.view(), alloc).unwrap();
            let count = (0..out.view().len()).filter(|&i| out.view().op(i) == op).count();
            assert_eq!(count, 1, "expected potentially-trapping dead {op:?} (rhs={rhs_const:?}) preserved");

            let args = [Val::Int(u128::from(test_x)), Val::Int(u128::from(test_y))];
            let before = eval::run_in(f.view(), &args, 10_000, alloc).unwrap();
            let after = eval::run_in(out.view(), &args, 10_000, alloc).unwrap();
            assert_eq!(before, after);
            if let Some(trap) = expect_trap {
                assert_eq!(after, Outcome::<TestHeap>::Trapped(trap));
            }
        };

        let neg1_u64 = u128::from(u64::MAX);
        let smin_u64 = i64::MIN.cast_unsigned();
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
        let fi1 = bi1.finish_checked().unwrap();
        let out_i1 = dead(fi1.view(), alloc).unwrap();
        let udiv_cnt = (0..out_i1.view().len()).filter(|&i| out_i1.view().op(i) == Op::Udiv).count();
        let sdiv_cnt = (0..out_i1.view().len()).filter(|&i| out_i1.view().op(i) == Op::Sdiv).count();
        assert_eq!(udiv_cnt, 0, "expected dead `udiv i1 x, 1` removed");
        assert_eq!(sdiv_cnt, 1, "expected dead `sdiv i1 x, 1` (signed -1) preserved");
    }
}
