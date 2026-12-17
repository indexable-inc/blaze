//! Elide fresh heap copies whose only observations are reads and null tests.
//! Index all uses (including edge arguments) once, then prove source stability
//! by walking backwards from reads to the most recent copy.

use core::alloc::Allocator;

use blaze_own::{Alloc, Erased, cap};
use crate::{GuardedVec, guard_vec};
use super::{scratch_filled, scratch_vec};

use super::{
    SimplifyError, alias::provably_noalias_bases,
    dce::{self, Edit, Item, NONE, constant_of},
    to_idx, to_u32,
};
use crate::{
    Block, Flags, Func, IntCond, Op, Ty, View,
    cfg::{CfgAnalysis, build_csr},
    func::{ParamFactsRec, ParamKind, RefId, SigId, SlotKind},
};

/// Trusted call effects. `Alloc` permits eliding a fresh allocation as a
/// successful, non-null allocation, including folding its failure checks.
/// Classifiers must leave calls with observable failure as `ClobberingCall`.
/// Read-only calls neither capture the copy nor free, synchronize or mutate
/// memory. Only byte comparisons may actually receive the copy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeapFwdCallRole {
    Alloc { size_arg: usize },
    Dealloc { ptr_arg: usize },
    ReadOnlyMemCmp { lhs_arg: usize, rhs_arg: usize, len_arg: usize },
    NoAllocShim,
    ReadOnlyCall,
    ClobberingCall,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HeapFwdStats {
    pub clones_forwarded: u32,
}

#[derive(Debug)]
pub struct HeapFwdOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: HeapFwdStats,
}

fn call<'a>(
    view: &View<'a>,
    i: usize,
    classify: &impl Fn(u32, usize) -> HeapFwdCallRole,
) -> (HeapFwdCallRole, &'a [u32]) {
    let mut o = view.operands(i);
    let callee = o.reference().0;
    let sig = view.sig(o.sig());
    let args = o.values().0;
    if sig.bits != 0 || sig.params.iter().chain(sig.rets).any(|p| p.kind != ParamKind::Value.to_byte()) {
        return (HeapFwdCallRole::ClobberingCall, args);
    }
    (classify(callee, args.len()), args)
}

fn pointer_constant(view: &View<'_>, v: u32) -> Option<u128> {
    let i = to_idx(v);
    if view.op(i) == Op::Null {
        Some(0)
    } else if view.op(i) == Op::FromExposed {
        constant_of(view, *view.data.get(i)?)
    } else {
        None
    }
}

fn zero_arm(view: &View<'_>, term: usize, ordinal: u32) -> Option<u32> {
    if view.op(term) != Op::Br {
        return None;
    }
    let test = view.operands(term).value().index();
    if view.op(test) != Op::Icmp {
        return None;
    }
    let mut o = view.operands(test);
    let (cond, a, b) = (o.int_cond(), o.value().0, o.value().0);
    if !matches!((cond, ordinal), (IntCond::Eq, 0) | (IntCond::Ne, 1)) {
        return None;
    }
    if constant_of(view, b) == Some(0) {
        Some(a)
    } else if constant_of(view, a) == Some(0) {
        Some(b)
    } else {
        None
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Alternate {
    None,
    Empty,
    Unproven,
}

// Each pointer can belong to only one allocation. In RPO, an unresolved
// incoming pointer (including a cyclic dependency) prevents the join. The
// subsequent use walk rejects every edge into such an unresolved parameter.
fn origins<'s, A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &CfgAnalysis<A>,
    incoming: &dce::Incoming<'_>,
    classify: &impl Fn(u32, usize) -> HeapFwdCallRole,
    scratch: Alloc<'s>,
) -> Option<GuardedVec<'s, u32>> {
    let mut root = scratch_filled(view.len(), NONE, scratch);
    for &b in &cfg.rpo {
        let block = view.block(Block(b));
        for i in block.clone() {
            if Ty(*view.tys.get(i)?) != Ty::PTR {
                continue;
            }
            let op = view.op(i);
            if op == Op::Call {
                if let HeapFwdCallRole::Alloc { size_arg } = call(view, i, classify).0 {
                    let mut o = view.operands(i);
                    o.reference();
                    let sig = view.sig(o.sig());
                    if sig.rets.len() == 1 && size_arg < sig.params.len() {
                        *root.get_mut(i)? = to_u32(i);
                    }
                }
            } else if op == Op::Freeze {
                *root.get_mut(i)? = *root.get(to_idx(*view.data.get(i)?))?;
            } else if op == Op::PtrAdd {
                let mut o = view.operands(i);
                let base = o.value().index();
                if constant_of(view, o.value().0) == Some(0) {
                    *root.get_mut(i)? = *root.get(base)?;
                }
            } else if op == Op::Param && *incoming.targets_only.get(to_idx(b))? {
                let mut shared = NONE;
                for &at in incoming.edges_into(to_idx(b)) {
                    let v = *view.extra.get(to_idx(at).checked_add(i - block.start)?)?;
                    if pointer_constant(view, v).is_some_and(|c| c != 0) {
                        continue;
                    }
                    let r = *root.get(to_idx(v))?;
                    if r == NONE || (shared != NONE && shared != r) {
                        shared = NONE;
                        break;
                    }
                    shared = r;
                }
                *root.get_mut(i)? = shared;
            }
        }
    }
    Some(root)
}

// Prefix offsets also index partial blocks. Each interval contains just
// the destinations requiring alias checks, or NONE for a hard barrier.
struct Clobbers<'s> {
    offsets: GuardedVec<'s, u32>,
    writes: GuardedVec<'s, u32>,
}

impl<'s> Clobbers<'s> {
    fn build(
        view: &View<'_>,
        classify: &impl Fn(u32, usize) -> HeapFwdCallRole,
        scratch: Alloc<'s>,
    ) -> Option<Self> {
        let len = view.len().checked_add(1)?;
        core::alloc::Layout::array::<u32>(len).ok()?;
        let mut offsets = scratch_vec(len, scratch);
        let mut writes = scratch_vec(0, scratch);
        for i in 0..view.len() {
            with alloc = scratch { offsets.push(to_u32(writes.len())) };
            let op = view.op(i);
            if op == Op::Call {
                if !matches!(call(view, i, classify).0,
                    HeapFwdCallRole::ReadOnlyMemCmp { .. } | HeapFwdCallRole::ReadOnlyCall
                    | HeapFwdCallRole::NoAllocShim)
                {
                    with alloc = scratch { writes.push(NONE) };
                }
            } else if matches!(op, Op::Store | Op::Memcpy | Op::Memmove | Op::Memset) {
                let mut o = view.operands(i);
                if op == Op::Store {
                    o.value();
                }
                with alloc = scratch { writes.push(if view.flags(i).contains(Flags::VOLATILE) { NONE } else { o.value().0 }) };
            } else if (op == Op::Load && view.flags(i).contains(Flags::VOLATILE))
                || (op != Op::Load && op.may_clobber_memory())
            {
                with alloc = scratch { writes.push(NONE) };
            }
        }
        with alloc = scratch { offsets.push(to_u32(writes.len())) };
        Some(Self { offsets, writes })
    }
}

struct Scratch<'s> {
    reads: GuardedVec<'s, usize>,
    pending: GuardedVec<'s, (u32, usize)>,
    // The copy instruction is a unique generation. A later visit through
    // a successor may extend the checked prefix to the terminator.
    checked: GuardedVec<'s, (usize, usize)>,
    budget: usize,
}

// Kosaraju's second pass. Component ranks increase along all inter-component
// edges, so an empty bypass upstream of the copy need never be searched.
fn components<'s, A: Allocator + Copy>(cfg: &CfgAnalysis<A>, scratch: Alloc<'s>) -> Option<GuardedVec<'s, u32>> {
    let mut rank = scratch_filled(cfg.blocks, NONE, scratch);
    let mut work = scratch_vec(0, scratch);
    for &b in &cfg.rpo {
        if *rank.get(to_idx(b))? != NONE {
            continue;
        }
        let r = cfg.rpo_num(b);
        *rank.get_mut(to_idx(b))? = r;
        with alloc = scratch { work.push(b) };
        while let Some(v) = work.pop() {
            for &pred in cfg.preds(v) {
                if *rank.get(to_idx(pred))? == NONE {
                    *rank.get_mut(to_idx(pred))? = r;
                    with alloc = scratch { work.push(pred) };
                }
            }
        }
    }
    Some(rank)
}

struct Analysis<'a, 's, A: Allocator> {
    view: View<'a>,
    cfg: CfgAnalysis<A>,
    owner: GuardedVec<'s, u32>,
    root: GuardedVec<'s, u32>,
    clobbers: Clobbers<'s>,
    component: GuardedVec<'s, u32>,
}

impl<A: Allocator + Copy> Analysis<'_, '_, A> {
    // A nonzero address is not in itself proof of an empty slice. Require
    // size == 0 on each constant arm, or on a branch dominating that arm.
    fn alternates<'s>(
        &self,
        classify: &impl Fn(u32, usize) -> HeapFwdCallRole,
        scratch: Alloc<'s>,
    ) -> Option<GuardedVec<'s, Alternate>> {
        let view = &self.view;
        let mut alt = scratch_filled(view.len(), Alternate::None, scratch);
        // Check each argument once, even on a switch carrying many distinct
        // allocations. An unresolved join is an escape for its incoming roots.
        // Scope each zero fact to the subtree reached solely through that
        // branch. Nested proofs of the same fact are counted independently.
        let mut zeros = scratch_filled(view.len(), 0usize, scratch);
        let mut work = scratch_vec(0, scratch);
        for bi in 0..view.blocks() {
            if bi == 0 || !self.cfg.is_reachable(to_u32(bi)) {
                with alloc = scratch { work.push((to_u32(bi), None)) };
            }
        }
        while let Some((b, leaving)) = work.pop() {
            if let Some(size) = leaving {
                let count = zeros.get_mut(to_idx(size))?;
                *count = count.checked_sub(1)?;
                continue;
            }
            if b != 0 {
                if let &[pred] = self.cfg.preds(b) {
                    let succs = self.cfg.succs(pred);
                    if succs.len() == 2 {
                        let ordinal = u32::from(*succs.first()? != b);
                        if let Some(size) = zero_arm(view, view.terminator(Block(pred)), ordinal) {
                            *zeros.get_mut(to_idx(size))? += 1;
                            with alloc = scratch { work.push((b, Some(size))) };
                        }
                    }
                }
            }
            for &child in self.cfg.dom_children(b) {
                with alloc = scratch { work.push((child, None)) };
            }
            let term = view.terminator(Block(b));
            let mut complete = true;
            dce::each(view, term, |item| {
                let Item::Edge(edge) = item else { return };
                let Some((start, n)) = edge.args else { return };
                let first = view.block(Block(edge.block)).start;
                let Some(inputs) = view.extra.get(start..start.saturating_add(n)) else {
                    complete = false;
                    return;
                };
                for (k, &v) in inputs.iter().enumerate() {
                    let (Some(&p), Some(&from)) = (
                        self.root.get(first.saturating_add(k)), self.root.get(to_idx(v)),
                    ) else {
                        complete = false;
                        return;
                    };
                    if from == p {
                        continue;
                    }
                    if from != NONE {
                        let Some(slot) = alt.get_mut(to_idx(from)) else { complete = false; return };
                        *slot = Alternate::Unproven;
                    }
                    if p == NONE || !self.cfg.is_reachable(b) {
                        continue;
                    }
                    let p = to_idx(p);
                    let Some(slot) = alt.get_mut(p) else { complete = false; return };
                    if *slot == Alternate::Unproven {
                        continue;
                    }
                    let (HeapFwdCallRole::Alloc { size_arg }, args) = call(view, p, classify) else {
                        *slot = Alternate::Unproven;
                        continue;
                    };
                    let Some(&size) = args.get(size_arg) else { complete = false; return };
                    let Some(&count) = zeros.get(to_idx(size)) else { complete = false; return };
                    let empty = count != 0
                        || zero_arm(view, term, edge.ordinal) == Some(size);
                    *slot = if empty { Alternate::Empty } else { Alternate::Unproven };
                }
            });
            if !complete { return None; }
        }
        Some(alt)
    }

    fn stable(&self, copy: usize, src: u32, scratch: &mut Scratch<'_>) -> Option<()> using alloc: Alloc<'_> {
        let cb = *self.owner.get(copy)?;
        let sb = *self.owner.get(to_idx(src))?;
        scratch.pending.clear();
        for &r in scratch.reads.iter() {
            let b = *self.owner.get(r)?;
            if (b == cb && r <= copy) || !self.cfg.is_reachable(b)
                || *self.component.get(to_idx(b))? < *self.component.get(to_idx(cb))?
            {
                return None;
            }
            scratch.pending.push((b, r));
        }

        // Reverse from reads only. Re-entering the copy block refreshes
        // the clone, so no predecessor of that block extends the interval.
        // If it also defines src, the allocation must be in that block:
        // src precedes allocation, which precedes copy in origins' RPO.
        // A parameter dominating the block is visited before allocation
        // and cannot have resolved to it, ruling out a carried old clone.
        while let Some((b, end)) = scratch.pending.pop() {
            let bi = to_idx(b);
            if *self.component.get(bi)? < *self.component.get(to_idx(cb))? {
                continue;
            }
            if b == sb && b != cb {
                // A loop can rebind the source before the read.
                return None;
            }
            let slot = scratch.checked.get_mut(bi)?;
            let (generation, checked) = *slot;
            let first = generation != copy;
            let start = if !first {
                checked
            } else if b == cb {
                copy + 1
            } else {
                self.view.block(Block(b)).start
            };
            if !first && end <= start {
                continue;
            }
            *slot = (copy, end);
            let offsets = &self.clobbers.offsets;
            let writes = self.clobbers.writes.get(to_idx(*offsets.get(start)?)..to_idx(*offsets.get(end)?))?;
            // Bound overlapping searches across the whole function. An
            // incomplete proof leaves this allocation and its uses intact.
            for &dst in writes {
                if scratch.budget == 0 || dst == NONE || !provably_noalias_bases(&self.view, src, dst) {
                    return None;
                }
                scratch.budget -= 1;
            }
            if first && b != cb {
                let preds = self.cfg.preds(b);
                let Some(left) = scratch.budget.checked_sub(preds.len()) else {
                    return None;
                };
                scratch.budget = left;
                for &pred in preds {
                    scratch.pending.push((pred, self.view.block(Block(pred)).end));
                }
            }
        }
        Some(())
    }

    fn source(
        &self,
        p: usize,
        alternate: Alternate,
        users: &[usize],
        classify: &impl Fn(u32, usize) -> HeapFwdCallRole,
        scratch: &mut Scratch<'_>,
    ) -> Option<u32> using alloc: Alloc<'_> {
        if alternate == Alternate::Unproven {
            return None;
        }
        let view = &self.view;
        let (HeapFwdCallRole::Alloc { size_arg }, layout) = call(view, p, classify) else {
            return None;
        };
        let size = *layout.get(size_arg)?;
        // Removing the copy removes its read of the entire source. Bound
        // that read even when the clone is unused or only partly observed.
        let entry_facts = |v: u32| {
            let i = to_idx(v);
            if *self.owner.get(i)? != 0 || view.op(i) != Op::Param {
                return None;
            }
            view.sig(SigId(view.head.sig)).params.get(i).and_then(|p| view.facts(p))
        };
        let (min_size, max_size) = if let Some(n) = constant_of(view, size) {
            (n, n)
        } else {
            let facts = entry_facts(size)?;
            let range = view.range(facts.range)?;
            if range.start > range.end || facts.bits & ParamFactsRec::NOUNDEF == 0 {
                return None;
            }
            (range.start, range.end)
        };
        let covered = |len| len == size || constant_of(view, len).is_some_and(|n| n <= min_size);
        let member = |v: u32| self.root.get(to_idx(v)) == Some(&to_u32(p));
        let mut copy = None;
        scratch.reads.clear();
        let mut external_compare = false;
        for &i in users {
            let op = view.op(i);
            let mut o = view.operands(i);
            if op == Op::Memcpy {
                let (dst, src, n) = (o.value().0, o.value().0, o.value().0);
                if copy.is_some() || !member(dst) || member(src) || n != size
                    || Ty(*view.tys.get(to_idx(src))?) != Ty::PTR || view.flags(i).contains(Flags::VOLATILE)
                {
                    return None;
                }
                copy = Some((i, src));
            } else if op == Op::Load {
                let addr = o.value().0;
                let offset = u128::try_from(o.offset()).ok()?;
                // Scalable vectors have no fixed byte extent.
                let width = super::memssa::access_bytes(Ty(*view.tys.get(i)?), view.head.ptr_bits)?;
                if alternate == Alternate::Empty || !member(addr)
                    || offset + u128::try_from(width).ok()? > min_size || view.flags(i).contains(Flags::VOLATILE)
                {
                    return None;
                }
                scratch.reads.push(i);
            } else if op == Op::Memcmp {
                o.value();
                o.value();
                let len = o.value().0;
                if !covered(len) || (alternate == Alternate::Empty && len != size) {
                    return None;
                }
                scratch.reads.push(i);
            } else if op == Op::Call {
                let (role, args) = call(view, i, classify);
                match role {
                    HeapFwdCallRole::ReadOnlyMemCmp { lhs_arg, rhs_arg, len_arg } => {
                        if args.len() != 3 || lhs_arg >= 3 || rhs_arg >= 3
                            || lhs_arg == rhs_arg || len_arg == lhs_arg || len_arg == rhs_arg
                            || member(*args.get(len_arg)?) || !(member(*args.get(lhs_arg)?) || member(*args.get(rhs_arg)?))
                            || !covered(*args.get(len_arg)?)
                            || (alternate == Alternate::Empty && *args.get(len_arg)? != size)
                        {
                            return None;
                        }
                        o.reference();
                        let sig = view.sig(o.sig());
                        // Replacing the copy can also invalidate noalias on
                        // the *other* argument if it points into the source.
                        if sig.params.iter().zip(args).any(|(param, &v)| {
                            (member(v) && param.facts != 0)
                                || view.facts(param).is_some_and(|f| f.bits & ParamFactsRec::NOALIAS != 0)
                        }) {
                            return None;
                        }
                        external_compare = true;
                        scratch.reads.push(i);
                    }
                    HeapFwdCallRole::Dealloc { ptr_arg } => {
                        if !Ty(*view.tys.get(i)?).is_none() || !member(*args.get(ptr_arg)?)
                            || args.iter().enumerate().any(|(k, &v)| k != ptr_arg && member(v))
                            || !matches!((layout.len(), args.len()), (1, 1) | (2, 3))
                        {
                            return None;
                        }
                        // A nonzero constant on the empty path could name a
                        // different allocation. Only erase a free guarded by
                        // the nonempty arm of a size test in this case.
                        if alternate == Alternate::Empty {
                            let b = *self.owner.get(i)?;
                            let &[pred] = self.cfg.preds(b) else { return None };
                            let succs = self.cfg.succs(pred);
                            if succs.len() != 2 || zero_arm(
                                view, view.terminator(Block(pred)), u32::from(*succs.first()? == b),
                            ) != Some(size) {
                                return None;
                            }
                        }
                    }
                    HeapFwdCallRole::Alloc { .. } | HeapFwdCallRole::ReadOnlyCall
                    | HeapFwdCallRole::NoAllocShim | HeapFwdCallRole::ClobberingCall => return None,
                }
            } else if op == Op::Icmp {
                let (cond, a, b) = (o.int_cond(), o.value().0, o.value().0);
                if !matches!(cond, IntCond::Eq | IntCond::Ne)
                    || pointer_constant(view, if member(a) { b } else { a }) != Some(0)
                {
                    return None;
                }
            } else if !matches!(op, Op::Jump | Op::Br | Op::Switch)
                && !(matches!(op, Op::Freeze | Op::PtrAdd) && member(to_u32(i)))
            {
                return None;
            }
        }
        let (ci, src) = copy?;
        let len = u64::try_from(max_size).ok()?;
        let align = view.mem_attrs(ci).map_or(0, |m| m.src_align);
        let s = to_idx(src);
        let readable = if view.op(s) == Op::SlotAddr {
            let slot = view.slots.get(to_idx(*view.data.get(s)?))?;
            // Other workgroup lanes may change shared storage after the copy.
            matches!(SlotKind::from_byte(slot.kind), Some(SlotKind::Temp | SlotKind::Named | SlotKind::ArgSpill))
                && len <= u64::from(slot.size) && align <= slot.align
        } else if view.op(s) == Op::DataAddr {
            super::memssa::data_speculatively_loadable(view, RefId(*view.data.get(s)?), 0, len, align)
        } else {
            let facts = entry_facts(src)?;
            // Forwarding can turn one use of src into several independent uses.
            facts.bits & ParamFactsRec::NOUNDEF != 0 && len <= facts.deref && align <= facts.align
                && (facts.bits & ParamFactsRec::DEREF_OR_NULL == 0 || facts.bits & ParamFactsRec::NONNULL != 0)
        };
        if !readable {
            return None;
        }
        // libc requires valid pointers even for memcmp(..., 0). Only a
        // nonempty copy proves that the source was actually dereferenced.
        // An empty bypass does not execute the copy at all.
        if external_compare && (alternate == Alternate::Empty
            || !constant_of(view, size).is_some_and(|n| n != 0))
        {
            let i = to_idx(src);
            let nonnull = view.op(i) == Op::SlotAddr || (view.op(i) == Op::Param
                && *self.owner.get(i)? == 0
                && view.sig(SigId(view.head.sig)).params.get(i)
                    .and_then(|p| view.facts(p))
                    .is_some_and(|facts| facts.bits & ParamFactsRec::NONNULL != 0));
            if !nonnull {
                return None;
            }
        }
        // Invoke and asm-branch results are only available on their normal
        // edge. Dominance of the terminator's block alone cannot prove that.
        if view.op(to_idx(src)).is_terminator() || view.op(to_idx(src)) == Op::Uninit {
            return None;
        }
        let precedes = |def: usize, i: usize| {
            let (Some(&a), Some(&b)) = (self.owner.get(def), self.owner.get(i)) else { return false };
            if a == b { def < i } else { self.cfg.dominates(a, b) }
        };
        if !precedes(to_idx(src), p) || users.iter().any(|&i| !precedes(to_idx(src), i)) {
            return None;
        }
        // A zero-length bypass excuses lack of dominance only after a
        // join. Require the allocation path to copy before it can branch
        // or pass its pointer on, including to a second join.
        if alternate == Alternate::Empty {
            if *self.owner.get(ci)? != *self.owner.get(p)? {
                return None;
            }
        } else if scratch.reads.iter().any(|&r| !precedes(ci, r)) {
            return None;
        }
        self.stable(ci, src, scratch)?;
        Some(src)
    }
}

/// Forward read-only clones in a verified function. The classifier receives
/// the reference index and actual argument count of each direct call.
pub fn forward_readonly_heap_clones<A: Allocator + Copy>(
    view: View<'_>,
    classify_call: impl Fn(u32, usize) -> HeapFwdCallRole,
    alloc: A,
) -> Result<HeapFwdOutput<A>, SimplifyError> {
    let mut stats = HeapFwdStats::default();
    // A resume can replace entry parameters between the allocation and
    // copy, or on a bypass path after the zero test.
    if !view.ops.contains(&Op::Memcpy.to_byte()) || !view.ops.contains(&Op::Call.to_byte())
        || view.ops.contains(&Op::Suspend.to_byte())
    {
        return Ok(HeapFwdOutput { func: view.to_func_in(alloc), stats });
    }
    let arena = Erased::new(alloc);
    let grant = arena.handle();
    let cfg = CfgAnalysis::build(&view, alloc);
    let block_kept = scratch_filled(view.blocks(), true, grant);
    let jump = scratch_filled(view.len(), NONE, grant);
    let incoming = dce::incoming(&view, &block_kept, &jump, grant)?;
    let invalid = || SimplifyError::Refused { inst: 0, what: "invalid heap forwarding table index" };
    let root = origins(&view, &cfg, &incoming, &classify_call, grant).ok_or_else(invalid)?;
    if !cfg.dom_settled || root.iter().all(|&r| r == NONE) {
        return Ok(HeapFwdOutput { func: view.to_func_in(alloc), stats });
    }
    let analysis = Analysis {
        view,
        component: components(&cfg, grant).ok_or_else(invalid)?,
        clobbers: Clobbers::build(&view, &classify_call, grant).ok_or_else(invalid)?,
        cfg,
        owner: dce::scratch_owners(&view, grant),
        root,
    };
    let alternates = analysis.alternates(&classify_call, grant).ok_or_else(invalid)?;
    let n = view.len();
    let mut offsets = scratch_filled(n.checked_add(1).ok_or_else(invalid)?, 0u32, grant);
    let mut users = scratch_vec(0, grant);
    let valid = core::cell::Cell::new(true);
    let complete = build_csr::<usize, _>(&mut offsets, &mut *users, |v, len| with alloc = grant { v.resize(len, 0usize) }, |emit| {
        for i in 0..n {
            dce::for_each_use(&view, i, |v| {
                let Some(&p) = analysis.root.get(to_idx(v)) else { valid.set(false); return };
                if p != NONE {
                    emit(to_idx(p), i);
                }
            });
        }
    });
    if !complete || !valid.get() {
        return Err(invalid());
    }
    let users_of = |i: usize| {
        let lo = *offsets.get(i).ok_or_else(invalid)?;
        let hi = *offsets.get(i + 1).ok_or_else(invalid)?;
        users.get(to_idx(lo)..to_idx(hi)).ok_or_else(invalid)
    };
    let mut scratch = Scratch {
        reads: scratch_vec(0, grant),
        pending: scratch_vec(0, grant),
        checked: scratch_filled(view.blocks(), (usize::MAX, 0usize), grant),
        budget: n.saturating_add(analysis.cfg.pred_data.len()).saturating_mul(8),
    };
    let mut source = scratch_filled(n, NONE, grant);
    let mut unique = scratch_vec(0, grant);
    for (p, &r) in analysis.root.iter().enumerate() {
        if r != to_u32(p) {
            continue;
        }
        unique.clear();
        let uses = users_of(p)?;
        with alloc = grant { unique.extend_from_slice(uses) };
        unique.dedup();
        let alternate = *alternates.get(p).ok_or_else(invalid)?;
        let candidate = with alloc = grant {
            analysis.source(p, alternate, &unique, &classify_call, &mut scratch)
        };
        if let Some(src) = candidate {
            *source.get_mut(p).ok_or_else(invalid)? = src;
            stats.clones_forwarded += 1;
        }
    }
    if stats.clones_forwarded == 0 {
        return Ok(HeapFwdOutput { func: view.to_func_in(alloc), stats });
    }

    // DCE numbers the kept instructions before rewriting. Dropping a joined
    // parameter drops the corresponding argument on every incoming edge.
    let mut stands = scratch_vec(n, grant);
    for value in 0..to_u32(n) {
        with alloc = grant { stands.push(value) };
    }
    let mut edit = Edit {
        block_kept,
        inst_kept: scratch_filled(n, true, grant),
        stands,
        constant: scratch_filled(n, None, grant),
        jump,
        devirt: scratch_filled(n, NONE, grant),
        merge_next: scratch_vec(0, grant),
        fma_fuse: scratch_vec(0, grant),
        flags_and: scratch_filled(n, u8::MAX, grant),
    };
    let mut attrs = guard_vec(with alloc = grant { cap::Vec::from_slice(view.attrs) }, grant);
    for (i, &r) in analysis.root.iter().enumerate() {
        if r == NONE || *source.get(to_idx(r)).ok_or_else(invalid)? == NONE {
            continue;
        }
        *edit.inst_kept.get_mut(i).ok_or_else(invalid)? = false;
        *edit.stands.get_mut(i).ok_or_else(invalid)? = *source.get(to_idx(r)).ok_or_else(invalid)?;
        if to_u32(i) != r {
            continue;
        }
        if i > view.block(Block(*analysis.owner.get(i).ok_or_else(invalid)?)).start && view.op(i - 1) == Op::Call
            && Ty(*view.tys.get(i - 1).ok_or_else(invalid)?).is_none()
            && matches!(call(&view, i - 1, &classify_call), (HeapFwdCallRole::NoAllocShim, []))
        {
            *edit.inst_kept.get_mut(i - 1).ok_or_else(invalid)? = false;
        }
        for &u in users_of(i)? {
            let op = view.op(u);
            if op == Op::Memcpy || (op == Op::Call && matches!(
                call(&view, u, &classify_call).0, HeapFwdCallRole::Dealloc { .. }
            )) {
                *edit.inst_kept.get_mut(u).ok_or_else(invalid)? = false;
            } else if op == Op::Icmp {
                *edit.constant.get_mut(u).ok_or_else(invalid)? = Some(u128::from(view.operands(u).int_cond() == IntCond::Ne));
            } else if matches!(op, Op::Load | Op::Memcmp) {
                *edit.flags_and.get_mut(u).ok_or_else(invalid)? = 0;
                *attrs.get_mut(u).ok_or_else(invalid)? = 0;
            }
        }
    }
    // rebuild runs verify_in on the final columns, including rewritten edges.
    let func = dce::rebuild(View { attrs: &attrs, ..view }, &edit, alloc)?;
    Ok(HeapFwdOutput { func, stats })
}
