//! Elide fresh heap copies whose only observations are reads and null tests.
//! Index all uses (including edge arguments) once, then prove source stability
//! over the intersection of paths from the copy and paths to its reads.

use core::alloc::Allocator;

use blaze_own::Vec;

use super::{
    SimplifyError, alias::provably_noalias_bases,
    dce::{self, Edit, Item, NONE, constant_of, filled},
    to_idx, to_u32,
};
use crate::{
    Block, Flags, Func, IntCond, Op, Ty, View,
    cfg::{CfgAnalysis, build_csr},
    func::{ParamFactsRec, ParamKind},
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
        constant_of(view, view.data[i])
    } else {
        None
    }
}

fn zero_arm(view: &View<'_>, term: usize, ordinal: u32, size: u32) -> bool {
    if view.op(term) != Op::Br {
        return false;
    }
    let test = view.operands(term).value().index();
    if view.op(test) != Op::Icmp {
        return false;
    }
    let mut o = view.operands(test);
    let (cond, a, b) = (o.int_cond(), o.value().0, o.value().0);
    matches!((cond, ordinal), (IntCond::Eq, 0) | (IntCond::Ne, 1))
        && ((a == size && constant_of(view, b) == Some(0))
            || (b == size && constant_of(view, a) == Some(0)))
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
fn origins<A: Allocator + Copy>(
    view: &View<'_>,
    cfg: &CfgAnalysis<A>,
    incoming: &dce::Incoming<A>,
    classify: &impl Fn(u32, usize) -> HeapFwdCallRole,
    alloc: A,
) -> Vec<u32, A> {
    let mut root = filled(view.len(), NONE, &alloc);
    for &b in &cfg.rpo {
        let block = view.block(Block(b));
        for i in block.clone() {
            if Ty(view.tys[i]) != Ty::PTR {
                continue;
            }
            let op = view.op(i);
            if op == Op::Call {
                if let HeapFwdCallRole::Alloc { size_arg } = call(view, i, classify).0 {
                    let mut o = view.operands(i);
                    let _ = o.reference();
                    let sig = view.sig(o.sig());
                    if sig.rets.len() == 1 && size_arg < sig.params.len() {
                        root[i] = to_u32(i);
                    }
                }
            } else if op == Op::Freeze {
                root[i] = root[to_idx(view.data[i])];
            } else if op == Op::PtrAdd {
                let mut o = view.operands(i);
                let base = o.value().index();
                if constant_of(view, o.value().0) == Some(0) {
                    root[i] = root[base];
                }
            } else if op == Op::Param && incoming.targets_only[to_idx(b)] {
                let mut shared = NONE;
                for &at in incoming.edges_into(to_idx(b)) {
                    let v = view.extra[to_idx(at) + (i - block.start)];
                    if pointer_constant(view, v).is_some_and(|c| c != 0) {
                        continue;
                    }
                    let r = root[to_idx(v)];
                    if r == NONE || (shared != NONE && shared != r) {
                        shared = NONE;
                        break;
                    }
                    shared = r;
                }
                root[i] = shared;
            }
        }
    }
    root
}

fn clobbers(
    view: &View<'_>,
    i: usize,
    src: u32,
    classify: &impl Fn(u32, usize) -> HeapFwdCallRole,
) -> bool {
    let op = view.op(i);
    if op == Op::Call {
        return !matches!(call(view, i, classify).0,
            HeapFwdCallRole::ReadOnlyMemCmp { .. } | HeapFwdCallRole::ReadOnlyCall
            | HeapFwdCallRole::NoAllocShim);
    }
    if matches!(op, Op::Store | Op::Memcpy | Op::Memmove | Op::Memset) {
        let mut o = view.operands(i);
        if op == Op::Store {
            let _ = o.value();
        }
        return view.flags(i).contains(Flags::VOLATILE)
            || !provably_noalias_bases(view, src, o.value().0);
    }
    if op == Op::Load {
        return view.flags(i).contains(Flags::VOLATILE);
    }
    op.may_clobber_memory()
}

struct Analysis<'a, A: Allocator> {
    view: View<'a>,
    cfg: CfgAnalysis<A>,
    owner: Vec<u32, A>,
    root: Vec<u32, A>,
}

impl<A: Allocator + Copy> Analysis<'_, A> {
    // A nonzero address is not in itself proof of an empty slice. Require
    // size == 0 on each constant arm, or on a branch dominating that arm.
    fn alternates(
        &self,
        classify: &impl Fn(u32, usize) -> HeapFwdCallRole,
        alloc: A,
    ) -> Vec<Alternate, A> {
        let view = &self.view;
        let mut alt = filled(view.len(), Alternate::None, &alloc);
        // A resume can replace the entry parameters (including size) after
        // the zero test, on a path that never passes through the copy.
        let may_suspend = view.ops.contains(&Op::Suspend.to_byte());
        // Check each argument once, even on a switch carrying many distinct
        // allocations. An unresolved join is an escape for its incoming roots.
        for bi in 0..view.blocks() {
            let b = to_u32(bi);
            let term = view.terminator(Block(b));
            dce::each(view, term, |item| {
                let Item::Edge(edge) = item else { return };
                let Some((start, n)) = edge.args else { return };
                let first = view.block(Block(edge.block)).start;
                for (k, &v) in view.extra[start..start + n].iter().enumerate() {
                    let p = self.root[first + k];
                    let from = self.root[to_idx(v)];
                    if from == p {
                        continue;
                    }
                    if from != NONE {
                        alt[to_idx(from)] = Alternate::Unproven;
                    }
                    if p == NONE || !self.cfg.is_reachable(b) {
                        continue;
                    }
                    let p = to_idx(p);
                    if may_suspend {
                        alt[p] = Alternate::Unproven;
                    }
                    if alt[p] == Alternate::Unproven {
                        continue;
                    }
                    let (HeapFwdCallRole::Alloc { size_arg }, args) = call(view, p, classify) else {
                        alt[p] = Alternate::Unproven;
                        continue;
                    };
                    let size = args[size_arg];
                    let mut empty = zero_arm(view, term, edge.ordinal, size);
                    let mut block = b;
                    while !empty && block != 0 && block != self.owner[to_idx(size)] {
                        if let &[pred] = self.cfg.preds(block) {
                            let succs = self.cfg.succs(pred);
                            if succs.len() == 2 {
                                let ordinal = u32::from(succs[0] != block);
                                empty = zero_arm(view, view.terminator(Block(pred)), ordinal, size);
                            }
                        }
                        block = self.cfg.idom(block);
                    }
                    alt[p] = if empty { Alternate::Empty } else { Alternate::Unproven };
                }
            });
        }
        alt
    }

    fn stable(
        &self,
        copy: usize,
        src: u32,
        reads: &[usize],
        classify: &impl Fn(u32, usize) -> HeapFwdCallRole,
        alloc: A,
    ) -> bool {
        let view = &self.view;
        let cb = self.owner[copy];
        let sb = self.owner[to_idx(src)];
        if reads.iter().any(|&r| self.owner[r] == cb && r <= copy) {
            return false;
        }
        // Every re-entry executes the copy before the local reads again.
        // Successors never extend this interval, even inside loops.
        if reads.iter().all(|&r| self.owner[r] == cb) {
            return (copy + 1..reads.iter().copied().max().unwrap_or(copy))
                .all(|i| !clobbers(view, i, src, classify));
        }
        let mut forward = filled(view.blocks(), false, &alloc);
        let mut work = Vec::from_slice_in(self.cfg.succs(cb), alloc);
        while let Some(b) = work.pop() {
            if !forward[to_idx(b)] {
                forward[to_idx(b)] = true;
                work.extend_from_slice(self.cfg.succs(b));
            }
        }
        let mut last = filled(view.blocks(), None, &alloc);
        for &r in reads {
            let b = self.owner[r];
            if b != cb && !forward[to_idx(b)] {
                return false;
            }
            last[to_idx(b)] = Some(last[to_idx(b)].unwrap_or(r).max(r));
            work.push(b);
        }
        // Walk backwards only through blocks also reachable from the copy.
        // A successor leading to any read extends the interval to the terminator.
        let mut backward = filled(view.blocks(), false, &alloc);
        while let Some(b) = work.pop() {
            if backward[to_idx(b)] || (b != cb && !forward[to_idx(b)]) {
                continue;
            }
            backward[to_idx(b)] = true;
            work.extend_from_slice(self.cfg.preds(b));
        }
        let root = self.root[view.operands(copy).value().index()];
        if forward[to_idx(sb)] && backward[to_idx(sb)] && self.root.iter().enumerate().any(|(i, &r)| {
            r == root && view.op(i) == Op::Param && self.cfg.dominates(self.owner[i], sb)
        }) {
            return false;
        }
        for &b in &self.cfg.rpo {
            if !backward[to_idx(b)] {
                continue;
            }
            let block = view.block(Block(b));
            let start = if b == cb && !forward[to_idx(cb)] { copy + 1 } else { block.start };
            let end = if self.cfg.succs(b).iter().any(|&s| backward[to_idx(s)]) {
                block.end
            } else {
                last[to_idx(b)].unwrap_or(block.end)
            };
            if (start..end).any(|i| i != copy && clobbers(view, i, src, classify)) {
                return false;
            }
        }
        true
    }

    fn source(
        &self,
        p: usize,
        alternate: Alternate,
        users: &[usize],
        classify: &impl Fn(u32, usize) -> HeapFwdCallRole,
        alloc: A,
    ) -> Option<u32> {
        if alternate == Alternate::Unproven {
            return None;
        }
        let view = &self.view;
        let (HeapFwdCallRole::Alloc { size_arg }, layout) = call(view, p, classify) else {
            return None;
        };
        let size = *layout.get(size_arg)?;
        // Distinct uses of an unfrozen uninit need not agree on the length.
        if view.op(to_idx(size)) == Op::Uninit {
            return None;
        }
        let member = |v: u32| self.root[to_idx(v)] == to_u32(p);
        let mut copy = None;
        let mut reads = Vec::new_in(alloc);
        for &i in users {
            let op = view.op(i);
            let mut o = view.operands(i);
            if op == Op::Memcpy {
                let (dst, src, n) = (o.value().0, o.value().0, o.value().0);
                if copy.is_some() || !member(dst) || member(src) || n != size
                    || Ty(view.tys[to_idx(src)]) != Ty::PTR || view.flags(i).contains(Flags::VOLATILE)
                {
                    return None;
                }
                copy = Some((i, src));
            } else if op == Op::Load {
                if alternate == Alternate::Empty || !member(o.value().0)
                    || o.offset() < 0 || view.flags(i).contains(Flags::VOLATILE)
                {
                    return None;
                }
                reads.push(i);
            } else if op == Op::Memcmp {
                let _ = (o.value(), o.value());
                if alternate == Alternate::Empty && o.value().0 != size {
                    return None;
                }
                reads.push(i);
            } else if op == Op::Call {
                let (role, args) = call(view, i, classify);
                match role {
                    HeapFwdCallRole::ReadOnlyMemCmp { lhs_arg, rhs_arg, len_arg } => {
                        if args.len() != 3 || lhs_arg >= 3 || rhs_arg >= 3
                            || lhs_arg == rhs_arg || len_arg == lhs_arg || len_arg == rhs_arg
                            || member(*args.get(len_arg)?) || !(member(*args.get(lhs_arg)?) || member(*args.get(rhs_arg)?))
                            || (alternate == Alternate::Empty && args[len_arg] != size)
                        {
                            return None;
                        }
                        let _ = o.reference();
                        let sig = view.sig(o.sig());
                        // Replacing the copy can also invalidate noalias on
                        // the *other* argument if it points into the source.
                        if sig.params.iter().zip(args).any(|(param, &v)| {
                            (member(v) && param.facts != 0)
                                || view.facts(param).is_some_and(|f| f.bits & ParamFactsRec::NOALIAS != 0)
                        }) {
                            return None;
                        }
                        reads.push(i);
                    }
                    HeapFwdCallRole::Dealloc { ptr_arg } => {
                        if !Ty(view.tys[i]).is_none() || !member(*args.get(ptr_arg)?)
                            || args.iter().enumerate().any(|(k, &v)| k != ptr_arg && member(v))
                            || !matches!((layout.len(), args.len()), (1, 1) | (2, 3))
                        {
                            return None;
                        }
                        // A nonzero constant on the empty path could name a
                        // different allocation. Only erase a free guarded by
                        // the nonempty arm of a size test in this case.
                        if alternate == Alternate::Empty {
                            let b = self.owner[i];
                            let &[pred] = self.cfg.preds(b) else { return None };
                            let succs = self.cfg.succs(pred);
                            if succs.len() != 2 || !zero_arm(
                                view, view.terminator(Block(pred)), u32::from(succs[0] == b), size,
                            ) {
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
        // Invoke and asm-branch results are only available on their normal
        // edge. Dominance of the terminator's block alone cannot prove that.
        if view.op(to_idx(src)).is_terminator() || view.op(to_idx(src)) == Op::Uninit {
            return None;
        }
        let precedes = |def: usize, i: usize| {
            let (a, b) = (self.owner[def], self.owner[i]);
            if a == b { def < i } else { self.cfg.dominates(a, b) }
        };
        if !precedes(to_idx(src), p) || users.iter().any(|&i| !precedes(to_idx(src), i)) {
            return None;
        }
        // A zero-length bypass excuses lack of dominance only after a
        // join. Require the allocation path to copy before it can branch
        // or pass its pointer on, including to a second join.
        if alternate == Alternate::Empty {
            if self.owner[ci] != self.owner[p] {
                return None;
            }
        } else if reads.iter().any(|&r| !precedes(ci, r)) {
            return None;
        }
        self.stable(ci, src, &reads, classify, alloc).then_some(src)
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
    if !view.ops.contains(&Op::Memcpy.to_byte()) || !view.ops.contains(&Op::Call.to_byte()) {
        return Ok(HeapFwdOutput { func: view.to_func_in(alloc), stats });
    }
    let cfg = CfgAnalysis::build(&view, alloc);
    let block_kept = filled(view.blocks(), true, &alloc);
    let jump = filled(view.len(), NONE, &alloc);
    let incoming = dce::incoming(&view, &block_kept, &jump, &alloc);
    let root = origins(&view, &cfg, &incoming, &classify_call, alloc);
    if !cfg.dom_settled || root.iter().all(|&r| r == NONE) {
        return Ok(HeapFwdOutput { func: view.to_func_in(alloc), stats });
    }
    let analysis = Analysis { view, cfg, owner: dce::owners(&view, &alloc), root };
    let alternates = analysis.alternates(&classify_call, alloc);
    let n = view.len();
    let mut offsets = filled(n + 1, 0u32, &alloc);
    let mut users: Vec<usize, A> = Vec::new_in(alloc);
    build_csr::<usize, _>(&mut offsets, &mut users, |v, len| v.resize(len, 0usize), |emit| {
        for i in 0..n {
            dce::for_each_use(&view, i, |v| {
                let p = analysis.root[to_idx(v)];
                if p != NONE {
                    emit(to_idx(p), i);
                }
            });
        }
    });
    let mut source = filled(n, NONE, &alloc);
    let mut unique: Vec<usize, A> = Vec::new_in(alloc);
    for (p, &r) in analysis.root.iter().enumerate() {
        if r != to_u32(p) {
            continue;
        }
        unique.clear();
        unique.extend_from_slice(&users[to_idx(offsets[p])..to_idx(offsets[p + 1])]);
        unique.dedup();
        if let Some(src) = analysis.source(p, alternates[p], &unique, &classify_call, alloc) {
            source[p] = src;
            stats.clones_forwarded += 1;
        }
    }
    if stats.clones_forwarded == 0 {
        return Ok(HeapFwdOutput { func: view.to_func_in(alloc), stats });
    }

    // DCE numbers the kept instructions before rewriting. Dropping a joined
    // parameter drops the corresponding argument on every incoming edge.
    let mut edit = Edit {
        block_kept,
        inst_kept: filled(n, true, &alloc),
        stands: Vec::from_iter_in(0..to_u32(n), alloc),
        constant: filled(n, None, &alloc),
        jump,
        devirt: filled(n, NONE, &alloc),
        merge_next: Vec::new_in(alloc),
        fma_fuse: Vec::new_in(alloc),
        flags_and: filled(n, u8::MAX, &alloc),
    };
    let mut attrs = Vec::from_slice_in(view.attrs, alloc);
    for (i, &r) in analysis.root.iter().enumerate() {
        if r == NONE || source[to_idx(r)] == NONE {
            continue;
        }
        edit.inst_kept[i] = false;
        edit.stands[i] = source[to_idx(r)];
        if to_u32(i) != r {
            continue;
        }
        if i > view.block(Block(analysis.owner[i])).start && view.op(i - 1) == Op::Call
            && Ty(view.tys[i - 1]).is_none()
            && matches!(call(&view, i - 1, &classify_call), (HeapFwdCallRole::NoAllocShim, []))
        {
            edit.inst_kept[i - 1] = false;
        }
        for &u in &users[to_idx(offsets[i])..to_idx(offsets[i + 1])] {
            let op = view.op(u);
            if op == Op::Memcpy || (op == Op::Call && matches!(
                call(&view, u, &classify_call).0, HeapFwdCallRole::Dealloc { .. }
            )) {
                edit.inst_kept[u] = false;
            } else if op == Op::Icmp {
                edit.constant[u] = Some(u128::from(view.operands(u).int_cond() == IntCond::Ne));
            } else if matches!(op, Op::Load | Op::Memcmp) {
                edit.flags_and[u] = 0;
                attrs[u] = 0;
            }
        }
    }
    // rebuild runs verify_in on the final columns, including rewritten edges.
    let func = dce::rebuild(View { attrs: &attrs, ..view }, &edit, alloc)?;
    Ok(HeapFwdOutput { func, stats })
}
