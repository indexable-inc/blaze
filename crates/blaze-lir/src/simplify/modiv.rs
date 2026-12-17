//! Carry the unsigned remainder of a unit-step induction variable.
//!
//! On a stepping edge, i < n excludes wrap of i + 1. With 0 <= r < len,
//! r + 1 fits too and only equality with len can require a reduction.
//! A zero divisor must never cause a new trap on a speculative entry edge.

use core::alloc::Allocator;

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::{BrandedAlloc, LinearGuard};

use super::{
    scratch_filled, scratch_vec,
    SimplifyError,
    dce::{self, Edge, EdgeEdit, EmitVal, Item, NONE, ValFixup, constant_of},
    to_idx, to_u32,
    value_info::ValueInfo,
};
use crate::{
    GuardedVec, Block, Flags, Func, IntCond, Op, Ty, View,
    cfg::{CfgAnalysis, build_csr},
    verify_in,
};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ModIvStats {
    /// Number of original remainder instructions removed.
    pub rem_reduced: u32,
}

#[derive(Debug)]
pub struct ModIvOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: ModIvStats,
}

/// Facts for a taken arm, with the comparison normalized to its true side.
#[derive(Clone, Copy)]
enum Fact {
    Nonzero(u32),
    Below(u32, u32),
}

fn arm_fact(view: &View<'_>, term: usize, ordinal: u32) -> Option<Fact> {
    if view.op(term) != Op::Br {
        return None;
    }
    let cond = view.operands(term).value();
    if view.op(cond.index()) != Op::Icmp {
        return (ordinal == 0).then_some(Fact::Nonzero(cond.0));
    }
    let mut operands = view.operands(cond.index());
    let cc = operands.int_cond();
    let (a, b) = (operands.value().0, operands.value().0);
    let taken = if ordinal == 0 { cc } else { cc.invert() };
    match taken {
        IntCond::Ult => Some(Fact::Below(a, b)),
        IntCond::Ugt => Some(Fact::Below(b, a)),
        IntCond::Ne if constant_of(view, b) == Some(0) => Some(Fact::Nonzero(a)),
        IntCond::Ne if constant_of(view, a) == Some(0) => Some(Fact::Nonzero(b)),
        IntCond::Eq | IntCond::Ne | IntCond::Ule | IntCond::Uge
        | IntCond::Slt | IntCond::Sle | IntCond::Sgt | IntCond::Sge => None,
    }
}

/// Only a unique incoming arm gives a fact. CFG predecessors are deduplicated,
/// so also rule out a branch with two arms to the same destination.
fn facts<A: Allocator>(
    view: &View<'_>, cfg: &CfgAnalysis<A>, mut block: u32, stop: u32,
    proves: impl Fn(Fact) -> bool,
) -> bool {
    // Bound the optional proof search per use. Exhaustion keeps the original
    // remainder or requests a guarded seed, never assumes a nonzero divisor.
    for _ in 0..64 {
        if block == stop {
            break;
        }
        let parent = cfg.idom(block);
        if let [pred] = cfg.preds(block) {
            if let [first, _] = cfg.succs(*pred) {
                let ordinal = u32::from(*first != block);
                if arm_fact(view, view.terminator(Block(*pred)), ordinal).is_some_and(&proves) {
                    return true;
                }
            }
        }
        block = parent;
    }
    false
}

fn nonzero_in<A: Allocator>(
    view: &View<'_>, cfg: &CfgAnalysis<A>, info: &ValueInfo<'_>, block: u32, len: u32,
) -> bool {
    info.is_nonzero(Block(block), to_idx(len)) || facts(view, cfg, block, 0, |fact| {
        matches!(fact, Fact::Nonzero(v) | Fact::Below(_, v) if v == len)
    })
}

#[derive(Clone, Copy)]
enum Insert {
    Param,
    Entry { init: u32 },
    Step { rem: u32 },
}

#[derive(Clone, Copy)]
struct Insertion {
    before: usize,
    result: u32,
    len: u32,
    kind: Insert,
}

impl Insertion {
    fn emit<A: Allocator>(
        self, ty: Ty, map: &[u32], out: &mut Func<A>, fixups: &mut crate::GuardedVec<'_, ValFixup>,
    ) -> u32 {
        let len = EmitVal::resolve(map, self.len);
        let select = |out: &mut Func<A>, fixups: &mut crate::GuardedVec<'_, ValFixup>, cond, yes, no| {
            let start = to_u32(out.extra.len());
            out.extra.push(cond);
            out.extra.push(yes);
            dce::push_emit_val(out, no, fixups);
            dce::push_raw_inst(out, Op::Select, Flags::NONE, ty, start)
        };
        match self.kind {
            Insert::Param => dce::push_raw_inst(out, Op::Param, Flags::NONE, ty, 0),
            Insert::Entry { init } => {
                // A skipped loop need not consume either operand. Freeze before
                // speculation, sharing one divisor between the test and the use.
                let len = EmitVal::New(dce::push_unary_emit(out, Op::Freeze, ty, len, fixups));
                let init = EmitVal::resolve(map, init);
                let init = EmitVal::New(dce::push_unary_emit(out, Op::Freeze, ty, init, fixups));
                let zero = dce::push_iconst(out, ty, 0);
                let one = dce::push_iconst(out, ty, 1);
                let eq = dce::push_icmp_emit(out, IntCond::Eq, len, EmitVal::New(zero), fixups);
                let divisor = EmitVal::New(select(out, fixups, eq, one, len));
                dce::push_bin_emit(out, Op::Urem, Flags::NONE, ty, init, divisor, fixups)
            }
            Insert::Step { rem } => {
                // The step can also precede a branch that bypasses the use.
                let len = EmitVal::New(dce::push_unary_emit(out, Op::Freeze, ty, len, fixups));
                let one = dce::push_iconst(out, ty, 1);
                let zero = dce::push_iconst(out, ty, 0);
                let sum = EmitVal::New(dce::push_bin_emit(
                    out, Op::Add, Flags::NONE, ty, EmitVal::resolve(map, rem), EmitVal::New(one), fixups,
                ));
                let eq = dce::push_icmp_emit(out, IntCond::Eq, sum, len, fixups);
                select(out, fixups, eq, zero, sum)
            }
        }
    }
}

#[derive(Clone, Copy)]
struct Argument {
    term: usize,
    ordinal: u32,
    param: u32,
    value: u32,
}

/// Virtual value numbers after the input columns let the ordinary DCE
/// remapper fix up forward references in both original and inserted code.
struct Plan<'a> {
    insertions: GuardedVec<'a, Insertion>,
    args: GuardedVec<'a, Argument>,
    replacements: GuardedVec<'a, u32>,
}

impl Plan<'_> {
    fn insert(&mut self, before: usize, len: u32, kind: Insert) -> u32 {
        let result = to_u32(self.replacements.len() + self.insertions.len());
        self.insertions.push(Insertion { before, result, len, kind });
        result
    }

    fn rewrite<A: Allocator + Copy>(
        mut self,
        view: View<'_>,
        alloc: A,
        scratch: blaze_own::Alloc<'_>,
    ) -> Result<Func<A>, SimplifyError> {
        // A header containing only params and a terminator may also be a
        // preheader. Its new params must precede all entry computations.
        self.insertions.sort_unstable_by_key(|ins| {
            (ins.before, !matches!(ins.kind, Insert::Param), ins.result)
        });
        self.args.sort_unstable_by_key(|arg| (arg.term, arg.ordinal, arg.param));
        let mut out = view.to_func_in(alloc);
        dce::clear_code_columns(&mut out);
        out.block_kinds.extend_from_slice(view.block_kinds);
        let slots = view.len().checked_add(self.insertions.len())
            .filter(|&n| n <= to_idx(NONE))
            .ok_or(SimplifyError::Refused { inst: view.len(), what: "too many carried remainder values" })?;
        let mut map = scratch_filled(slots, NONE, scratch);
        let mut fixups = crate::scratch_vec(0, scratch);
        let mut pending = self.insertions.iter().peekable();
        let mut args = self.args.iter().peekable();
        let mut arms = scratch_vec(0, scratch);
        for b in 0..view.blocks() {
            out.block_starts.push(to_u32(out.ops.len()));
            for i in view.block(Block(to_u32(b))) {
                let missing = SimplifyError::Refused { inst: i, what: "invalid carried remainder index" };
                while let Some(ins) = pending.next_if(|ins| ins.before == i) {
                    let ty = Ty(*view.tys.get(to_idx(ins.len)).ok_or(missing)?);
                    let result = ins.emit(ty, &map, &mut out, &mut fixups);
                    *map.get_mut(to_idx(ins.result)).ok_or(missing)? = result;
                }
                if *self.replacements.get(i).ok_or(missing)? != NONE {
                    continue;
                }
                arms.clear();
                while let Some(arg) = args.next_if(|arg| arg.term == i) {
                    arms.push((arg.ordinal, arg.value));
                }
                let copied = dce::copy_remapped_with_edges(
                    &view, i, &map, None, &mut out, &mut fixups, EdgeEdit::AppendByOrdinal(&arms),
                );
                *map.get_mut(i).ok_or(missing)? = copied;
            }
        }
        for (i, &rem) in self.replacements.iter().enumerate() {
            if rem != NONE {
                let missing = SimplifyError::Refused { inst: i, what: "invalid remainder replacement" };
                let replacement = *map.get(to_idx(rem)).ok_or(missing)?;
                *map.get_mut(i).ok_or(missing)? = replacement;
            }
        }
        dce::apply_val_fixups(&mut out, &map, &fixups, "unmapped carried remainder operand")?;
        verify_in(out.view(), alloc).map_err(SimplifyError::Verify)?;
        Ok(out)
    }
}

fn unit_step(view: &View<'_>, arg: u32, iv: u32) -> bool {
    if view.op(to_idx(arg)) != Op::Add {
        return false;
    }
    let mut ops = view.operands(to_idx(arg));
    let (a, b) = (ops.value().0, ops.value().0);
    (a == iv && constant_of(view, b) == Some(1)) || (b == iv && constant_of(view, a) == Some(1))
}

struct Analysis<'a, 'id, A: Allocator> {
    view: View<'a>,
    owner: &'a [u32],
    cfg: &'a CfgAnalysis<A>,
    param_ends: &'a [usize],
    offsets: &'a [u32],
    incoming: &'a [(u32, Edge)],
    info: &'a ValueInfo<'id>,
}

impl<A: Allocator + Copy> Analysis<'_, '_, A> {
    fn incoming_for(&self, h: usize) -> Option<&[(u32, Edge)]> {
        let start = *self.offsets.get(h)?;
        let end = *self.offsets.get(h.checked_add(1)?)?;
        self.incoming.get(to_idx(start)..to_idx(end))
    }

    /// Build all the incoming arguments together. A single unsupported arm
    /// invalidates the recurrence, including all the insertions it requested.
    fn recurrence(&self, iv: u32, len: u32, plan: &mut Plan<'_>, alloc: A) -> Option<u32> {
        let view = &self.view;
        let cfg = self.cfg;
        let header = *self.owner.get(to_idx(iv))?;
        let h = to_idx(header);
        let pos = to_idx(iv).checked_sub(view.block(Block(header)).start)?;
        let rem = plan.insert(*self.param_ends.get(h)?, len, Insert::Param);
        let mut steps: Map<u32, u32, FixedState, A> =
            Map::new(MapOpts { hasher: FixedState, alloc, capacity: None });
        let mut entry = false;
        let mut back = false;
        for &(source, edge) in self.incoming_for(h)? {
            if !cfg.dominates(*self.owner.get(to_idx(len))?, source) {
                return None;
            }
            let term = view.terminator(Block(source));
            let is_back = cfg.dominates(header, source);
            back |= is_back;
            entry |= !is_back;
            let (start, count) = edge.args?;
            let arg = *view.extra.get(start..)?.get(..count)?.get(pos)?;
            let arm = arm_fact(view, term, edge.ordinal);
            let value = if !is_back {
                // Code inserted above a branch executes on both arms.
                // An arm-specific bound can skip division entirely, but
                // an arm-specific nonzero fact cannot justify an unguarded one.
                if view.op(to_idx(arg)) == Op::Uninit {
                    return None;
                }
                let bounded = |f| matches!(f, Fact::Below(a, b) if a == arg && b == len);
                if constant_of(view, arg) == Some(0) || arm.is_some_and(bounded)
                    || facts(view, cfg, source, 0, bounded)
                    || self.info.eval_icmp(Block(source), IntCond::Ult, to_idx(arg), to_idx(len)) == Some(true)
                {
                    arg
                } else {
                    plan.insert(term, len, Insert::Entry { init: arg })
                }
            } else if arg == iv {
                rem
            } else {
                let below = |f| matches!(f, Fact::Below(a, _) if a == iv);
                if !unit_step(view, arg, iv)
                    || !(arm.is_some_and(below) || facts(view, cfg, source, header, below))
                {
                    return None;
                }
                // The defining Add dominates every edge sharing this step.
                *steps.entry(arg).or_insert_with(|| {
                    plan.insert(to_idx(arg) + 1, len, Insert::Step { rem })
                })
            };
            plan.args.push(Argument { term, ordinal: edge.ordinal, param: rem, value });
        }
        (entry && back).then_some(rem)
    }
}

/// Reduce `iv % len` where the divisor is invariant, each replaced use
/// excludes zero, and every advancing edge excludes unsigned IV overflow.
pub fn reduce_mod_ivs<A: Allocator + Copy>(
    view: View<'_>, alloc: A,
) -> Result<ModIvOutput<A>, SimplifyError> {
    let unchanged = || ModIvOutput { func: view.to_func_in(alloc), stats: ModIvStats::default() };
    // Poll arguments are rebound on resume. A pre-suspend guard or remainder
    // cannot establish a recurrence for the next poll's divisor.
    if !view.ops.contains(&Op::Urem.to_byte()) || view.ops.contains(&Op::Suspend.to_byte()) {
        return Ok(unchanged());
    }
    let arena = blaze_own::Erased::new(alloc);
    let scratch = arena.handle();
    let mut candidates = scratch_vec(0, scratch);
    let entry = view.params(Block(0));
    for i in 0..view.len() {
        if view.op(i) != Op::Urem {
            continue;
        }
        let mut ops = view.operands(i);
        let iv = ops.value();
        let len = ops.value();
        let ty = view.ty(iv);
        if view.op(iv.index()) == Op::Param && !entry.contains(&iv.index())
            && ty.is_scalar() && ty.is_int() && ty.bits(view.head.ptr_bits) <= 64 && view.ty(len) == ty
            && !matches!(view.op(len.index()), Op::Uninit | Op::Iconst | Op::IconstWide)
        {
            candidates.push((iv.0, len.0, i));
        }
    }
    if candidates.is_empty() {
        return Ok(unchanged());
    }
    let cfg = CfgAnalysis::build(&view, alloc);
    if !cfg.dom_settled {
        return Ok(unchanged());
    }
    let mut owner = dce::scratch_owners(&view, scratch);
    // Invoke and AsmBr results are available only in the normal successor
    // (the first block operand), never above the defining terminator.
    for b in 0..view.blocks() {
        let term = view.terminator(Block(to_u32(b)));
        if matches!(view.op(term), Op::Invoke | Op::InvokeIndirect | Op::AsmBr) {
            let missing = SimplifyError::Refused { inst: term, what: "missing normal successor" };
            *owner.get_mut(term).ok_or(missing)? = *cfg.succs(to_u32(b)).first().ok_or(missing)?;
        }
    }
    // Retain each arm, including parallel edges, once. Rescanning a switch
    // for every target or a full parameter prefix for every IV is quadratic.
    let mut param_ends = scratch_vec(0, scratch);
    for b in 0..view.blocks() {
        param_ends.push(view.params(Block(to_u32(b))).end);
    }
    let mut offsets = scratch_filled(view.blocks() + 1, 0u32, scratch);
    let mut incoming = scratch_vec(0, scratch);
    let empty = Edge { block: NONE, args: None, ordinal: NONE };
    if !build_csr::<(u32, Edge), _>(
        &mut offsets, &mut *incoming, |v, n| with alloc = scratch { v.resize(n, (NONE, empty)) },
        |emit| {
            for b in 0..view.blocks() {
                let source = to_u32(b);
                dce::each(&view, view.terminator(Block(source)), |item| {
                    if let Item::Edge(edge) = item {
                        emit(to_idx(edge.block), (source, edge));
                    }
                });
            }
        },
    ) {
        return Err(SimplifyError::Refused { inst: 0, what: "remainder incoming edges exceed CSR bounds" });
    }
    let mut plan = Plan {
        insertions: scratch_vec(0, scratch),
        args: scratch_vec(0, scratch),
        replacements: scratch_filled(view.len(), NONE, scratch),
    };
    let mut stats = ModIvStats::default();
    candidates.sort_unstable();
    BrandedAlloc::scope(alloc, |balloc| {
        let info = LinearGuard::new(ValueInfo::analyze(view, balloc), |v| v.free(balloc));
        let analysis = Analysis {
            view, owner: &owner, cfg: &cfg, param_ends: &param_ends,
            offsets: &offsets, incoming: &incoming, info: &info,
        };
        // Many divisors of one IV would multiply the incoming argument list.
        // Charge failed plans too, before scanning any of their edges.
        let mut remaining = view.extra.len();
        let mut end = 0;
        while let Some(&(iv, len, inst)) = candidates.get(end) {
            let start = end;
            end += 1;
            while let Some(&(next_iv, next_len, _)) = candidates.get(end) {
                if (next_iv, next_len) != (iv, len) {
                    break;
                }
                end += 1;
            }
            let missing = SimplifyError::Refused { inst, what: "invalid remainder candidate" };
            let group = candidates.get(start..end).ok_or(missing)?;
            let header = *owner.get(to_idx(iv)).ok_or(missing)?;
            let divisor_block = *owner.get(to_idx(len)).ok_or(missing)?;
            if !cfg.strictly_dominates(divisor_block, header) {
                continue;
            }
            let mut eligible = group.iter().filter(|&&(_, _, i)| {
                let Some(&block) = owner.get(i) else { return false };
                cfg.dominates(header, block) && (view.flags(i).contains(Flags::NONZERO)
                    || nonzero_in(&view, &cfg, &info, block, len))
            }).peekable();
            if eligible.peek().is_none() {
                continue;
            }
            let h = to_idx(header);
            let arms = analysis.incoming_for(h).ok_or(missing)?.len();
            let Some(left) = remaining.checked_sub(arms) else {
                continue;
            };
            remaining = left;
            let ins = plan.insertions.len();
            let args = plan.args.len();
            let Some(rem) = analysis.recurrence(iv, len, &mut plan, alloc) else {
                plan.insertions.truncate(ins);
                plan.args.truncate(args);
                continue;
            };
            for &(_, _, i) in eligible {
                *plan.replacements.get_mut(i).ok_or(missing)? = rem;
                stats.rem_reduced += 1;
            }
        }
        Ok::<(), SimplifyError>(())
    })?;
    if stats.rem_reduced == 0 {
        return Ok(unchanged());
    }
    Ok(ModIvOutput { func: plan.rewrite(view, alloc, scratch)?, stats })
}
