//! Whole-Program Defunctionalization over `blaze-lir` (`blaze_lir::defunc`).
//!
//! Converts closed sets of indirect function/closure calls (`Op::CallIndirect` arising from
//! closure captures, function-pointer tables, or closed-world `dyn Trait` dispatch) into:
//! - **Proven 1-target devirtualization without an explicit tag:** direct `Op::Call` with zero branches and
//!   zero block splits, preserving instruction and block layout.
//! - **Dense `Op::Switch` defunctionalization:** a dense tagged `Op::Switch`
//!   dispatching each closure tag to a direct `Op::Call` arm per distinct callee, eliminating indirect
//!   branch mispredictions, removing indirect-call CFI overhead for Lean SFI, and unlocking
//!   downstream inlining, SROA, and vectorization across closure boundaries.
//!
//! Supports both:
//! 1. **Explicit dense closure tags (`DefuncSite::tag = Some(tag_val)`):** switches directly on
//!    an integer closure tag (`i8`/`i16`/`i32`/`i64`/`i128`) with zero `FuncAddr` comparisons.
//! 2. **ABI-preserving callee-pointer defunctionalization (`DefuncSite::tag = None`):** derives
//!    a dense `i32` closure tag branchlessly from the callee pointer via `FuncAddr` + `Icmp(Eq)` +
//!    `Select` and dispatches through dense `Op::Switch` — preserving the function's exact ABI
//!    and bit-for-bit semantics under `blaze_lir::eval`.
//! 3. **Automatic closed-set discovery ([`defunctionalize_auto`]):** traces `CallIndirect` callee
//!    pointers backward through `FuncAddr`, `Freeze`, `Select`, and CFG block `Param`s to find
//!    provably closed callee sets automatically.
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, explicit allocator only, zero stored-allocator ADTs.

use core::alloc::Allocator;

use blaze_hash::{FixedState, Set, SetOpts};
use blaze_own::{Alloc, Erased, Vec};
use crate::{GuardedVec, guard_filled, scratch_vec};

use crate::{
    Block, Flags, Func, IntCond, Op, Ty, Value, View,
    func::{BlockKind, RefId, RefKind, SigId},
    simplify::{
        SimplifyError,
        dce::{
            EmitVal, Incoming, NONE, ValFixup, apply_val_fixups, copy_remapped_with_fixups,
            incoming, push_emit_val,
        },
    },
    verify,
};

/// Deterministic `Op::Trap` code emitted in the default arm of a [`ClosedDefault::Trap`]
/// defunctionalized `Op::Switch` when an out-of-range closure tag or unknown function pointer
/// arrives at runtime (immediately follows `fuel::FUEL_EXHAUSTED_TRAP = 0xfe12`).
pub const DEFUNC_INVALID_TAG_TRAP: u32 = 0xfe13;

/// Default maximum closed candidate set size admitted by [`defunctionalize_auto`].
pub const DEFAULT_MAX_AUTO_TARGETS: u32 = 32;

/// Policy for the default arm of a defunctionalized `Op::Switch`.
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub enum ClosedDefault {
    /// Emit `Op::Trap(DEFUNC_INVALID_TAG_TRAP)` in a cold default block (strict Lean SFI:
    /// zero `Op::CallIndirect` remaining, fails closed on any corrupt tag/pointer).
    #[default]
    Trap,
    /// Route the final candidate (`K - 1`) to the `Switch` default arm (explicit cases
    /// `0..K-1`, zero trap block, zero `Op::CallIndirect` remaining). Only sound when the
    /// caller guarantees every runtime value belongs to `candidates`.
    LastCandidate,
    /// Emit a cold `Op::CallIndirect` fallback arm (open-world safe).
    ColdIndirectFallback,
}

/// One closed-world `Op::CallIndirect` site to defunctionalize.
#[derive(Clone, Copy)]
pub struct DefuncSite<'a> {
    /// Instruction index of the `Op::CallIndirect` in the input function.
    pub call_inst: u32,
    /// Expected signature matching the `CallIndirect` site.
    pub sig: SigId,
    /// Closed set of candidate callees (`RefKind::Func` rows in `func.refs`).
    pub candidates: &'a [RefId],
    /// Optional explicit dense integer tag (`0..candidates.len()`) to switch on directly.
    /// When `None`, derives a dense `i32` tag from the `CallIndirect` callee pointer via
    /// branchless `FuncAddr` + `Icmp(Eq)` + `Select`.
    pub tag: Option<Value>,
    /// Policy for the `Switch` default arm, including singleton explicit tag sets.
    pub default_policy: ClosedDefault,
}

impl<'a> DefuncSite<'a> {
    /// Constructs a closed-world defunctionalization site deriving its dense tag from the
    /// `CallIndirect` callee pointer with [`ClosedDefault::Trap`].
    #[inline]
    pub const fn from_callee_set(call_inst: u32, sig: SigId, candidates: &'a [RefId]) -> Self {
        Self {
            call_inst,
            sig,
            candidates,
            tag: None,
            default_policy: ClosedDefault::Trap,
        }
    }

    /// Constructs a closed-world defunctionalization site switching directly on an explicit
    /// dense integer closure tag (`0..candidates.len()`).
    #[inline]
    pub const fn with_tag(
        call_inst: u32,
        sig: SigId,
        candidates: &'a [RefId],
        tag: Value,
    ) -> Self {
        Self {
            call_inst,
            sig,
            candidates,
            tag: Some(tag),
            default_policy: ClosedDefault::Trap,
        }
    }

    /// Overrides the `Switch` default-arm policy.
    #[inline]
    pub const fn with_default_policy(mut self, default_policy: ClosedDefault) -> Self {
        self.default_policy = default_policy;
        self
    }
}

/// Telemetry returned by [`defunctionalize`] and [`defunctionalize_auto`].
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub struct DefuncStats {
    /// Total candidate sites examined.
    pub sites_analyzed: u32,
    /// Sites converted with 1-target zero-branch direct `Op::Call` devirtualization.
    pub sites_devirt_direct: u32,
    /// Sites converted with `K`-target dense `Op::Switch` defunctionalization.
    pub sites_defunctionalized: u32,
    /// `Op::CallIndirect` sites completely eliminated (no indirect call remains at site).
    pub indirect_calls_eliminated: u32,
    /// Direct `Op::Call` instructions emitted across all rewritten sites.
    pub direct_calls_emitted: u32,
    /// Total `Op::Switch` dispatch arms emitted across all `K`-target sites.
    pub switch_arms_emitted: u32,
}

#[inline]
fn to_idx(v: u32) -> usize {
    usize::try_from(v).unwrap_or(usize::MAX)
}

#[inline]
fn u32_of(v: usize) -> u32 {
    u32::try_from(v).unwrap_or(u32::MAX)
}

#[inline]
fn at<T: Copy>(slice: &[T], idx: usize, default: T) -> T {
    slice.get(idx).copied().unwrap_or(default)
}

#[inline]
fn int_cond_word(c: IntCond) -> u32 {
    IntCond::ALL
        .iter()
        .position(|&x| x == c)
        .and_then(|i| u32::try_from(i).ok())
        .unwrap_or(0)
}

#[inline]
fn is_valid_func_ref(view: &View<'_>, r: RefId) -> bool {
    view.refs
        .get(r.index())
        .and_then(|rec| RefKind::from_word(rec.kind))
        == Some(RefKind::Func)
}

/// Defunctionalizes every valid site in `sites` over `view`, returning the verified [`Func`]
/// and [`DefuncStats`].
///
/// Plan splits in input coordinates. A prefix sum determines all original
/// block destinations before emission, including forward edges and backedges.
pub fn defunctionalize<A: Allocator + Copy>(
    view: View<'_>,
    sites: &[DefuncSite<'_>],
    alloc: A,
) -> Result<(Func<A>, DefuncStats), SimplifyError> {
    if sites.is_empty() {
        return Ok((view.to_func_in(alloc), DefuncStats::default()));
    }

    let mut stats = DefuncStats::default();
    let scratch = Erased::new(alloc);
    let grant = scratch.handle();
    let mut by_inst = guard_filled(view.len(), usize::MAX, grant);
    let mut invalid = Set::new(SetOpts { hasher: FixedState, alloc, capacity: None });
    for (index, site) in sites.iter().enumerate() {
        // The first occurrence wins even if its proof is invalid.
        if let Some(slot) = by_inst.get_mut(to_idx(site.call_inst)) {
            if *slot != usize::MAX {
                continue;
            }
            *slot = index;
        } else if !invalid.insert(site.call_inst) {
            continue;
        }
        stats.sites_analyzed = stats.sites_analyzed.saturating_add(1);
    }

    let mut arm_by_ref = guard_filled(view.refs.len(), (NONE, NONE), grant);
    let mut plans = scratch_vec(0, grant);
    let mut blk_map = scratch_vec(view.blocks(), grant);
    let mut next = 0u32;
    for b in 0..view.blocks() {
        blk_map.push(next);
        next = next.checked_add(1).ok_or(SimplifyError::Refused {
            inst: 0, what: "defunc block count overflow",
        })?;
        for ci in view.block(Block(u32_of(b))) {
            let Some(&site) = sites.get(*by_inst.get(ci).ok_or(SimplifyError::Refused {
                inst: ci, what: "invalid defunc block range",
            })?) else {
                continue;
            };
            let Some(plan) = plan_site(&view, site, &mut arm_by_ref, grant) else {
                continue;
            };
            let count = u32_of(plan.cands.len());
            if plan.direct {
                stats.sites_devirt_direct = stats.sites_devirt_direct.saturating_add(1);
            } else {
                let default = plan.site.default_policy != ClosedDefault::LastCandidate;
                next = next
                    .checked_add(count)
                    .and_then(|n| n.checked_add(1 + u32::from(default)))
                    .ok_or(SimplifyError::Refused {
                        inst: ci, what: "defunc dispatch block count overflow",
                    })?;
                stats.sites_defunctionalized = stats.sites_defunctionalized.saturating_add(1);
                stats.switch_arms_emitted = stats.switch_arms_emitted.saturating_add(count);
            }
            if site.default_policy != ClosedDefault::ColdIndirectFallback {
                stats.indirect_calls_eliminated = stats.indirect_calls_eliminated.saturating_add(1);
            }
            stats.direct_calls_emitted = stats.direct_calls_emitted.saturating_add(count);
            plans.push(plan);
        }
    }
    let mut func = view.to_func_in(alloc);
    if stats.sites_defunctionalized != 0 {
        func = emit_batch(view, &plans, &blk_map, func, alloc)?;
    } else {
        for plan in plans.iter() {
            make_direct(&mut func, to_idx(plan.site.call_inst), &plan.cands)?;
        }
    }
    if !plans.is_empty() {
        verify::verify_in(func.view(), alloc).map_err(SimplifyError::Verify)?;
    }
    Ok((func, stats))
}

/// Automatically discover closed sets on the original graph. No rewrite changes
/// the inputs to this analysis, since call results are never admissible leaves.
pub fn defunctionalize_auto<A: Allocator + Copy>(
    view: View<'_>,
    max_targets: u32,
    default_policy: ClosedDefault,
    alloc: A,
) -> Result<(Func<A>, DefuncStats), SimplifyError> {
    let scratch = Erased::new(alloc);
    let grant = scratch.handle();
    let mut calls = scratch_vec(0, grant);
    let mut analyzed = 0u32;
    for ci in 0..view.len() {
        if view.op(ci) == Op::CallIndirect {
            analyzed = analyzed.saturating_add(1);
            if let Some(call) = trace_root(&view, ci) {
                calls.push(call);
            }
        }
    }
    let index = TraceIndex::new(&view, &calls, to_idx(max_targets.max(1)), alloc, grant)
        .ok_or(SimplifyError::Refused { inst: 0, what: "invalid defunc trace graph" })?;
    let mut sites = scratch_vec(calls.len(), grant);
    for &(call_inst, sig, fp) in calls.iter() {
        let candidates = index.targets(fp).ok_or(SimplifyError::Refused {
            inst: to_idx(call_inst), what: "invalid defunc trace range",
        })?;
        if !candidates.is_empty() {
            // Discovery proves a singleton always matches, so no trap is reachable.
            let policy = if candidates.len() == 1 && default_policy == ClosedDefault::Trap {
                ClosedDefault::LastCandidate
            } else {
                default_policy
            };
            sites.push(
                DefuncSite::from_callee_set(call_inst, sig, candidates)
                    .with_default_policy(policy),
            );
        }
    }
    let (func, mut stats) = defunctionalize(view, &sites, alloc)?;
    stats.sites_analyzed = analyzed;
    Ok((func, stats))
}

/// Traces the callee pointer of `Op::CallIndirect` at `call_inst` backward through `Op::Freeze`,
/// `Op::Select`, and CFG block `Op::Param`s. If every reaching leaf is an `Op::FuncAddr` naming a
/// valid `RefKind::Func` row (and `1 <= unique_callees <= max_targets`), populates `out_callees`
/// in deterministic ascending `RefId` order and returns `Some(sig_id)`.
pub fn discover_closed_callees<A: Allocator + Copy>(
    view: &View<'_>,
    call_inst: usize,
    max_targets: usize,
    out_callees: &mut Vec<RefId, A>,
    alloc: A,
) -> Option<SigId> {
    out_callees.clear();
    if max_targets == 0 {
        return None;
    }
    let call = trace_root(view, call_inst)?;
    let fp = to_idx(call.2);
    if view.op(fp) == Op::FuncAddr {
        let r = RefId(*view.data.get(fp)?);
        if !is_valid_func_ref(view, r) {
            return None;
        }
        out_callees.push(r);
        return Some(call.1);
    }
    let scratch = Erased::new(alloc);
    let grant = scratch.handle();
    let index = TraceIndex::new(view, &[call], max_targets, alloc, grant)?;
    out_callees.extend_from_slice(index.targets(call.2)?);
    (!out_callees.is_empty()).then_some(call.1)
}

fn trace_root(view: &View<'_>, ci: usize) -> Option<(u32, SigId, u32)> {
    if ci >= view.len() || view.op(ci) != Op::CallIndirect {
        return None;
    }
    let at = to_idx(*view.data.get(ci)?);
    let fp = *view.extra.get(at)?;
    let sig = SigId(*view.extra.get(at.checked_add(1)?)?);
    (to_idx(fp) < view.len()).then_some((u32_of(ci), sig, fp))
}

/// Build only the graph reachable from call pointers. All members of a loop
/// have exactly the same reachable leaves. Compute that union once per SCC,
/// including failures, so no query needs to walk a shared subgraph again.
struct TraceIndex<'s> {
    node: GuardedVec<'s, u32>,
    ranges: GuardedVec<'s, core::ops::Range<usize>>,
    refs: GuardedVec<'s, RefId>,
}

impl<'s> TraceIndex<'s> {
    fn targets(&self, fp: u32) -> Option<&[RefId]> {
        let node = *self.node.get(to_idx(fp))?;
        self.refs.get(self.ranges.get(to_idx(node))?.clone())
    }

    fn new<A: Allocator + Copy>(
        view: &View<'_>,
        calls: &[(u32, SigId, u32)],
        cap: usize,
        alloc: A,
        grant: Alloc<'s>,
    ) -> Option<Self> {
        let mut node = scratch_vec(0, grant);
        let mut ranges = scratch_vec(0, grant);
        let mut refs = scratch_vec(0, grant);
        if calls.is_empty() {
            return Some(Self { node, ranges, refs });
        }
        node = guard_filled(view.len(), NONE, grant);
        let mut values = scratch_vec(0, grant);
        let mut offsets = scratch_vec(0, grant);
        let mut edges = scratch_vec(0, grant);
        let mut incoming_index = None;
        let mut intern = |v: u32, values: &mut GuardedVec<'_, u32>| {
            let id = node.get_mut(to_idx(v))?;
            if *id == NONE {
                *id = u32_of(values.len());
                values.push(v);
            }
            Some(*id)
        };
        for &(_, _, fp) in calls {
            intern(fp, &mut values)?;
        }
        offsets.push(0);
        let mut i = 0;
        while i < values.len() {
            let v = *values.get(i)?;
            let start = edges.len();
            if trace_inputs(view, v, &mut incoming_index, &mut edges, alloc).is_none()
                || edges.get(start..)?.iter().any(|&child| to_idx(child) >= view.len())
            {
                // A childless non-FuncAddr node invalidates every dependent proof.
                edges.truncate(start);
            }
            for child in edges.get_mut(start..)? {
                *child = intern(*child, &mut values)?;
            }
            offsets.push(u32::try_from(edges.len()).ok()?);
            i += 1;
        }

        let children = |n: usize| {
            let start = to_idx(*offsets.get(n)?);
            let end = to_idx(*offsets.get(n.checked_add(1)?)?);
            edges.get(start..end)
        };
        let order = crate::lto::tarjan_sccs(values.len(), &offsets, &edges, alloc);
        let mut component = guard_filled(values.len(), NONE, grant);
        let mut seen = guard_filled(view.refs.len(), NONE, grant);
        ranges.resize(values.len(), 0..0);
        for k in 0..order.len() {
            let members = order.component(k);
            let stamp = u32_of(k);
            for &id in members {
                *component.get_mut(to_idx(id))? = stamp;
            }
            // Freeze chains and single-predecessor parameters share their
            // child's slice, including a failed or over-cap proof.
            if let &[id] = members {
                let n = to_idx(id);
                if let &[child] = children(n)? {
                    let targets = ranges.get(to_idx(child))?.clone();
                    *ranges.get_mut(n)? = targets;
                    continue;
                }
            }
            let base = refs.len();
            let mut closed = true;
            'members: for &id in members {
                let n = to_idx(id);
                let vi = to_idx(*values.get(n)?);
                let inputs = children(n)?;
                if inputs.is_empty() {
                    let r = RefId(at(view.data, vi, NONE));
                    if view.op(vi) != Op::FuncAddr || !is_valid_func_ref(view, r) {
                        closed = false;
                        break;
                    }
                    // A leaf is necessarily a singleton SCC.
                    refs.push(r);
                }
                for &input in inputs {
                    let child = to_idx(input);
                    if *component.get(child)? == stamp {
                        continue;
                    }
                    let targets = ranges.get(child)?.clone();
                    if targets.is_empty() {
                        closed = false;
                        break 'members;
                    }
                    for pos in targets {
                        let r = *refs.get(pos)?;
                        let mark = seen.get_mut(r.index())?;
                        if *mark != stamp {
                            if refs.len() - base == cap {
                                closed = false;
                                break 'members;
                            }
                            *mark = stamp;
                            refs.push(r);
                        }
                    }
                }
            }
            if !closed {
                refs.truncate(base);
            }
            refs.get_mut(base..)?.sort_unstable();
            for &id in members {
                *ranges.get_mut(to_idx(id))? = base..refs.len();
            }
        }
        Some(Self { node, ranges, refs })
    }
}

fn trace_inputs<A: Allocator + Copy>(
    view: &View<'_>,
    v: u32,
    incoming_index: &mut Option<Incoming<A>>,
    edges: &mut GuardedVec<'_, u32>,
    alloc: A,
) -> Option<()> {
    let vi = to_idx(v);
    let op = view.op(vi);
    if op == Op::Freeze {
        edges.push(*view.data.get(vi)?);
    } else if op == Op::Select {
        let start = to_idx(*view.data.get(vi)?);
        edges.push(*view.extra.get(start.checked_add(1)?)?);
        edges.push(*view.extra.get(start.checked_add(2)?)?);
    } else if op == Op::Param {
        let block = view.block_starts.partition_point(|&start| start <= v).checked_sub(1)?;
        if block == 0 {
            return None;
        }
        let ordinal = vi.checked_sub(to_idx(*view.block_starts.get(block)?))?;
        let incoming = incoming_index.get_or_insert_with(|| {
            let scratch = Erased::new(alloc);
            let grant = scratch.handle();
            let all = guard_filled(view.blocks(), true, grant);
            let choices = guard_filled(view.len(), NONE, grant);
            incoming(view, &all, &choices, &alloc)
        });
        if !*incoming.targets_only.get(block)? {
            return None;
        }
        for &start in incoming.edges_into(block) {
            let start = to_idx(start);
            if ordinal >= to_idx(*view.extra.get(start.checked_sub(1)?)?) {
                return None;
            }
            edges.push(*view.extra.get(start.checked_add(ordinal)?)?);
        }
    }
    Some(())
}

struct Plan<'a, 's> {
    site: DefuncSite<'a>,
    cands: GuardedVec<'s, RefId>,
    tag_arms: GuardedVec<'s, u32>,
    direct: bool,
}

fn plan_site<'a, 's>(
    view: &View<'_>,
    site: DefuncSite<'a>,
    arm_by_ref: &mut [(u32, u32)],
    grant: Alloc<'s>,
) -> Option<Plan<'a, 's>> {
    let ci = to_idx(site.call_inst);
    if view.op(ci) != Op::CallIndirect || site.candidates.is_empty() {
        return None;
    }
    let extra_at = to_idx(*view.data.get(ci)?);
    let fp_val = *view.extra.get(extra_at)?;
    if SigId(*view.extra.get(extra_at.checked_add(1)?)?) != site.sig {
        return None;
    }
    let argc = to_idx(*view.extra.get(extra_at.checked_add(2)?)?);
    if extra_at.checked_add(3)?.checked_add(argc)? > view.extra.len() {
        return None;
    }

    // Explicit tags name positions in the original candidate list, including duplicates.
    if let Some(tag) = site.tag {
        if tag.index() >= view.len() || u32::try_from(site.candidates.len()).is_err() {
            return None;
        }
        let ty = view.ty(tag);
        if !ty.is_scalar() || !ty.is_int() {
            return None;
        }
        let bits = ty.bits(view.head.ptr_bits);
        if bits < 32 && site.candidates.len() > (1usize << bits) {
            return None;
        }
    }
    // Unique instruction stamps avoid clearing a reference-sized map per site.
    let mut cands = scratch_vec(site.candidates.len().min(view.refs.len()), grant);
    let mut tag_arms = scratch_vec(0, grant);
    for &r in site.candidates {
        if !is_valid_func_ref(view, r) {
            return None;
        }
        let entry = arm_by_ref.get_mut(r.index())?;
        if entry.0 != site.call_inst {
            *entry = (site.call_inst, u32_of(cands.len()));
            cands.push(r);
        }
        if site.tag.is_some() {
            tag_arms.push(entry.1);
        }
    }
    let unconditional = match site.default_policy {
        ClosedDefault::LastCandidate => true,
        ClosedDefault::ColdIndirectFallback => false,
        ClosedDefault::Trap => {
            let fp = to_idx(fp_val);
            fp < view.len() && view.op(fp) == Op::FuncAddr && *view.data.get(fp)? == cands.first()?.0
        }
    };
    let direct = cands.len() == 1 && site.tag.is_none() && unconditional;
    Some(Plan { site, cands, tag_arms, direct })
}

// Indirect and direct calls have identical extra layouts except for word zero.
fn make_direct<A: Allocator>(
    func: &mut Func<A>,
    inst: usize,
    candidates: &[RefId],
) -> Result<(), SimplifyError> {
    let invalid = || SimplifyError::Refused { inst, what: "invalid direct call plan" };
    let [callee] = candidates else { return Err(invalid()) };
    let start = to_idx(*func.data.get(inst).ok_or_else(invalid)?);
    *func.extra.get_mut(start).ok_or_else(invalid)? = callee.0;
    *func.ops.get_mut(inst).ok_or_else(invalid)? = Op::Call.to_byte();
    Ok(())
}

fn emit_batch<A: Allocator + Copy>(
    view: View<'_>,
    plans: &[Plan<'_, '_>],
    blk_map: &[u32],
    mut func: Func<A>,
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    func.ops.clear();
    func.flags.clear();
    func.tys.clear();
    func.data.clear();
    func.extra.clear();
    func.attrs.clear();
    func.locs.clear();
    func.block_starts.clear();
    func.block_kinds.clear();

    let scratch = Erased::new(alloc);
    let grant = scratch.handle();
    let mut val_map = guard_filled(view.len(), NONE, grant);
    let mut fixups: Vec<ValFixup, A> = Vec::new_in(alloc);

    let push_inst = |f: &mut Func<A>, op: Op, fl: Flags, ty: Ty, data: u32, loc: u32| -> u32 {
        let idx = u32_of(f.ops.len());
        f.ops.push(op.to_byte());
        f.flags.push(fl.0);
        f.tys.push(ty.0);
        f.data.push(data);
        f.attrs.push(0);
        f.locs.push(loc);
        idx
    };

    let mut pending = plans.iter().peekable();
    for b in 0..view.blocks() {
        func.block_starts.push(u32_of(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b, 0));
        for ci in view.block(Block(u32_of(b))) {
            let invalid = || SimplifyError::Refused { inst: ci, what: "invalid defunc call plan" };
            let split = pending.next_if(|plan| to_idx(plan.site.call_inst) == ci);
            let Some(plan) = split.filter(|p| !p.direct) else {
                let mapped = copy_remapped_with_fixups(
                    &view,
                    ci,
                    &val_map,
                    Some(blk_map),
                    &mut func,
                    &mut fixups,
                );
                *val_map.get_mut(ci).ok_or_else(invalid)? = mapped;
                continue;
            };
            let site = plan.site;
            let cands = plan.cands.as_slice();
            let k_count = cands.len();
            let tag_count = if site.tag.is_some() { plan.tag_arms.len() } else { k_count };
            let last_tag = tag_count.checked_sub(1).ok_or_else(invalid)?;
            let arm_for = |tag: usize| {
                if site.tag.is_some() {
                    plan.tag_arms.get(tag).copied().ok_or_else(invalid)
                } else {
                    let Ok(word) = u32::try_from(tag) else { return Err(invalid()) };
                    Ok(word)
                }
            };
            let has_separate_default = site.default_policy != ClosedDefault::LastCandidate;
            let first_arm_blk = u32_of(func.block_starts.len());
            let after_arms = first_arm_blk.saturating_add(u32_of(k_count));
            let default_blk = if has_separate_default {
                after_arms
            } else {
                first_arm_blk.saturating_add(arm_for(last_tag)?)
            };
            let merge_blk = after_arms.saturating_add(u32::from(has_separate_default));
            let explicit_tag_ty = site.tag.map(|tag| (tag, view.ty(tag)));
            let ret_ty = Ty(*view.tys.get(ci).ok_or_else(invalid)?);
            let call_flags = Flags(*view.flags.get(ci).ok_or_else(invalid)?);
            let extra_at = to_idx(*view.data.get(ci).ok_or_else(invalid)?);
            let call = view.extra.get(extra_at..).ok_or_else(invalid)?;
            let [fp, _, count, tail @ ..] = call else { return Err(invalid()) };
            let (fp_val, argc_u32) = (*fp, *count);
            let args = tail.get(..to_idx(argc_u32)).ok_or_else(invalid)?;
            let loc = at(view.locs, ci, 0);
            let fp_emit = EmitVal::resolve(&val_map, fp_val);
            let mut args_emit = scratch_vec(args.len(), grant);
            for &old_arg in args {
                args_emit.push(EmitVal::resolve(&val_map, old_arg));
            }

            // Determine scrutinee tag value & type for `Op::Switch`.
            let (scrutinee_emit, scrutinee_ty) = if let Some((tag_v, tag_ty)) = explicit_tag_ty {
                (EmitVal::resolve(&val_map, tag_v.0), tag_ty)
            } else {
                // Derive dense `i32` tag `0..K` (sentinel `K` if unmatched) branchlessly from `fp`!
                let sentinel = push_inst(&mut func, Op::Iconst, Flags::NONE, Ty::I32, u32_of(k_count), loc);
                let mut cur_tag = sentinel;
                for (k, &callee) in cands.iter().enumerate() {
                    let addr_k = push_inst(&mut func, Op::FuncAddr, Flags::NONE, Ty::PTR, callee.0, loc);
                    let cmp_at = u32_of(func.extra.len());
                    func.extra.push(int_cond_word(IntCond::Eq));
                    push_emit_val(&mut func, fp_emit, &mut fixups);
                    func.extra.push(addr_k);
                    let eq_k = push_inst(&mut func, Op::Icmp, Flags::NONE, Ty::I1, cmp_at, loc);
                    let k_const =
                        push_inst(&mut func, Op::Iconst, Flags::NONE, Ty::I32, u32_of(k), loc);
                    let sel_at = u32_of(func.extra.len());
                    func.extra.push(eq_k);
                    func.extra.push(k_const);
                    func.extra.push(cur_tag);
                    cur_tag = push_inst(&mut func, Op::Select, Flags::NONE, Ty::I32, sel_at, loc);
                }
                (EmitVal::New(cur_tag), Ty::I32)
            };

            // Emit dense `Op::Switch(scrutinee, default_blk(), cases)` terminating the current block.
            let explicit_cases = if has_separate_default {
                tag_count
            } else {
                last_tag
            };
            let case_words = to_idx(scrutinee_ty.const_words());
            let sw_extra = u32_of(func.extra.len());
            push_emit_val(&mut func, scrutinee_emit, &mut fixups);
            // Default target: `default_blk()` (0 args).
            func.extra.push(default_blk);
            func.extra.push(0);
            // Case list: `count`, then `(case_val_words..., arm_k_blk, 0)` for `k in 0..explicit_cases`.
            func.extra.push(u32_of(explicit_cases));
            for k in 0..explicit_cases {
                // Little-endian words of `k`: low word is `u32_of(k)`, upper words are `0`.
                func.extra.push(u32_of(k));
                for _ in 1..case_words {
                    func.extra.push(0);
                }
                func.extra.push(first_arm_blk.saturating_add(arm_for(k)?));
                func.extra.push(0);
            }
            push_inst(&mut func, Op::Switch, Flags::NONE, Ty::NONE, sw_extra, loc);

            // Emit `K` direct `Op::Call` arms (`arm_0 .. arm_{K-1}`)!
            for &callee in cands {
                func.block_starts.push(u32_of(func.ops.len()));
                func.block_kinds.push(BlockKind::Normal.to_byte());
                let call_extra = u32_of(func.extra.len());
                func.extra.push(callee.0);
                func.extra.push(site.sig.0);
                func.extra.push(argc_u32);
                for &a in args_emit.iter() {
                    push_emit_val(&mut func, a, &mut fixups);
                }
                let call_res = push_inst(&mut func, Op::Call, call_flags, ret_ty, call_extra, loc);
                let j_extra = u32_of(func.extra.len());
                func.extra.push(merge_blk);
                if ret_ty != Ty::NONE {
                    func.extra.push(1);
                    func.extra.push(call_res);
                } else {
                    func.extra.push(0);
                }
                push_inst(&mut func, Op::Jump, Flags::NONE, Ty::NONE, j_extra, loc);
            }

            // Emit optional default block (`Trap` or `ColdIndirectFallback`).
            match site.default_policy {
                ClosedDefault::Trap => {
                    func.block_starts.push(u32_of(func.ops.len()));
                    func.block_kinds.push(BlockKind::Cold.to_byte());
                    push_inst(
                        &mut func,
                        Op::Trap,
                        Flags::NONE,
                        Ty::NONE,
                        DEFUNC_INVALID_TAG_TRAP,
                        loc,
                    );
                }
                ClosedDefault::ColdIndirectFallback => {
                    func.block_starts.push(u32_of(func.ops.len()));
                    func.block_kinds.push(BlockKind::Cold.to_byte());
                    let slow_extra = u32_of(func.extra.len());
                    push_emit_val(&mut func, fp_emit, &mut fixups);
                    func.extra.push(site.sig.0);
                    func.extra.push(argc_u32);
                    for &a in args_emit.iter() {
                        push_emit_val(&mut func, a, &mut fixups);
                    }
                    let slow_res = push_inst(
                        &mut func,
                        Op::CallIndirect,
                        Flags(call_flags.0 | Flags::COLD.0),
                        ret_ty,
                        slow_extra,
                        loc,
                    );
                    let j_extra = u32_of(func.extra.len());
                    func.extra.push(merge_blk);
                    if ret_ty != Ty::NONE {
                        func.extra.push(1);
                        func.extra.push(slow_res);
                    } else {
                        func.extra.push(0);
                    }
                    push_inst(&mut func, Op::Jump, Flags::NONE, Ty::NONE, j_extra, loc);
                }
                ClosedDefault::LastCandidate => {}
            }

            // Emit `merge_blk`: receives the call result via `Op::Param` and continues the original block.
            func.block_starts.push(u32_of(func.ops.len()));
            func.block_kinds.push(BlockKind::Normal.to_byte());
            if ret_ty != Ty::NONE {
                let merged_val = push_inst(&mut func, Op::Param, Flags::NONE, ret_ty, 0, loc);
                *val_map.get_mut(ci).ok_or_else(invalid)? = merged_val;
            }
        }
    }
    apply_val_fixups(&mut func, &val_map, &fixups, "an unresolved defunc value fixup")?;
    // A later block may define the pointer. Replace it only after all pending
    // operand fixups have written their final value numbers.
    for plan in plans {
        if plan.direct {
            let inst = to_idx(plan.site.call_inst);
            let mapped = *val_map.get(inst).ok_or(SimplifyError::Refused {
                inst, what: "missing defunc call mapping",
            })?;
            make_direct(&mut func, to_idx(mapped), &plan.cands)?;
        }
    }
    Ok(func)
}

#[cfg(test)]
mod tests {
    use blaze_own::testing::{Counting, TestHeap};

    use super::*;
    use crate::{
        body::{Bodies, BodyId, Datum, DatumId, Target},
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        eval::{self, Outcome, Trap, Val},
        func::Conv,
    };

    const FUEL: u64 = 100_000;
    const CALLER_ID: BodyId = BodyId([10; 32]);
    const C0_ID: BodyId = BodyId([20; 32]);
    const C1_ID: BodyId = BodyId([21; 32]);
    const C2_ID: BodyId = BodyId([22; 32]);
    const C3_ID: BodyId = BodyId([23; 32]);

    fn count_op(view: View<'_>, op: Op) -> usize {
        (0..view.len()).filter(|&i| view.op(i) == op).count()
    }

    /// Builds a simple closure body `fn(x: i64) -> i64 { x * mul + add }`.
    fn build_affine_callee<A: Allocator + Copy>(mul: u128, add: u128, alloc: A) -> Func<A> {
        let mut b = Builder::<A, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let km = b.iconst(Ty::I64, mul);
        let ka = b.iconst(Ty::I64, add);
        let prod = b.binary(Op::Mul, Flags::NONE, x, km);
        let res = b.binary(Op::Add, Flags::NONE, prod, ka);
        b.ret(&[res]);
        b.finish_checked().unwrap()
    }

    /// Builds a void closure body `fn(dst: ptr, x: i64) { *dst = x + delta }`.
    fn build_void_store_callee<A: Allocator + Copy>(delta: u128, alloc: A) -> Func<A> {
        let mut b = Builder::<A, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[],
        );
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let dst = b.param(Ty::PTR);
        let x = b.param(Ty::I64);
        let d = b.iconst(Ty::I64, delta);
        let v = b.binary(Op::Add, Flags::NONE, x, d);
        b.store(Flags::NONE, v, dst, 0, MemAttrs::aligned(3));
        b.ret(&[]);
        b.finish_checked().unwrap()
    }

    struct ClosureProg<A: Allocator> {
        refs: [(RefId, BodyId); 4],
        bodies: [Func<A>; 4],
    }

    impl<A: Allocator> Bodies for ClosureProg<A> {
        fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
            if from != CALLER_ID {
                return None;
            }
            for (i, &(r, id)) in self.refs.iter().enumerate() {
                if r == reference {
                    return Some((id, self.bodies[i].view()));
                }
            }
            None
        }

        fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
            if from != CALLER_ID {
                return None;
            }
            for &(r, id) in &self.refs {
                if r == reference {
                    return Some(Target::Func(id));
                }
            }
            None
        }

        fn datum(&self, _id: DatumId) -> Option<Datum<'_>> {
            None
        }

        fn body(&self, id: BodyId) -> Option<View<'_>> {
            for (i, &(_, bid)) in self.refs.iter().enumerate() {
                if bid == id {
                    return Some(self.bodies[i].view());
                }
            }
            None
        }
    }

    /// 1-target closed-world devirtualization: `CallIndirect` becomes direct `Op::Call` with
    /// zero branches and zero new blocks!
    #[test]
    fn defunc_single_target_devirtualizes_to_direct_call_zero_branch() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let r0 = b.reference(RefKind::Func, 0);
        let fp = b.func_addr(r0);
        let call_v = b.call_indirect(Flags::NONE, fp, sig, &[x]);
        b.ret(&[call_v]);
        let orig = b.finish_checked().unwrap();

        let prog = ClosureProg {
            refs: [(r0, C0_ID), (RefId(99), C1_ID), (RefId(98), C2_ID), (RefId(97), C3_ID)],
            bodies: [
                build_affine_callee(3, 7, alloc),
                build_affine_callee(5, 1, alloc),
                build_affine_callee(7, 2, alloc),
                build_affine_callee(11, 3, alloc),
            ],
        };

        let cands = [r0];
        let site = DefuncSite::from_callee_set(call_v.0, sig, &cands);
        let (opt, stats) = defunctionalize(orig.view(), &[site], alloc).unwrap();

        assert_eq!(stats.sites_devirt_direct, 1);
        assert_eq!(stats.sites_defunctionalized, 0);
        assert_eq!(stats.indirect_calls_eliminated, 1);
        assert_eq!(count_op(opt.view(), Op::CallIndirect), 0);
        assert_eq!(count_op(opt.view(), Op::Call), 1);
        assert_eq!(count_op(opt.view(), Op::Switch), 0);
        assert_eq!(opt.view().blocks(), orig.view().blocks());

        for xv in [0u128, 1, 17, 1000] {
            let before =
                eval::run_calls_in(orig.view(), CALLER_ID, &[Val::Int(xv)], FUEL, &prog, alloc)
                    .unwrap();
            let after =
                eval::run_calls_in(opt.view(), CALLER_ID, &[Val::Int(xv)], FUEL, &prog, alloc)
                    .unwrap();
            assert_eq!(before, after);
            assert_eq!(after, Outcome::<TestHeap>::Returned(vals![Val::Int(xv * 3 + 7)]));
        }
    }

    /// K=4 closed-set defunctionalization into a dense `Op::Switch` (both `Trap` and
    /// `LastCandidate` default policies + automatic closed-set discovery via `defunctionalize_auto`).
    #[test]
    fn defunc_k_target_closed_set_emits_dense_switch_with_eval_equivalence() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let caller_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I32), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        let callee_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(caller_sig);

        let entry = b.create_block(BlockKind::Normal);
        let b0 = b.create_block(BlockKind::Normal);
        let b1 = b.create_block(BlockKind::Normal);
        let b2 = b.create_block(BlockKind::Normal);
        let b3 = b.create_block(BlockKind::Normal);
        let call_blk = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let tag = b.param(Ty::I32);
        let x = b.param(Ty::I64);
        let r0 = b.reference(RefKind::Func, 0);
        let r1 = b.reference(RefKind::Func, 1);
        let r2 = b.reference(RefKind::Func, 2);
        let r3 = b.reference(RefKind::Func, 3);
        b.switch(
            tag,
            (b3, &[]),
            &[(0, (b0, &[])), (1, (b1, &[])), (2, (b2, &[]))],
        );

        b.begin(b0);
        let f0 = b.func_addr(r0);
        b.jump((call_blk, &[f0]));

        b.begin(b1);
        let f1 = b.func_addr(r1);
        b.jump((call_blk, &[f1]));

        b.begin(b2);
        let f2 = b.func_addr(r2);
        b.jump((call_blk, &[f2]));

        b.begin(b3);
        let f3 = b.func_addr(r3);
        b.jump((call_blk, &[f3]));

        b.begin(call_blk);
        let fp = b.param(Ty::PTR);
        let call_v = b.call_indirect(Flags::NONE, fp, callee_sig, &[x]);
        let one = b.iconst(Ty::I64, 1);
        let final_v = b.binary(Op::Add, Flags::NONE, call_v, one);
        b.ret(&[final_v]);

        let orig = b.finish_checked().unwrap();
        let prog = ClosureProg {
            refs: [(r0, C0_ID), (r1, C1_ID), (r2, C2_ID), (r3, C3_ID)],
            bodies: [
                build_affine_callee(2, 10, alloc),
                build_affine_callee(3, 20, alloc),
                build_affine_callee(5, 30, alloc),
                build_affine_callee(7, 40, alloc),
            ],
        };

        // 1. Automatic closed-set discovery (`defunctionalize_auto`) traces through `Op::Param`!
        let (opt_auto, stats_auto) =
            defunctionalize_auto(orig.view(), DEFAULT_MAX_AUTO_TARGETS, ClosedDefault::Trap, alloc)
                .unwrap();
        assert_eq!(stats_auto.sites_defunctionalized, 1);
        assert_eq!(stats_auto.indirect_calls_eliminated, 1);
        assert_eq!(stats_auto.direct_calls_emitted, 4);
        assert_eq!(count_op(opt_auto.view(), Op::CallIndirect), 0);
        assert_eq!(count_op(opt_auto.view(), Op::Call), 4);
        assert!(count_op(opt_auto.view(), Op::Switch) >= 2);

        // 2. Explicit `LastCandidate` default policy (zero trap block, zero `CallIndirect`).
        let cands4 = [r0, r1, r2, r3];
        let site_last = DefuncSite::from_callee_set(call_v.0, callee_sig, &cands4)
            .with_default_policy(ClosedDefault::LastCandidate);
        let (opt_last, stats_last) = defunctionalize(orig.view(), &[site_last], alloc).unwrap();
        assert_eq!(stats_last.sites_defunctionalized, 1);
        assert_eq!(count_op(opt_last.view(), Op::CallIndirect), 0);
        assert_eq!(count_op(opt_last.view(), Op::Trap), 0);
        assert_eq!(count_op(opt_last.view(), Op::Call), 4);

        for tag_v in [0u128, 1, 2, 3, 99] {
            for xv in [0u128, 4, 25] {
                let args = [Val::Int(tag_v), Val::Int(xv)];
                let before =
                    eval::run_calls_in(orig.view(), CALLER_ID, &args, FUEL, &prog, alloc).unwrap();
                let after_auto =
                    eval::run_calls_in(opt_auto.view(), CALLER_ID, &args, FUEL, &prog, alloc)
                        .unwrap();
                let after_last =
                    eval::run_calls_in(opt_last.view(), CALLER_ID, &args, FUEL, &prog, alloc)
                        .unwrap();
                assert_eq!(before, after_auto);
                assert_eq!(before, after_last);
            }
        }
    }

    /// Explicit `enum ClosureTag` dispatch (`DefuncSite::with_tag`): switches directly on the
    /// `i8` closure tag without emitting any `FuncAddr` comparison chain, and traps deterministically
    /// with `DEFUNC_INVALID_TAG_TRAP` on an out-of-range tag!
    #[test]
    fn defunc_explicit_tag_dispatch_zero_func_addr_and_traps_invalid_tag() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let caller_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I8), Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        let callee_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(caller_sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let tag = b.param(Ty::I8);
        let fp = b.param(Ty::PTR);
        let x = b.param(Ty::I64);
        let r0 = b.reference(RefKind::Func, 0);
        let r1 = b.reference(RefKind::Func, 1);
        let r2 = b.reference(RefKind::Func, 2);
        let call_v = b.call_indirect(Flags::NONE, fp, callee_sig, &[x]);
        b.ret(&[call_v]);
        let orig = b.finish_checked().unwrap();

        let prog = ClosureProg {
            refs: [(r0, C0_ID), (r1, C1_ID), (r2, C2_ID), (RefId(99), C3_ID)],
            bodies: [
                build_affine_callee(1, 100, alloc),
                build_affine_callee(1, 200, alloc),
                build_affine_callee(1, 300, alloc),
                build_affine_callee(1, 400, alloc),
            ],
        };

        let cands = [r0, r1, r2];
        let site = DefuncSite::with_tag(call_v.0, callee_sig, &cands, tag);
        let (opt, stats) = defunctionalize(orig.view(), &[site], alloc).unwrap();

        assert_eq!(stats.sites_defunctionalized, 1);
        assert_eq!(count_op(opt.view(), Op::CallIndirect), 0);
        assert_eq!(count_op(opt.view(), Op::FuncAddr), 0);
        assert_eq!(count_op(opt.view(), Op::Switch), 1);
        assert_eq!(count_op(opt.view(), Op::Call), 3);

        let dummy_ptr = Val::Ptr { slot: Val::NO_SLOT, offset: 0 };
        for (t, expected) in [(0u128, 107u128), (1, 207), (2, 307)] {
            let res = eval::run_calls_in(
                opt.view(),
                CALLER_ID,
                &[Val::Int(t), dummy_ptr, Val::Int(7)],
                FUEL,
                &prog,
                alloc,
            )
            .unwrap();
            assert_eq!(res, Outcome::<TestHeap>::Returned(vals![Val::Int(expected)]));
        }
        // Out-of-range tag `3` MUST trap deterministically with `DEFUNC_INVALID_TAG_TRAP`.
        let trapped = eval::run_calls_in(
            opt.view(),
            CALLER_ID,
            &[Val::Int(3), dummy_ptr, Val::Int(7)],
            FUEL,
            &prog,
            alloc,
        )
        .unwrap();
        assert_eq!(trapped, Outcome::<TestHeap>::Trapped(Trap::Code(DEFUNC_INVALID_TAG_TRAP)));

        // Two tags share one call arm without renumbering the third tag.
        let dispatch = |candidates: &[RefId], policy| {
            let site = DefuncSite::with_tag(call_v.0, callee_sig, candidates, tag)
                .with_default_policy(policy);
            defunctionalize(orig.view(), &[site], alloc).unwrap().0
        };
        let run = |func: &Func<TestHeap>, t| {
            let args = [Val::Int(t), dummy_ptr, Val::Int(7)];
            eval::run_calls_in(func.view(), CALLER_ID, &args, FUEL, &prog, alloc).unwrap()
        };
        let dup = dispatch(&[r0, r0, r1], ClosedDefault::Trap);
        assert_eq!(count_op(dup.view(), Op::Call), 2);
        for (t, expected) in [(0, 107), (1, 107), (2, 207)] {
            assert_eq!(run(&dup, t), Outcome::Returned(vals![Val::Int(expected)]));
        }
        assert_eq!(run(&dup, 3), trapped);
        let last = dispatch(&[r0, r1, r0], ClosedDefault::LastCandidate);
        assert_eq!(run(&last, 2), Outcome::Returned(vals![Val::Int(107)]));
        let single = dispatch(&[r0, r0], ClosedDefault::Trap);
        assert_eq!(run(&single, 2), trapped);
        let fallback = dispatch(&[r0], ClosedDefault::ColdIndirectFallback);
        assert_eq!(count_op(fallback.view(), Op::Switch), 1);
        assert_eq!(count_op(fallback.view(), Op::CallIndirect), 1);

        // i8 can encode exactly 256 distinct tag indices, even with a single unique arm.
        let full = dispatch(&[r0; 256], ClosedDefault::Trap);
        assert_eq!(run(&full, 255), Outcome::Returned(vals![Val::Int(107)]));
        let refused = dispatch(&[r0; 257], ClosedDefault::Trap);
        assert_eq!(count_op(refused.view(), Op::CallIndirect), 1);
        assert_eq!(count_op(refused.view(), Op::Switch), 0);
    }

    #[test]
    fn defunc_batches_two_splits_and_a_direct_call_in_one_block() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let caller = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I1), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(caller);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let cond = b.param(Ty::I1);
        let x = b.param(Ty::I64);
        let r0 = b.reference(RefKind::Func, 0);
        let r1 = b.reference(RefKind::Func, 1);
        let f0 = b.func_addr(r0);
        let f1 = b.func_addr(r1);
        let fp = b.select(Flags::NONE, cond, f0, f1);
        let first = b.call_indirect(Flags::NONE, fp, sig, &[x]);
        let middle = b.call_indirect(Flags::NONE, f0, sig, &[first]);
        let last = b.call_indirect(Flags::NONE, fp, sig, &[middle]);
        b.ret(&[last]);
        let orig = b.finish_checked().unwrap();
        let (opt, stats) = defunctionalize_auto(orig.view(), 2, ClosedDefault::Trap, alloc).unwrap();
        assert_eq!(stats.sites_defunctionalized, 2);
        assert_eq!(stats.sites_devirt_direct, 1);
        assert_eq!(count_op(opt.view(), Op::CallIndirect), 0);
        let prog = ClosureProg {
            refs: [(r0, C0_ID), (r1, C1_ID), (RefId(98), C2_ID), (RefId(99), C3_ID)],
            bodies: [
                build_affine_callee(2, 1, alloc),
                build_affine_callee(3, 5, alloc),
                build_affine_callee(7, 2, alloc),
                build_affine_callee(11, 3, alloc),
            ],
        };
        for cond in [0u128, 1] {
            let args = [Val::Int(cond), Val::Int(7)];
            let run = |func: &Func<TestHeap>| {
                eval::run_calls_in(func.view(), CALLER_ID, &args, FUEL, &prog, alloc).unwrap()
            };
            assert_eq!(run(&orig), run(&opt));
        }
        let (limited, _) = defunctionalize_auto(orig.view(), 1, ClosedDefault::Trap, alloc).unwrap();
        assert_eq!(count_op(limited.view(), Op::CallIndirect), 2);
    }

    #[test]
    fn defunc_remaps_explicit_tag_defined_after_another_split_in_layout_order() {
        let alloc = TestHeap;
        let mut b = Builder::<TestHeap, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let consumer = b.create_block(BlockKind::Normal);
        let producer = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let r0 = b.reference(RefKind::Func, 0);
        let r1 = b.reference(RefKind::Func, 1);
        let f0 = b.func_addr(r0);
        let f1 = b.func_addr(r1);
        let zero = b.iconst(Ty::I32, 0);
        b.jump((producer, &[]));
        b.begin(consumer);
        let result = b.call_indirect(Flags::NONE, f1, sig, &[x]);
        b.ret(&[result]);
        b.begin(producer);
        let first = b.call_indirect(Flags::NONE, f0, sig, &[x]);
        let one = b.iconst(Ty::I32, 1);
        b.jump((consumer, &[]));
        let orig = b.finish_checked().unwrap();
        assert!(result.0 < first.0 && first.0 < one.0);
        let cands = [r0, r1];
        let sites = [
            DefuncSite::with_tag(result.0, sig, &cands, one),
            DefuncSite::with_tag(first.0, sig, &cands, zero),
        ];
        let (opt, stats) = defunctionalize(orig.view(), &sites, alloc).unwrap();
        assert_eq!(stats.sites_defunctionalized, 2);
        let prog = ClosureProg {
            refs: [(r0, C0_ID), (r1, C1_ID), (RefId(98), C2_ID), (RefId(99), C3_ID)],
            bodies: [
                build_affine_callee(1, 100, alloc),
                build_affine_callee(1, 200, alloc),
                build_affine_callee(1, 300, alloc),
                build_affine_callee(1, 400, alloc),
            ],
        };
        // Tag 1 is outside the singleton set. Only the original indirect call reaches r1.
        let singleton = [r0];
        let fallback_sites = [
            DefuncSite::with_tag(result.0, sig, &singleton, one)
                .with_default_policy(ClosedDefault::ColdIndirectFallback),
            sites[1],
        ];
        let (fallback, _) = defunctionalize(orig.view(), &fallback_sites, alloc).unwrap();
        assert_eq!(count_op(fallback.view(), Op::Switch), 2);
        assert_eq!(count_op(fallback.view(), Op::CallIndirect), 1);
        for func in [&orig, &opt, &fallback] {
            let out = eval::run_calls_in(func.view(), CALLER_ID, &[Val::Int(7)], FUEL, &prog, alloc)
                .unwrap();
            assert_eq!(out, Outcome::<TestHeap>::Returned(vals![Val::Int(207)]));
        }
    }

    /// Void-return `CallIndirect` (`ret_ty == Ty::NONE`) + zero-leak `Counting` verification!
    #[test]
    fn defunc_void_callee_and_zero_leaks_under_counting_allocator() {
        let counting = Counting::new(TestHeap);
        {
            let mut b = Builder::<&Counting<TestHeap>, Full>::new_in(64, &counting);
            let caller_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I1), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            let callee_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[],
            );
            b.set_signature(caller_sig);
            let slot = b.slot(8, 3, crate::func::SlotKind::Temp);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let cond = b.param(Ty::I1);
            let x = b.param(Ty::I64);
            let r0 = b.reference(RefKind::Func, 0);
            let r1 = b.reference(RefKind::Func, 1);
            let f0 = b.func_addr(r0);
            let f1 = b.func_addr(r1);
            let fp = b.select(Flags::NONE, cond, f0, f1);
            let ptr = b.slot_addr(slot);
            b.call_indirect(Flags::NONE, fp, callee_sig, &[ptr, x]);
            let loaded = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::aligned(3));
            b.ret(&[loaded]);
            let orig = b.finish_checked().unwrap();

            let prog = ClosureProg {
                refs: [(r0, C0_ID), (r1, C1_ID), (RefId(98), C2_ID), (RefId(97), C3_ID)],
                bodies: [
                    build_void_store_callee(11, &counting),
                    build_void_store_callee(22, &counting),
                    build_void_store_callee(33, &counting),
                    build_void_store_callee(44, &counting),
                ],
            };

            let (opt, stats) = defunctionalize_auto(
                orig.view(),
                DEFAULT_MAX_AUTO_TARGETS,
                ClosedDefault::Trap,
                &counting,
            )
            .unwrap();
            assert_eq!(stats.sites_defunctionalized, 1);
            assert_eq!(count_op(opt.view(), Op::CallIndirect), 0);
            assert_eq!(count_op(opt.view(), Op::Call), 2);

            for c in [0u128, 1] {
                for xv in [0u128, 5, 100] {
                    let args = [Val::Int(c), Val::Int(xv)];
                    let before =
                        eval::run_calls_in(orig.view(), CALLER_ID, &args, FUEL, &prog, &counting)
                            .unwrap();
                    let after =
                        eval::run_calls_in(opt.view(), CALLER_ID, &args, FUEL, &prog, &counting)
                            .unwrap();
                    assert!(before == after);
                }
            }
        }
        counting.assert_empty();
    }
}
