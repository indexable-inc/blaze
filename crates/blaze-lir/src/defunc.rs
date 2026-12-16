//! Whole-Program Defunctionalization over `blaze-lir` (`blaze_lir::defunc`).
//!
//! Converts closed sets of indirect function/closure calls (`Op::CallIndirect` arising from
//! closure captures, function-pointer tables, or closed-world `dyn Trait` dispatch) into:
//! - **1-target devirtualization without an explicit tag:** direct `Op::Call` with zero branches and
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

use blaze_own::Vec;

use crate::{
    Block, Flags, Func, IntCond, Op, Ty, Value, View,
    func::{BlockKind, RefId, RefKind, SigId},
    op::{Field, Layout},
    simplify::{
        SimplifyError,
        dce::{
            EmitVal, NONE, ValFixup, apply_val_fixups, copy_remapped_with_fixups, filled,
            push_emit_val,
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
fn set_at<T>(slice: &mut [T], idx: usize, val: T) {
    if let Some(slot) = slice.get_mut(idx) {
        *slot = val;
    }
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
/// Sites are processed in descending `call_inst` order. A dominating tag can still be
/// laid out after a split, so carry both instruction indices through each rewrite.
pub fn defunctionalize<A: Allocator + Copy>(
    view: View<'_>,
    sites: &[DefuncSite<'_>],
    alloc: A,
) -> Result<(Func<A>, DefuncStats), SimplifyError> {
    if sites.is_empty() {
        return Ok((view.to_func_in(alloc), DefuncStats::default()));
    }

    // First occurrence wins for duplicate sites. Pop the highest instruction first.
    let mut pending = Vec::with_capacity_in(sites.len(), alloc);
    for (i, &site) in sites.iter().enumerate() {
        pending.push((i, site));
    }
    pending.sort_unstable_by(|(i, a), (j, b)| {
        a.call_inst.cmp(&b.call_inst).then_with(|| i.cmp(j))
    });
    pending.dedup_by_key(|(_, site)| site.call_inst);

    let mut cur = view.to_func_in(alloc);
    let mut stats = DefuncStats::default();
    while let Some((_, site)) = pending.pop() {
        stats.sites_analyzed = stats.sites_analyzed.saturating_add(1);

        if let Some(Rewrite { next, stats: site_stats, val_map }) =
            defunc_one(cur.view(), site, alloc)?
        {
            if let Some(map) = val_map {
                for (_, later) in pending.iter_mut() {
                    later.call_inst = at(&map, to_idx(later.call_inst), NONE);
                    later.tag = later.tag.map(|v| Value(at(&map, v.index(), NONE)));
                }
            }
            cur = next;
            stats.sites_devirt_direct =
                stats.sites_devirt_direct.saturating_add(site_stats.sites_devirt_direct);
            stats.sites_defunctionalized =
                stats.sites_defunctionalized.saturating_add(site_stats.sites_defunctionalized);
            stats.indirect_calls_eliminated = stats
                .indirect_calls_eliminated
                .saturating_add(site_stats.indirect_calls_eliminated);
            stats.direct_calls_emitted =
                stats.direct_calls_emitted.saturating_add(site_stats.direct_calls_emitted);
            stats.switch_arms_emitted =
                stats.switch_arms_emitted.saturating_add(site_stats.switch_arms_emitted);
        }
    }

    Ok((cur, stats))
}

/// Automatically discovers all provably closed `Op::CallIndirect` sites in `view` (whose callee
/// pointer traces purely to `Op::FuncAddr` leaves through `Freeze`, `Select`, and CFG block
/// `Op::Param`s) and defunctionalizes them into direct `Op::Call` or dense `Op::Switch`.
pub fn defunctionalize_auto<A: Allocator + Copy>(
    view: View<'_>,
    max_targets: u32,
    default_policy: ClosedDefault,
    alloc: A,
) -> Result<(Func<A>, DefuncStats), SimplifyError> {
    let cap = to_idx(max_targets.max(1));
    let mut cur = view.to_func_in(alloc);
    let mut total = DefuncStats::default();

    // Collect `CallIndirect` indices descending so rewriting higher indices never shifts lower ones.
    let mut call_sites: Vec<u32, A> = Vec::new_in(alloc);
    for inst in (0..view.len()).rev() {
        if view.op(inst) == Op::CallIndirect {
            call_sites.push(u32_of(inst));
        }
    }
    if call_sites.is_empty() {
        return Ok((cur, total));
    }

    let mut cands: Vec<RefId, A> = Vec::new_in(alloc);
    for call_inst in call_sites {
        total.sites_analyzed = total.sites_analyzed.saturating_add(1);
        cands.clear();
        let Some(sig) = discover_closed_callees(&cur.view(), to_idx(call_inst), cap, &mut cands, alloc)
        else {
            continue;
        };
        let site = DefuncSite {
            call_inst,
            sig,
            candidates: cands.as_slice(),
            tag: None,
            default_policy,
        };
        if let Some(Rewrite { next, stats: s, .. }) = defunc_one(cur.view(), site, alloc)? {
            cur = next;
            total.sites_devirt_direct =
                total.sites_devirt_direct.saturating_add(s.sites_devirt_direct);
            total.sites_defunctionalized =
                total.sites_defunctionalized.saturating_add(s.sites_defunctionalized);
            total.indirect_calls_eliminated =
                total.indirect_calls_eliminated.saturating_add(s.indirect_calls_eliminated);
            total.direct_calls_emitted =
                total.direct_calls_emitted.saturating_add(s.direct_calls_emitted);
            total.switch_arms_emitted =
                total.switch_arms_emitted.saturating_add(s.switch_arms_emitted);
        }
    }

    Ok((cur, total))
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
    if call_inst >= view.len() || view.op(call_inst) != Op::CallIndirect {
        return None;
    }
    let extra_at = to_idx(at(view.data, call_inst, 0));
    let fp_val = *view.extra.get(extra_at)?;
    let sig_id = SigId(*view.extra.get(extra_at.checked_add(1)?)?);

    // O(1) zero-allocation fast path: most `CallIndirect` sites load a vtable slot or read an
    // opaque parameter, or point directly at a single `FuncAddr`.
    let fp_idx = to_idx(fp_val);
    if fp_idx >= view.len() || max_targets == 0 {
        return None;
    }
    match view.op(fp_idx) {
        Op::FuncAddr => {
            let r = RefId(at(view.data, fp_idx, NONE));
            if !is_valid_func_ref(view, r) {
                return None;
            }
            if !out_callees.contains(&r) {
                if out_callees.len() >= max_targets {
                    return None;
                }
                out_callees.push(r);
            }
            out_callees.sort_unstable();
            return Some(sig_id);
        }
        Op::Freeze | Op::Select | Op::Param => {}
        _ => return None,
    }

    let blocks = view.blocks();
    // Lazily populated only if the backward trace actually encounters an `Op::Param`.
    let mut inst_block: Vec<u32, A> = Vec::new_in(alloc);
    let mut pred_head: Vec<u32, A> = Vec::new_in(alloc);
    let mut pred_edges: Vec<(u32, u32), A> = Vec::new_in(alloc);

    let mut discovered = filled(view.refs.len(), false, &alloc);
    for r in out_callees.iter() {
        set_at(&mut discovered, r.index(), true);
    }
    let mut visited = filled(view.len(), false, &alloc);
    let mut work: Vec<u32, A> = Vec::with_capacity_in(16, alloc);
    work.push(fp_val);
    let mut steps = 0usize;
    let step_budget = view.len().saturating_mul(2).max(64);

    while let Some(v) = work.pop() {
        steps = steps.saturating_add(1);
        if steps > step_budget {
            return None;
        }
        let vi = to_idx(v);
        if vi >= view.len() {
            return None;
        }
        if at(&visited, vi, false) {
            continue;
        }
        set_at(&mut visited, vi, true);

        match view.op(vi) {
            Op::FuncAddr => {
                let r = RefId(at(view.data, vi, NONE));
                if !is_valid_func_ref(view, r) {
                    return None;
                }
                if !at(&discovered, r.index(), false) {
                    set_at(&mut discovered, r.index(), true);
                    if out_callees.len() >= max_targets {
                        return None;
                    }
                    out_callees.push(r);
                }
            }
            Op::Freeze => {
                let inner = at(view.data, vi, NONE);
                work.push(inner);
            }
            Op::Select => {
                let s_at = to_idx(at(view.data, vi, 0));
                let t_val = *view.extra.get(s_at.checked_add(1)?)?;
                let f_val = *view.extra.get(s_at.checked_add(2)?)?;
                work.push(t_val);
                work.push(f_val);
            }
            Op::Param => {
                if vi < view.params(Block(0)).end {
                    // Entry block parameters are unknown external inputs; reject before
                    // allocating `inst_block` or scanning terminators for predecessor edges.
                    return None;
                }
                if inst_block.is_empty() {
                    inst_block = filled(view.len(), NONE, &alloc);
                    for blk in 0..blocks {
                        let range = view.block(Block(u32_of(blk)));
                        for inst in range {
                            set_at(&mut inst_block, inst, u32_of(blk));
                        }
                    }
                    pred_head = filled(blocks, NONE, &alloc);
                    pred_edges.reserve(blocks.saturating_mul(2));
                    for pb in (0..blocks).rev() {
                        let pb_u32 = u32_of(pb);
                        crate::cfg::for_each_succ(view, pb_u32, |succ| {
                            let si = to_idx(succ);
                            if si < blocks {
                                let prev = at(&pred_head, si, NONE);
                                if prev == NONE
                                    || pred_edges.get(to_idx(prev)).is_none_or(|&(p, _)| p != pb_u32)
                                {
                                    let edge_idx = u32_of(pred_edges.len());
                                    pred_edges.push((pb_u32, prev));
                                    set_at(&mut pred_head, si, edge_idx);
                                }
                            }
                        });
                    }
                }
                let b = at(&inst_block, vi, NONE);
                if b == NONE || b == 0 {
                    // Entry block parameters are unknown external inputs.
                    return None;
                }
                let b_range = view.block(Block(b));
                let param_ordinal = vi.checked_sub(b_range.start)?;
                let mut found_pred = false;
                let mut all_targets_ok = true;
                let mut edge_cur = at(&pred_head, to_idx(b), NONE);
                while edge_cur != NONE {
                    let Some(&(pred_b, next_edge)) = pred_edges.get(to_idx(edge_cur)) else {
                        break;
                    };
                    let term = view.terminator(Block(pred_b));
                    if !collect_incoming_param_args(
                        view,
                        term,
                        b,
                        param_ordinal,
                        &mut work,
                        &mut found_pred,
                    ) {
                        all_targets_ok = false;
                        break;
                    }
                    edge_cur = next_edge;
                }
                if !all_targets_ok || !found_pred {
                    return None;
                }
            }
            _ => return None,
        }
    }

    if out_callees.is_empty() {
        return None;
    }
    out_callees.sort_unstable();
    Some(sig_id)
}

/// Inspects terminator `term` for any edge targeting `dst_blk`: pushes the `param_ordinal`-th
/// block argument onto `work`. Returns `false` if a non-argument edge targets `dst_blk`.
fn collect_incoming_param_args<A: Allocator>(
    view: &View<'_>,
    term: usize,
    dst_blk: u32,
    param_ordinal: usize,
    work: &mut Vec<u32, A>,
    found_pred: &mut bool,
) -> bool {
    let fields = match view.op(term).info().layout {
        Layout::Data(Field::Block) => {
            return at(view.data, term, NONE) != dst_blk;
        }
        Layout::Extra(fields) => fields,
        _ => return true,
    };

    let words = view.extra;
    let mut cursor = to_idx(at(view.data, term, 0));
    let mut scrutinee: Option<u32> = None;

    for &field in fields {
        match field {
            Field::Value => {
                scrutinee = words.get(cursor).copied();
                cursor = cursor.saturating_add(1);
            }
            Field::Block => {
                if at(words, cursor, NONE) == dst_blk {
                    return false;
                }
                cursor = cursor.saturating_add(1);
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
            | Field::Asm => cursor = cursor.saturating_add(1),
            Field::Target => {
                let target_blk = at(words, cursor, NONE);
                let n = to_idx(at(words, cursor.saturating_add(1), 0));
                if target_blk == dst_blk {
                    if param_ordinal >= n {
                        return false;
                    }
                    let arg = at(words, cursor.saturating_add(2).saturating_add(param_ordinal), NONE);
                    work.push(arg);
                    *found_pred = true;
                }
                cursor = cursor.saturating_add(2).saturating_add(n);
            }
            Field::Values | Field::Mask => {
                let n = to_idx(at(words, cursor, 0));
                cursor = cursor.saturating_add(1).saturating_add(n);
            }
            Field::Blocks => {
                let n = to_idx(at(words, cursor, 0));
                for k in 0..n {
                    if at(words, cursor.saturating_add(1).saturating_add(k), NONE) == dst_blk {
                        return false;
                    }
                }
                cursor = cursor.saturating_add(1).saturating_add(n);
            }
            Field::Const => {
                let w = to_idx(Ty(at(view.tys, term, 0)).const_words());
                cursor = cursor.saturating_add(w);
            }
            Field::Cases => {
                let width = scrutinee
                    .map_or(0, |s| to_idx(Ty(at(view.tys, to_idx(s), 0)).const_words()));
                let count = to_idx(at(words, cursor, 0));
                cursor = cursor.saturating_add(1);
                for _ in 0..count {
                    cursor = cursor.saturating_add(width);
                    let target_blk = at(words, cursor, NONE);
                    let n = to_idx(at(words, cursor.saturating_add(1), 0));
                    if target_blk == dst_blk {
                        if param_ordinal >= n {
                            return false;
                        }
                        let arg =
                            at(words, cursor.saturating_add(2).saturating_add(param_ordinal), NONE);
                        work.push(arg);
                        *found_pred = true;
                    }
                    cursor = cursor.saturating_add(2).saturating_add(n);
                }
            }
        }
    }
    true
}

struct Rewrite<A: Allocator> {
    next: Func<A>,
    stats: DefuncStats,
    /// Present exactly when dispatch split a block and renumbered instructions.
    val_map: Option<Vec<u32, A>>,
}

/// Defunctionalizes a single `Op::CallIndirect` site.
fn defunc_one<A: Allocator + Copy>(
    view: View<'_>,
    site: DefuncSite<'_>,
    alloc: A,
) -> Result<Option<Rewrite<A>>, SimplifyError> {
    let ci = to_idx(site.call_inst);
    if ci >= view.len() || view.op(ci) != Op::CallIndirect {
        return Ok(None);
    }

    // Explicit tags name positions in the original candidate list, including duplicates.
    let explicit_tag_ty = if let Some(tag) = site.tag {
        if tag.index() >= view.len() || u32::try_from(site.candidates.len()).is_err() {
            return Ok(None);
        }
        let ty = view.ty(tag);
        if !ty.is_scalar() || !ty.is_int() {
            return Ok(None);
        }
        let bits = ty.bits(view.head.ptr_bits);
        if bits < 32 && site.candidates.len() > (1usize << bits) {
            return Ok(None);
        }
        Some((tag, ty))
    } else {
        None
    };
    // Deduplicate arm bodies only. Pointer-derived tags are already dense over unique refs.
    let mut cands: Vec<RefId, A> = Vec::with_capacity_in(site.candidates.len(), alloc);
    let mut arm_by_ref = Vec::new_in(alloc);
    if let &[only] = site.candidates {
        if !is_valid_func_ref(&view, only) {
            return Ok(None);
        }
        cands.push(only);
    } else if !site.candidates.is_empty() {
        arm_by_ref = filled(view.refs.len(), NONE, &alloc);
        for &r in site.candidates {
            if !is_valid_func_ref(&view, r) {
                return Ok(None);
            }
            let arm = &mut arm_by_ref[r.index()];
            if *arm == NONE {
                *arm = u32_of(cands.len());
                cands.push(r);
            }
        }
    }
    if cands.is_empty() {
        return Ok(None);
    }

    // Validate signature & argument slice of `CallIndirect`.
    let extra_at = to_idx(at(view.data, ci, 0));
    let Some(&fp_val) = view.extra.get(extra_at) else {
        return Ok(None);
    };
    let Some(&sig_word) = view.extra.get(extra_at.saturating_add(1)) else {
        return Ok(None);
    };
    if SigId(sig_word) != site.sig {
        return Ok(None);
    }
    let Some(&argc_u32) = view.extra.get(extra_at.saturating_add(2)) else {
        return Ok(None);
    };
    let argc = to_idx(argc_u32);
    let args_start = extra_at.saturating_add(3);
    let Some(args_end) = args_start.checked_add(argc) else {
        return Ok(None);
    };
    if args_end > view.extra.len() {
        return Ok(None);
    }

    // Fast path 1: `K == 1` -> zero-branch direct `Op::Call` devirtualization in place!
    // `Op::CallIndirect` and `Op::Call` share identical `extra` layout length
    // (`[fn_ptr|callee_ref, sig_id, argc, args...]`).
    if cands.len() == 1 && site.tag.is_none() {
        let mut func = view.to_func_in(alloc);
        set_at(&mut func.extra, extra_at, cands[0].0);
        set_at(&mut func.ops, ci, Op::Call.to_byte());
        verify::verify_in(func.view(), alloc).map_err(SimplifyError::Verify)?;
        let stats = DefuncStats {
            sites_analyzed: 0,
            sites_devirt_direct: 1,
            sites_defunctionalized: 0,
            indirect_calls_eliminated: 1,
            direct_calls_emitted: 1,
            switch_arms_emitted: 0,
        };
        return Ok(Some(Rewrite { next: func, stats, val_map: None }));
    }

    // Locate the block containing `ci`.
    let blocks = view.blocks();
    let mut split_blk = None;
    for b in 0..blocks {
        let r = view.block(Block(u32_of(b)));
        if ci >= r.start && ci < r.end {
            split_blk = Some(b);
            break;
        }
    }
    let Some(split_b) = split_blk else {
        return Ok(None);
    };

    let ret_ty = Ty(at(view.tys, ci, 0));
    let call_flags = Flags(at(view.flags, ci, 0));
    let k_count = cands.len();
    let tag_count = if site.tag.is_some() { site.candidates.len() } else { k_count };
    let arm_for = |tag: usize| {
        if site.tag.is_some() && site.candidates.len() > 1 {
            arm_by_ref[site.candidates[tag].index()]
        } else {
            u32_of(tag)
        }
    };
    let has_separate_default = !matches!(site.default_policy, ClosedDefault::LastCandidate);
    // New blocks inserted right after `split_b`:
    //   `split_b + 1 .. split_b + 1 + k_count`: direct `Op::Call` arms `0..K`
    //   optional `default_blk` (for `Trap` or `ColdIndirectFallback`)
    //   `merge_blk` (tail of `split_b` after `ci`)
    let extra_blks = k_count
        .saturating_add(usize::from(has_separate_default))
        .saturating_add(1);
    let first_arm_blk = u32_of(split_b.saturating_add(1));
    let default_blk = if has_separate_default {
        u32_of(split_b.saturating_add(1).saturating_add(k_count))
    } else {
        first_arm_blk.saturating_add(arm_for(tag_count - 1))
    };
    let merge_blk = u32_of(split_b.saturating_add(extra_blks));

    let mut blk_map: Vec<u32, A> = Vec::with_capacity_in(blocks, alloc);
    for b in 0..blocks {
        if b <= split_b {
            blk_map.push(u32_of(b));
        } else {
            blk_map.push(u32_of(b.saturating_add(extra_blks)));
        }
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

    let mut val_map = filled(view.len(), NONE, &alloc);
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

    for b in 0..blocks {
        func.block_starts.push(u32_of(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b, 0));
        let range = view.block(Block(u32_of(b)));

        if b != split_b {
            for inst in range {
                let mapped = copy_remapped_with_fixups(
                    &view,
                    inst,
                    &val_map,
                    Some(&blk_map),
                    &mut func,
                    &mut fixups,
                );
                set_at(&mut val_map, inst, mapped);
            }
            continue;
        }

        // Emit instructions strictly before `ci` in `split_b`.
        for inst in range.start..ci {
            let mapped = copy_remapped_with_fixups(
                &view,
                inst,
                &val_map,
                Some(&blk_map),
                &mut func,
                &mut fixups,
            );
            set_at(&mut val_map, inst, mapped);
        }

        let loc = at(view.locs, ci, 0);
        let fp_emit = EmitVal::resolve(&val_map, fp_val);
        let mut args_emit: Vec<EmitVal, A> = Vec::with_capacity_in(argc, alloc);
        for k in 0..argc {
            let old_arg = at(view.extra, args_start.saturating_add(k), 0);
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

        // Emit dense `Op::Switch(scrutinee, default_blk(), cases)` terminating `split_b`!
        let explicit_cases = if has_separate_default {
            tag_count
        } else {
            tag_count - 1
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
            func.extra.push(first_arm_blk.saturating_add(arm_for(k)));
            func.extra.push(0);
        }
        push_inst(&mut func, Op::Switch, Flags::NONE, Ty::NONE, sw_extra, loc);

        // Emit `K` direct `Op::Call` arms (`arm_0 .. arm_{K-1}`)!
        for &callee in &cands {
            func.block_starts.push(u32_of(func.ops.len()));
            func.block_kinds.push(BlockKind::Normal.to_byte());
            let call_extra = u32_of(func.extra.len());
            func.extra.push(callee.0);
            func.extra.push(site.sig.0);
            func.extra.push(argc_u32);
            for &a in &args_emit {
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
                for &a in &args_emit {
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

        // Emit `merge_blk`: receives the call result via `Op::Param` and runs the rest of `split_b`.
        func.block_starts.push(u32_of(func.ops.len()));
        func.block_kinds.push(BlockKind::Normal.to_byte());
        if ret_ty != Ty::NONE {
            let merged_val = push_inst(&mut func, Op::Param, Flags::NONE, ret_ty, 0, loc);
            set_at(&mut val_map, ci, merged_val);
        }
        for inst in ci.saturating_add(1)..range.end {
            let mapped = copy_remapped_with_fixups(
                &view,
                inst,
                &val_map,
                Some(&blk_map),
                &mut func,
                &mut fixups,
            );
            set_at(&mut val_map, inst, mapped);
        }
    }

    apply_val_fixups(&mut func, &val_map, &fixups, "an unresolved defunc value fixup")?;
    verify::verify_in(func.view(), alloc).map_err(SimplifyError::Verify)?;

    let eliminated_indirect = !matches!(site.default_policy, ClosedDefault::ColdIndirectFallback);
    let stats = DefuncStats {
        sites_analyzed: 0,
        sites_devirt_direct: 0,
        sites_defunctionalized: 1,
        indirect_calls_eliminated: u32::from(eliminated_indirect),
        direct_calls_emitted: u32_of(k_count),
        switch_arms_emitted: u32_of(k_count),
    };
    Ok(Some(Rewrite { next: func, stats, val_map: Some(val_map) }))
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
