//! Cross-function bottom-up ThinLTO & JIT tier-up planning over LIR modules.
//!
//! Given a module of `(BodyId, Func)` bodies and a PGO profile ([`crate::pgo::PgoSiteTable`] or
//! any [`SiteWeights`]):
//! 1. Builds the intra-module direct call graph in CSR form and condenses it with deterministic
//!    **iterative Tarjan SCC** into reverse topological (bottom-up) order so every callee SCC is
//!    optimized before its callers.
//! 2. For each SCC, runs pre-inline intra-procedural simplification
//!    (`scalar_replace -> propagate -> dead`), computes and caches [`FnSummary`], runs PGO-guided
//!    priority inlining ([`crate::inline::inline_guided_with_cache`]), and when sites were spliced
//!    runs a post-inline `scalar_replace -> propagate -> dead` pass so `SlotAddr` arguments and
//!    constant parameters fold across function boundaries.
//! 3. Produces [`ModuleLto`] carrying updated [`FnSummary`] digests (for ThinLTO early cutoff)
//!    and [`advise_jit_tier_up`] candidates ranked for atomic live patching (`blaze-inproc`).
//!
//! Pure sans-IO, `#![forbid(unsafe_code)]`, explicit allocator only.

use alloc::vec::Vec;
use core::alloc::Allocator;

use blaze_hash::{FixedState, Map, MapOpts, Set, SetOpts};
use blaze_own::{Alloc, Erased, SharedAlloc, Vec as OwnVec};

use crate::{
    Block, Flags, Op, Ty, View,
    body::{Bodies, BodyId, Datum, DatumId, Target},
    defunc::{ClosedDefault, DEFAULT_MAX_AUTO_TARGETS, DefuncSite, defunctionalize, defunctionalize_auto},
    fastpath::{FastpathOpts, FastpathSplitRecord, split_leaf_fastpaths},
    func::{FnAttrs, Func, RefId, RefKind, RefRec, SigId},
    inline::{
        ImportedRef, InlineError, InlinePolicy, SiteWeights, SummaryLookup,
        inline_guided_with_base_cache, inline_guided_with_cache,
    },
    pgo::{IndirectSiteEntry, PgoSiteTable},
    simplify::{
        AegraphOpts, AllocRole, EscapeSummary, IndirectTarget, RegBudget, SimplifyError, SsaRegPlan,
        SuperoptOpts, aegraph_optimize, apply_semantic_proofs_auto, auto_vectorize_loops, dead,
        devirt::{
            DirectTarget, direct_devirt, find_direct_func_addr_site, find_vtable_load_base,
            sig_fingerprint,
        },
        HeapFwdCallRole, eliminate_redundant_checks, forward_readonly_heap_clones, fuse_streams,
        hoist_loop_invariants, if_convert, reduce_mod_ivs,
        memssa::{optimize_memssa, scalarize_small_memops}, plan_opportunistic_inlining,
        plan_ssa_regalloc, promote_heap_to_stack, propagate, rewrite_local_aos_to_soa,
        scalar_replace, schedule_dag, slp_vectorize, speculative_devirt,
        superopt_a64, tail_duplicate_dispatch, thread_jumps, unroll_scalar_loops, unswitch_loops,
        vectorize_memchr_loops,
    },
    summary::FnSummary,
};

/// One function body supplied to [`lto_optimize_module`].
pub struct ModuleBody<A: Allocator> {
    pub id: BodyId,
    pub func: Func<A>,
}

/// Profile offsets belong to the input body. Check each transformation's
/// numbering invariant, including when visiting already-optimized callees.
struct InputSiteWeights<'a, F> {
    input: &'a dyn SiteWeights,
    valid: F,
}

impl<F: Fn(BodyId) -> bool> SiteWeights for InputSiteWeights<'_, F> {
    fn weight(&self, caller: BodyId, site_inst: u32) -> u64 {
        if (self.valid)(caller) {
            self.input.weight(caller, site_inst)
        } else {
            crate::inline::NoWeights.weight(caller, site_inst)
        }
    }
}

/// One optimized function body returned by [`lto_optimize_module`].
pub struct OptimizedBody<A: Allocator> {
    pub id: BodyId,
    pub func: Func<A>,
    /// Summary computed before LTO optimization (for incremental early-cutoff comparison).
    pub prev_summary: FnSummary,
    /// Summary computed after LTO optimization.
    pub summary: FnSummary,
    /// Callee bodies spliced into `func`, sorted and deduplicated.
    pub read: Vec<BodyId, A>,
    /// External references imported from spliced callees into `func.refs`.
    pub imported_refs: Vec<ImportedRef, A>,
    /// True when `summary.summary_hash != prev_summary.summary_hash`.
    pub summary_changed: bool,
}

/// Telemetry from [`lto_optimize_module`] and [`lto_optimize_module_par_with_watch`]
/// (Rule 23: directly proves unchanged bodies skip redundant `simplify_body` rounds & sub-passes).
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct LtoSimplifyStats {
    /// Number of `simplify_body` invocations executed across Phase 1 and Phase 2.
    pub simplify_body_runs: usize,
    /// Number of Phase-2 post-inline / post-TCE `simplify_body` rounds skipped because the
    /// function's IR did not change.
    pub simplify_rounds_skipped_unchanged: usize,
    /// Number of individual sub-passes inside `simplify_body` skipped structurally (`scalarize`
    /// without bulk memops, `scalar_replace` without slots, `thread_jumps`/`coalesce_cfg` on
    /// 1-block or jump-free bodies, redundant 2nd `propagate` when `thread_jumps` made no edits).
    pub simplify_subpasses_skipped: usize,
    /// Number of pure-leaf functions in Phase 2 that bypassed `inline_guided`, TCE,
    /// `simplify_body`, and redundant `FnSummary::compute` completely.
    pub phase2_leaf_fast_skips: usize,
}

impl LtoSimplifyStats {
    #[inline]
    fn add_assign(&mut self, other: Self) {
        self.simplify_body_runs = self.simplify_body_runs.saturating_add(other.simplify_body_runs);
        self.simplify_rounds_skipped_unchanged = self
            .simplify_rounds_skipped_unchanged
            .saturating_add(other.simplify_rounds_skipped_unchanged);
        self.simplify_subpasses_skipped = self
            .simplify_subpasses_skipped
            .saturating_add(other.simplify_subpasses_skipped);
        self.phase2_leaf_fast_skips = self
            .phase2_leaf_fast_skips
            .saturating_add(other.phase2_leaf_fast_skips);
    }
}

/// Output of [`lto_optimize_module`].
pub struct ModuleLto<A: Allocator> {
    /// Input bodies in their original order, followed by any outlined slow paths.
    pub bodies: OwnVec<OptimizedBody<A>, A>,
    /// Parent-to-slow edges in append order, after all inlining decisions.
    pub fastpath_splits: OwnVec<FastpathSplitRecord, A>,
    /// Number of strongly connected components discovered in the intra-module call graph.
    pub scc_count: usize,
    /// Total number of callee bodies spliced across all functions in the module.
    pub total_inlined_bodies: usize,
    /// Direct simplification & skip-path telemetry across Phase 1 & Phase 2.
    pub simplify_stats: LtoSimplifyStats,
}

/// One hot body recommended for JIT Tier-1 optimization and live atomic trampoline patching
/// (`blaze-inproc::JitPool::retarget`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TierUpCandidate {
    pub body: BodyId,
    pub weight: u64,
    pub insts: u32,
    pub has_loops: bool,
    pub priority: u64,
    pub summary_hash: [u8; 32],
}

/// Compressed strongly connected components in reverse topological (callees-first) order.
pub struct SccOrder<A: Allocator> {
    /// Flat node indices (`0..n`), grouped by SCC.
    pub nodes: OwnVec<u32, A>,
    /// CSR offsets into `nodes`: SCC `k` is `nodes[offsets[k]..offsets[k + 1]]`.
    pub offsets: OwnVec<u32, A>,
}

impl<A: Allocator> SccOrder<A> {
    #[inline]
    pub fn len(&self) -> usize {
        self.offsets.len().saturating_sub(1)
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    pub fn component(&self, k: usize) -> &[u32] {
        let start = self.offsets[k] as usize;
        let end = self.offsets[k + 1] as usize;
        &self.nodes[start..end]
    }
}

/// Deterministic iterative Tarjan SCC decomposition over CSR adjacency lists (`adj_offsets`, `adj`).
///
/// Emits components in **reverse topological order** (sink/leaf SCCs first, root callers last),
/// with nodes inside each SCC sorted ascending by node index.
pub fn tarjan_sccs<A: Allocator + Copy>(
    node_count: usize,
    adj_offsets: &[u32],
    adj: &[u32],
    alloc: A,
) -> SccOrder<A> {
    const UNVISITED: u32 = u32::MAX;
    let mut index = OwnVec::with_capacity_in(node_count, alloc);
    index.resize(node_count, UNVISITED);
    let mut lowlink = OwnVec::with_capacity_in(node_count, alloc);
    lowlink.resize(node_count, 0u32);
    let mut on_stack = OwnVec::with_capacity_in(node_count, alloc);
    on_stack.resize(node_count, false);

    let mut tarjan_stack: OwnVec<u32, A> = OwnVec::with_capacity_in(node_count, alloc);
    struct Frame {
        v: u32,
        edge_pos: u32,
    }
    let mut dfs: OwnVec<Frame, A> = OwnVec::with_capacity_in(node_count, alloc);

    let mut out_nodes: OwnVec<u32, A> = OwnVec::with_capacity_in(node_count, alloc);
    let mut out_offsets: OwnVec<u32, A> = OwnVec::with_capacity_in(node_count + 1, alloc);
    out_offsets.push(0);

    let mut next_index = 0u32;

    for root in 0..node_count {
        if index[root] != UNVISITED {
            continue;
        }
        let r = root as u32;
        index[root] = next_index;
        lowlink[root] = next_index;
        next_index += 1;
        tarjan_stack.push(r);
        on_stack[root] = true;
        dfs.push(Frame { v: r, edge_pos: adj_offsets[root] });

        while let Some(top) = dfs.last_mut() {
            let v = top.v as usize;
            let end = adj_offsets[v + 1];
            if top.edge_pos < end {
                let w = adj[top.edge_pos as usize] as usize;
                top.edge_pos += 1;
                if index[w] == UNVISITED {
                    index[w] = next_index;
                    lowlink[w] = next_index;
                    next_index += 1;
                    tarjan_stack.push(w as u32);
                    on_stack[w] = true;
                    dfs.push(Frame { v: w as u32, edge_pos: adj_offsets[w] });
                } else if on_stack[w] && index[w] < lowlink[v] {
                    lowlink[v] = index[w];
                }
            } else {
                let finished_v = top.v;
                let finished_low = lowlink[v];
                dfs.pop();
                if let Some(parent) = dfs.last() {
                    let pv = parent.v as usize;
                    if finished_low < lowlink[pv] {
                        lowlink[pv] = finished_low;
                    }
                }
                if finished_low == index[v] {
                    let comp_start = out_nodes.len();
                    while let Some(member) = tarjan_stack.pop() {
                        on_stack[member as usize] = false;
                        out_nodes.push(member);
                        if member == finished_v {
                            break;
                        }
                    }
                    out_nodes[comp_start..].sort_unstable();
                    out_offsets.push(out_nodes.len() as u32);
                }
            }
        }
    }

    SccOrder { nodes: out_nodes, offsets: out_offsets }
}

/// Internal `Bodies` overlay that serves the module's latest optimized `Func`s for intra-module
/// callees while transitively resolving `ImportedRef`s added in earlier SCC passes and forwarding
/// external bodies, targets, data, and source positions to `external`.
struct ModuleBodies<'a, A: Allocator> {
    bodies: &'a [ModuleBody<A>],
    imports: &'a [Vec<ImportedRef, A>],
    id_to_index: &'a Map<BodyId, usize, FixedState, A>,
    external: &'a dyn Bodies,
}

impl<A: Allocator> ModuleBodies<'_, A> {
    fn resolve_origin(&self, mut from: BodyId, mut reference: RefId) -> (BodyId, RefId) {
        for _ in 0..32 {
            if reference == ImportedRef::DIRECT_BODY_REF {
                break;
            }
            let Some(&idx) = self.id_to_index.get(&from) else {
                break;
            };
            let Some(body_imports) = self.imports.get(idx) else {
                break;
            };
            let Ok(pos) = body_imports.binary_search_by_key(&reference, |r| r.caller_ref) else {
                break;
            };
            let imp = body_imports[pos];
            from = imp.source_body;
            reference = imp.source_ref;
        }
        (from, reference)
    }
}

impl<A: Allocator> Bodies for ModuleBodies<'_, A> {
    fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
        let (orig_from, orig_ref) = self.resolve_origin(from, reference);
        if orig_ref == ImportedRef::DIRECT_BODY_REF {
            if let Some(&idx) = self.id_to_index.get(&orig_from)
                && let Some(mb) = self.bodies.get(idx)
            {
                return Some((orig_from, mb.func.view()));
            }
            return self.external.body(orig_from).map(|v| (orig_from, v));
        }
        if let Some((callee_id, ext_view)) = self.external.callee(orig_from, orig_ref) {
            if let Some(&idx) = self.id_to_index.get(&callee_id)
                && let Some(mb) = self.bodies.get(idx)
            {
                return Some((callee_id, mb.func.view()));
            }
            return Some((callee_id, ext_view));
        }
        if let Some(Target::Func(callee_id)) = self.external.target(orig_from, orig_ref)
            && let Some(&idx) = self.id_to_index.get(&callee_id)
            && let Some(mb) = self.bodies.get(idx)
        {
            return Some((callee_id, mb.func.view()));
        }
        None
    }

    fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
        let (orig_from, orig_ref) = self.resolve_origin(from, reference);
        if orig_ref == ImportedRef::DIRECT_BODY_REF {
            return Some(Target::Func(orig_from));
        }
        self.external.target(orig_from, orig_ref)
    }

    fn datum(&self, id: DatumId) -> Option<Datum<'_>> {
        self.external.datum(id)
    }

    fn body(&self, id: BodyId) -> Option<View<'_>> {
        if let Some(&idx) = self.id_to_index.get(&id) {
            return self.bodies.get(idx).map(|b| b.func.view());
        }
        self.external.body(id)
    }

    fn position(&self, item: u128, site: u32) -> Option<(u32, u32)> {
        self.external.position(item, site)
    }
}

#[inline]
fn views_equal(a: View<'_>, b: View<'_>) -> bool {
    a.ops == b.ops
        && a.flags == b.flags
        && a.tys == b.tys
        && a.data == b.data
        && a.extra == b.extra
        && a.block_starts == b.block_starts
        && a.block_kinds == b.block_kinds
}

#[inline]
fn has_bulk_memop(view: View<'_>) -> bool {
    (0..view.len()).any(|i| matches!(view.op(i), Op::Memcpy | Op::Memmove))
}

#[inline]
fn has_call_or_invoke(view: View<'_>) -> bool {
    (0..view.len()).any(|i| matches!(view.op(i), Op::Call | Op::Invoke))
}

#[inline]
fn has_call_or_tailcall(view: View<'_>) -> bool {
    (0..view.len()).any(|i| matches!(view.op(i), Op::Call | Op::TailCall))
}

#[inline]
fn block0_has_cfg_branch(view: View<'_>) -> bool {
    if view.blocks() == 0 {
        return false;
    }
    let term = view.terminator(crate::Block(0));
    matches!(view.op(term), Op::Br | Op::Switch | Op::Jump)
}

#[inline]
fn has_jump_terminator(view: View<'_>) -> bool {
    for b in 0..view.blocks() {
        let term = view.terminator(crate::Block(u32_of(b)));
        if view.op(term) == Op::Jump {
            return true;
        }
    }
    false
}

/// Runs `scalarize_small_memops -> scalar_replace -> propagate -> thread_jumps -> propagate ->
/// dead -> coalesce_cfg` on `view` in `alloc`, skipping provably no-op sub-passes (bulk memops
/// absent, stack slots absent, single-block CFG without branches/jumps, idempotent 2nd `propagate`
/// when `thread_jumps` made no changes) while staying 100% bit-identical to the full 7-pass chain.
///
/// Returns `(simplified_func, subpasses_skipped)`.
fn simplify_body_counted<A: Allocator + Copy>(
    view: View<'_>,
    alloc: A,
) -> Result<(Func<A>, usize), SimplifyError> {
    let mut skipped = 0usize;

    let scalarized = if has_bulk_memop(view) {
        scalarize_small_memops(view, alloc)?
    } else {
        skipped += 1;
        None
    };
    let sroa_in = scalarized.as_ref().map_or(view, |f| f.view());

    let sroa_owned = if !sroa_in.slots.is_empty() {
        Some(scalar_replace(sroa_in, alloc)?)
    } else {
        skipped += 1;
        None
    };
    let prop1_in = sroa_owned.as_ref().map_or(sroa_in, |f| f.view());

    let prop1 = propagate(prop1_in, alloc)?;

    let (post_thread, threaded_changed) =
        if prop1.view().blocks() > 1 || block0_has_cfg_branch(prop1.view()) {
            let threaded = thread_jumps(prop1.view(), alloc)?;
            let changed = !views_equal(prop1.view(), threaded.view());
            (threaded, changed)
        } else {
            skipped += 1;
            (prop1, false)
        };

    let post_prop2 = if threaded_changed {
        propagate(post_thread.view(), alloc)?
    } else {
        skipped += 1;
        post_thread
    };

    let dce = dead(post_prop2.view(), alloc)?;

    let final_func = if dce.view().blocks() > 1 && has_jump_terminator(dce.view()) {
        crate::simplify::coalesce_cfg(dce.view(), alloc)?
    } else {
        skipped += 1;
        dce
    };
    Ok((final_func, skipped))
}

fn simplify_body<A: Allocator + Copy>(view: View<'_>, alloc: A) -> Result<Func<A>, SimplifyError> {
    simplify_body_counted(view, alloc).map(|(f, _)| f)
}

fn from_inline(error: InlineError) -> SimplifyError {
    match error {
        InlineError::Build(e) => SimplifyError::Build(e),
        InlineError::Verify(e) => SimplifyError::Verify(e),
        InlineError::Refused { inst, what } => SimplifyError::Refused { inst, what },
    }
}

/// Builds the intra-module call graph in CSR form, including transitive edges through external
/// bodies (`A -> E1 -> ... -> B` where `E*` are provided by `external.callee` and `B` is in
/// `module`). Including transitive external callback edges ensures that both
/// [`lto_optimize_module`] and [`lto_optimize_module_par`] order `B`'s SCC before `A`'s SCC (or
/// place them in the same SCC if mutually recursive) so sequential and parallel LTO observe
/// identical pre-simplified and post-inlined bodies.
fn build_module_call_graph<A: Allocator + Copy>(
    module: &[ModuleBody<A>],
    id_to_index: &Map<BodyId, usize, FixedState, A>,
    external: &dyn Bodies,
    alloc: A,
) -> (OwnVec<u32, A>, OwnVec<u32, A>) {
    let n = module.len();
    let mut adj_offsets: OwnVec<u32, A> = OwnVec::with_capacity_in(n + 1, alloc);
    let mut adj: OwnVec<u32, A> = OwnVec::with_capacity_in(n.saturating_mul(2), alloc);
    let mut ext_cache: Map<BodyId, (usize, usize), FixedState, A> = Map::new(MapOpts {
        hasher: FixedState,
        alloc,
        capacity: None,
    });
    let mut ext_pool: OwnVec<u32, A> = OwnVec::new_in(alloc);
    adj_offsets.push(0);

    for mb in module.iter() {
        let view = mb.func.view();
        let edge_start = adj.len();
        for at in 0..view.len() {
            if !matches!(view.op(at), Op::Call | Op::Invoke) {
                continue;
            }
            let Some(extra_start) = view.data.get(at).and_then(|&d| usize::try_from(d).ok()) else {
                continue;
            };
            let Some(&ref_word) = view.extra.get(extra_start) else {
                continue;
            };
            let reference = RefId(ref_word);
            let Some((callee_id, callee_view)) = external.callee(mb.id, reference) else {
                continue;
            };
            if let Some(&callee_idx) = id_to_index.get(&callee_id) {
                if let Ok(c_u32) = u32::try_from(callee_idx) {
                    adj.push(c_u32);
                }
                continue;
            }
            if let Some(&(pool_start, pool_end)) = ext_cache.get(&callee_id) {
                if let Some(slice) = ext_pool.get(pool_start..pool_end) {
                    adj.extend_from_slice(slice);
                }
                continue;
            }
            // Transitive external closure: walk external bodies reachable from `callee_id` until
            // hitting module bodies, caching the discovered module target indices for `callee_id`.
            let mut seen_ext: Map<BodyId, (), FixedState, A> = Map::new(MapOpts {
                hasher: FixedState,
                alloc,
                capacity: None,
            });
            let mut ext_stack: OwnVec<(BodyId, View<'_>), A> = OwnVec::new_in(alloc);
            let mut found: OwnVec<u32, A> = OwnVec::new_in(alloc);
            seen_ext.insert(callee_id, ());
            ext_stack.push((callee_id, callee_view));
            while let Some((cur_id, cur_view)) = ext_stack.pop() {
                for cur_at in 0..cur_view.len() {
                    if !matches!(cur_view.op(cur_at), Op::Call | Op::Invoke) {
                        continue;
                    }
                    let Some(es) = cur_view.data.get(cur_at).and_then(|&d| usize::try_from(d).ok()) else {
                        continue;
                    };
                    let Some(&rw) = cur_view.extra.get(es) else {
                        continue;
                    };
                    let Some((next_id, next_view)) = external.callee(cur_id, RefId(rw)) else {
                        continue;
                    };
                    if let Some(&next_idx) = id_to_index.get(&next_id) {
                        if let Ok(c_u32) = u32::try_from(next_idx) {
                            found.push(c_u32);
                        }
                    } else if !seen_ext.contains_key(&next_id) {
                        seen_ext.insert(next_id, ());
                        ext_stack.push((next_id, next_view));
                    }
                }
            }
            if let Some(slice) = found.get_mut(..) {
                slice.sort_unstable();
            }
            let mut fw = 0usize;
            for fr in 0..found.len() {
                let cur = found.get(fr).copied().unwrap_or(0);
                let prev = fw.checked_sub(1).and_then(|p| found.get(p).copied());
                if fw == 0 || prev != Some(cur) {
                    if let Some(slot) = found.get_mut(fw) {
                        *slot = cur;
                    }
                    fw += 1;
                }
            }
            found.truncate(fw);
            let pool_start = ext_pool.len();
            ext_pool.extend_from_slice(found.as_slice());
            let pool_end = ext_pool.len();
            ext_cache.insert(callee_id, (pool_start, pool_end));
            adj.extend_from_slice(found.as_slice());
        }
        if let Some(edge_slice) = adj.get_mut(edge_start..) {
            edge_slice.sort_unstable();
        }
        let mut w = edge_start;
        for r in edge_start..adj.len() {
            let cur = adj.get(r).copied().unwrap_or(0);
            let prev = w.checked_sub(1).and_then(|p| adj.get(p).copied());
            if w == edge_start || prev != Some(cur) {
                if let Some(slot) = adj.get_mut(w) {
                    *slot = cur;
                }
                w += 1;
            }
        }
        adj.truncate(w);
        adj_offsets.push(u32_of(adj.len()));
    }
    (adj_offsets, adj)
}

/// Register-pressure-aware inlining plan combining [`plan_ssa_regalloc`] and
/// [`plan_opportunistic_inlining`] for a loop-bearing caller body.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RegPressureInlinePlan {
    pub reg_plan: SsaRegPlan,
    pub effective_policy: InlinePolicy,
    pub gpr_headroom: u16,
    pub fpr_headroom: u16,
    pub max_allowed_callee_insts: u32,
    pub loop_call_sites: u32,
    pub boosted: bool,
    pub throttled: bool,
}

/// Computes a register-pressure-aware [`InlinePolicy`] for `view` using [`plan_ssa_regalloc`]
/// and [`plan_opportunistic_inlining`].
///
/// - When the caller is near or above `budget` (`estimated_gpr_spills > 0`,
///   `estimated_fpr_spills > 0`, or `gpr_headroom <= 2`), monotonically tightens
///   `cost_threshold`, `max_callee_insts`, `hot_multiplier`, and `max_growth` (`<= base_policy`)
///   so over-inlining does not trigger hot-loop spills.
/// - When the caller has ample register headroom (`gpr_headroom >= 6 && fpr_headroom >= 6`) and
///   opportunistic loop call sites exist, raises `cost_threshold` and `max_growth` within
///   `plan_opportunistic_inlining`'s `allowed_callee_insts` budget (while keeping
///   `max_callee_insts` bounded by `base_policy.max_callee_insts`) so tiny hot/cold loop callees
///   inline eagerly without inducing register spills.
pub fn plan_reg_pressure_inline<A: Allocator + Copy>(
    view: View<'_>,
    caller_id: BodyId,
    weights: &dyn SiteWeights,
    base_policy: InlinePolicy,
    budget: RegBudget,
    alloc: A,
) -> RegPressureInlinePlan {
    let reg_plan = plan_ssa_regalloc(view, budget, alloc);
    let gpr_headroom = budget.gprs.saturating_sub(reg_plan.peak_gprs);
    let fpr_headroom = budget.fprs.saturating_sub(reg_plan.peak_fprs);
    let sites = plan_opportunistic_inlining(
        view,
        reg_plan,
        budget,
        |inst| weights.weight(caller_id, u32_of(inst)),
        alloc,
    );
    let mut max_allowed_callee_insts = 0u32;
    let mut loop_call_sites = 0u32;
    for site in sites.iter() {
        if site.allowed_callee_insts > max_allowed_callee_insts {
            max_allowed_callee_insts = site.allowed_callee_insts;
        }
        if site.loop_depth > 0 {
            loop_call_sites = loop_call_sites.saturating_add(1);
        }
    }

    let mut effective_policy = base_policy;
    let mut boosted = false;
    let mut throttled = false;

    if reg_plan.estimated_gpr_spills > 0 || reg_plan.estimated_fpr_spills > 0 {
        let cap_cost = (base_policy.cost_threshold / 4).max(8);
        let cap_callee = (base_policy.max_callee_insts / 4).clamp(6, 12);
        let cap_growth = (base_policy.max_growth / 4).max(16);
        effective_policy.cost_threshold = base_policy.cost_threshold.min(cap_cost);
        effective_policy.max_callee_insts = base_policy.max_callee_insts.min(cap_callee);
        effective_policy.max_growth = base_policy.max_growth.min(cap_growth);
        effective_policy.hot_multiplier = base_policy.hot_multiplier.min(1);
        throttled = true;
    } else if gpr_headroom <= 2 {
        effective_policy.cost_threshold = base_policy.cost_threshold / 2;
        effective_policy.max_callee_insts = base_policy.max_callee_insts / 2;
        effective_policy.max_growth = base_policy.max_growth / 2;
        effective_policy.hot_multiplier = base_policy.hot_multiplier.min(2);
        throttled = true;
    } else if gpr_headroom >= 6
        && fpr_headroom >= 6
        && loop_call_sites > 0
        && max_allowed_callee_insts > 0
    {
        let boost = max_allowed_callee_insts.min(base_policy.max_callee_insts.max(24));
        let boosted_cost = base_policy
            .cost_threshold
            .saturating_add(boost)
            .min(base_policy.cost_threshold.saturating_mul(2).max(boost));
        let boosted_growth = base_policy
            .max_growth
            .saturating_add(boost.saturating_mul(2))
            .min(base_policy.max_growth.saturating_mul(2).max(boost.saturating_mul(2)));
        if boosted_cost > effective_policy.cost_threshold
            || boosted_growth > effective_policy.max_growth
        {
            effective_policy.cost_threshold = boosted_cost;
            effective_policy.max_growth = boosted_growth;
            boosted = true;
        }
    }

    RegPressureInlinePlan {
        reg_plan,
        effective_policy,
        gpr_headroom,
        fpr_headroom,
        max_allowed_callee_insts,
        loop_call_sites,
        boosted,
        throttled,
    }
}

#[inline]
fn has_direct_call_like(view: View<'_>) -> bool {
    (0..view.len()).any(|i| matches!(view.op(i), Op::Call | Op::Invoke | Op::TailCall))
}

#[inline]
fn is_scalar_non_ptr(ty: Ty) -> bool {
    matches!(
        ty,
        Ty::I1
            | Ty::I8
            | Ty::I16
            | Ty::I32
            | Ty::I64
            | Ty::I128
            | Ty::F16
            | Ty::F32
            | Ty::F64
            | Ty::F128
    )
}

/// Computes an interprocedural bottom-up [`EscapeSummary`] over `view`, consulting finalized
/// lower-SCC callee escape masks via `callee_escape_mask(ref_id) -> Option<u64>`.
///
/// Bit `k` (`0 <= k < 64`) of `param_escapes` is set iff entry parameter `k` may escape to
/// memory, a return value, an unknown/escaping call, or an integer/address cast. When a direct
/// `Op::Call`, `Op::Invoke`, or `Op::TailCall` targets a callee with known `callee_mask`, only
/// arguments whose parameter bit is set in `callee_mask` (or `arg_idx >= 64`) escape.
pub fn summarize_escape_with_callees<A: Allocator + Copy>(
    view: View<'_>,
    callee_escape_mask: impl Fn(RefId) -> Option<u64>,
    alloc: A,
) -> EscapeSummary {
    let blocks = view.blocks();
    let len = view.len();
    if blocks == 0 || len == 0 {
        return EscapeSummary::default();
    }
    let entry_params = view.params(Block(0));
    if entry_params.len() > 64 {
        return EscapeSummary { param_escapes: u64::MAX, returns_fresh_alloc: false };
    }

    let sources = crate::simplify::escape::escape_sources(view, alloc);
    let mut param_escapes = sources.local;
    if (sources.local | sources.calls) != 0 {
        for inst in 0..len {
            let op = view.op(inst);
            if !matches!(op, Op::Call | Op::TailCall | Op::Invoke) {
                continue;
            }
            let mut o = view.operands(inst);
            let callee = o.reference();
            let _sig = o.sig();
            if op == Op::Invoke {
                let _normal = o.block();
                let _unwind = o.block();
            }
            let mask = callee_escape_mask(callee).unwrap_or(u64::MAX);
            for (k, arg) in o.values().iter().enumerate() {
                if k >= 64 || (mask & (1u64 << k)) != 0 {
                    param_escapes |= sources.taint.get(arg.index()).copied().unwrap_or(0);
                }
            }
        }
    }
    EscapeSummary { param_escapes, returns_fresh_alloc: false }
}

/// External heap ABIs shared by the optimizing emitter and symbol-aware LTO.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeapSymbol {
    RustAlloc,
    RustDealloc,
    Malloc,
    Free,
    Compare,
    Shim,
}

impl HeapSymbol {
    pub fn resolve(name: &str) -> Option<Self> {
        // Accept the platform prefix once. Only allocator shims may be mangled.
        let symbol = match name {
            "malloc" | "_malloc" => Self::Malloc,
            "free" | "_free" => Self::Free,
            "memcmp" | "_memcmp" | "bcmp" | "_bcmp" => Self::Compare,
            "_rust_alloc" | "__rust_alloc" | "___rust_alloc" => Self::RustAlloc,
            "_rust_dealloc" | "__rust_dealloc" | "___rust_dealloc" => Self::RustDealloc,
            "__rust_no_alloc_shim_is_unstable_v2" | "___rust_no_alloc_shim_is_unstable_v2" => Self::Shim,
            other => {
                let path = other.strip_prefix("_R").or_else(|| other.strip_prefix("__R"))?;
                let (_, item) = path.rsplit_once("7___rustc")?;
                match item {
                    "12___rust_alloc" => Self::RustAlloc,
                    "14___rust_dealloc" => Self::RustDealloc,
                    "35___rust_no_alloc_shim_is_unstable_v2" => Self::Shim,
                    _ => return None,
                }
            }
        };
        Some(symbol)
    }

    pub fn allocation(self) -> Option<AllocRole> {
        match self {
            Self::RustAlloc => Some(AllocRole::Alloc { size_arg: 0, align_arg: Some(1) }),
            // A C malloc may return null, and the default stack alignment of
            // eight bytes need not satisfy the target's malloc guarantee.
            Self::Malloc => None,
            Self::RustDealloc | Self::Free => Some(AllocRole::Dealloc { ptr_arg: 0 }),
            Self::Compare | Self::Shim => None,
        }
    }

    pub fn forwarding(self, arity: usize) -> HeapFwdCallRole {
        let (expected, role) = match self {
            // Forwarding an Alloc also folds its failure checks to success.
            Self::Malloc => return HeapFwdCallRole::ClobberingCall,
            Self::RustAlloc => (2, HeapFwdCallRole::Alloc { size_arg: 0 }),
            Self::RustDealloc => (3, HeapFwdCallRole::Dealloc { ptr_arg: 0 }),
            Self::Free => (1, HeapFwdCallRole::Dealloc { ptr_arg: 0 }),
            Self::Compare => (3, HeapFwdCallRole::ReadOnlyMemCmp { lhs_arg: 0, rhs_arg: 1, len_arg: 2 }),
            Self::Shim => (0, HeapFwdCallRole::NoAllocShim),
        };
        if arity == expected { role } else { HeapFwdCallRole::ClobberingCall }
    }
}

/// Forwards read-only clones, then promotes fixed-size non-escaping allocations using
/// [`promote_heap_to_stack`], feeding interprocedural lower-SCC `callee_escape_mask` summaries so
/// allocations passed to proven non-escaping internal callees are stack-promoted, then runs
/// [`simplify_body`] when any allocation was promoted so the new slot folds into registers.
///
/// Returns the rewritten body and stack promotion count if either pass changed it.
pub fn promote_body_heap_to_stack_with_escape<A: Allocator + Copy>(
    view: View<'_>,
    classify_alloc: impl Fn(RefId) -> Option<AllocRole>,
    classify_forward: impl Fn(RefId, usize) -> HeapFwdCallRole,
    callee_escape_mask: impl Fn(RefId) -> Option<u64>,
    alloc: A,
) -> Result<Option<(Func<A>, u32)>, SimplifyError> {
    let len = view.len();
    let mut has_alloc = false;
    for inst in 0..len {
        if view.op(inst) == Op::Call {
            let callee = view.operands(inst).reference();
            if matches!(classify_alloc(callee), Some(AllocRole::Alloc { .. })) {
                has_alloc = true;
                break;
            }
        }
    }
    if !has_alloc {
        return Ok(None);
    }

    let forwarded = if view.ops.contains(&Op::Memcpy.to_byte()) {
        let out = forward_readonly_heap_clones(view, |r, n| classify_forward(RefId(r), n), alloc)?;
        (out.stats.clones_forwarded > 0).then_some(out.func)
    } else {
        None
    };
    let view = forwarded.as_ref().map_or(view, |f| f.view());
    let len = view.len();
    let n_refs = view.refs.len();
    let mut roles: OwnVec<AllocRole, A> =
        OwnVec::from_elem_in(AllocRole::EscapingCall, n_refs, alloc);
    let mut masks: OwnVec<Option<u64>, A> = OwnVec::from_elem_in(None, n_refs, alloc);
    for r in 0..n_refs {
        let rid = RefId(u32_of(r));
        if let Some(role) = classify_alloc(rid) {
            if let Some(slot) = roles.get_mut(r) {
                *slot = role;
            }
        } else if let Some(mask) = callee_escape_mask(rid)
            && mask != u64::MAX
        {
            if let Some(mslot) = masks.get_mut(r) {
                *mslot = Some(mask);
            }
            if let Some(slot) = roles.get_mut(r) {
                *slot = AllocRole::NonEscapingCall;
            }
        }
    }

    // Soundness check per `Op::Call`: a callee may be `AllocRole::NonEscapingCall` iff every
    // pointer (or non-scalar) argument passed to it across all call sites in `view` has its bit
    // clear in `callee_escape_mask`. Pure scalar arguments (e.g. `len: usize` in `(&[T])`) cannot
    // carry `Origin::Cand` pointers and therefore do not block stack promotion of pointer args.
    for inst in 0..len {
        if view.op(inst) != Op::Call {
            continue;
        }
        let mut o = view.operands(inst);
        let callee = o.reference();
        let _sig = o.sig();
        let args = o.values();
        let r = callee.index();
        if roles.get(r).copied() != Some(AllocRole::NonEscapingCall) {
            continue;
        }
        let Some(mask) = masks.get(r).copied().flatten() else {
            continue;
        };
        for (k, arg) in args.iter().enumerate() {
            let ty = Ty(view.tys.get(arg.index()).copied().unwrap_or(0));
            if !is_scalar_non_ptr(ty) && (k >= 64 || (mask & (1u64 << k)) != 0) {
                if let Some(slot) = roles.get_mut(r) {
                    *slot = AllocRole::EscapingCall;
                }
                break;
            }
        }
    }

    let out = promote_heap_to_stack(
        view,
        |r| roles.get(to_idx(r)).copied().unwrap_or(AllocRole::EscapingCall),
        alloc,
    )?;
    if out.stats.promoted_to_stack == 0 {
        return Ok(forwarded.map(|func| (func, 0)));
    }
    let simplified = simplify_body(out.func.view(), alloc)?;
    Ok(Some((simplified, out.stats.promoted_to_stack)))
}

/// Performs deterministic bottom-up SCC ThinLTO optimization over all functions in `module` using
/// the default [`RegBudget::AARCH64`] register budget for loop-bearing callers.
///
/// Every callee SCC is simplified and summarized before its callers run PGO-guided inlining
/// (`inline_guided_with_cache`), followed by post-inline SROA + constant/copy propagation + DCE.
pub fn lto_optimize_module<A: Allocator + Copy>(
    module: OwnVec<ModuleBody<A>, A>,
    external: &dyn Bodies,
    weights: &dyn SiteWeights,
    policy: InlinePolicy,
    alloc: A,
) -> Result<ModuleLto<A>, SimplifyError> {
    lto_optimize_module_with_budget(module, external, weights, policy, RegBudget::AARCH64, alloc)
}

/// Same as [`lto_optimize_module`], parameterized by target [`RegBudget`] so loop-bearing callers
/// scale inlining headroom via [`plan_reg_pressure_inline`] (`plan_ssa_regalloc` +
/// `plan_opportunistic_inlining`) and bottom-up SCC [`FnSummary::escape_mask`] propagation runs
/// across call edges.
pub fn lto_optimize_module_with_budget<A: Allocator + Copy>(
    mut module: OwnVec<ModuleBody<A>, A>,
    external: &dyn Bodies,
    weights: &dyn SiteWeights,
    policy: InlinePolicy,
    reg_budget: RegBudget,
    alloc: A,
) -> Result<ModuleLto<A>, SimplifyError> {
    let n = module.len();
    let mut id_to_index: Map<BodyId, usize, FixedState, A> = Map::new(MapOpts {
        hasher: FixedState,
        alloc: alloc,
        capacity: Some(n),
    });
    for (idx, mb) in module.iter().enumerate() {
        id_to_index.insert(mb.id, idx);
    }

    // Build intra-module call graph (including transitive external callback edges) in CSR form.
    let (adj_offsets, adj) = build_module_call_graph(module.as_slice(), &id_to_index, external, alloc);

    // Condense call graph into reverse-topological SCCs (callees before callers).
    let sccs = tarjan_sccs(n, &adj_offsets, &adj, alloc);
    let mut node_scc: OwnVec<u32, A> = OwnVec::from_elem_in(0u32, n, alloc);
    for scc_idx in 0..sccs.len() {
        let scc_u32 = u32_of(scc_idx);
        for &node in sccs.component(scc_idx) {
            if let Some(slot) = node_scc.get_mut(to_idx(node)) {
                *slot = scc_u32;
            }
        }
    }

    // Phase 0 + Phase 1 (100% intra-procedural): compute initial summaries for early-cutoff
    // comparison, run pre-inline `simplify_body` on every module body, and refresh summaries.
    // Running Phase 1 across all bodies up front matches `lto_optimize_module_par` identically.
    let mut simplify_stats = LtoSimplifyStats::default();
    let mut prev_summaries: OwnVec<FnSummary, A> = OwnVec::with_capacity_in(n, alloc);
    let mut phase1_summaries: OwnVec<FnSummary, A> = OwnVec::with_capacity_in(n, alloc);
    let mut unchanged: OwnVec<bool, A> = OwnVec::with_capacity_in(n, alloc);
    let mut summaries: Map<BodyId, FnSummary, FixedState, A> = Map::new(MapOpts {
        hasher: FixedState,
        alloc: alloc,
        capacity: Some(n),
    });
    for mb in module.iter_mut() {
        let prev = FnSummary::compute(mb.func.view(), &alloc);
        prev_summaries.push(prev);
        let (simplified, skipped) = simplify_body_counted(mb.func.view(), alloc)?;
        unchanged.push(views_equal(mb.func.view(), simplified.view()));
        simplify_stats.simplify_body_runs += 1;
        simplify_stats.simplify_subpasses_skipped += skipped;
        let post = FnSummary::compute(simplified.view(), &alloc);
        phase1_summaries.push(post);
        summaries.insert(mb.id, post);
        mb.func = simplified;
    }

    let mut reads: OwnVec<Vec<BodyId, A>, A> = OwnVec::with_capacity_in(n, alloc);
    let mut imports: OwnVec<Vec<ImportedRef, A>, A> = OwnVec::with_capacity_in(n, alloc);
    for _ in 0..n {
        reads.push(Vec::new_in(alloc));
        imports.push(Vec::new_in(alloc));
    }

    let mut total_inlined_bodies = 0usize;

    // Optimize SCC by SCC, bottom-up.
    // For multi-node mutually-recursive SCCs (`comp.len() > 1`), every member reads finalized
    // outputs from strictly lower SCCs and frozen Phase-1 snapshots from same-SCC peers, committing
    // all members together after the SCC completes so intra-SCC work is order-independent and
    // matches `lto_optimize_module_par` bit-for-bit (Rule 25).
    for scc_idx in 0..sccs.len() {
        let comp = sccs.component(scc_idx);

        if comp.len() == 1 {
            let Some(&first_node) = comp.first() else {
                continue;
            };
            let idx = to_idx(first_node);
            let Some((body_id, has_ci, has_ct)) = module.get(idx).map(|mb| {
                let phase1_view = mb.func.view();
                (mb.id, has_call_or_invoke(phase1_view), has_call_or_tailcall(phase1_view))
            }) else {
                continue;
            };
            if !has_ci && !has_ct {
                // Pure leaf function: zero calls/invokes/tailcalls -> cannot inline or TCE; skip
                // both Phase-2 simplify rounds and reuse Phase-1 summary untouched.
                simplify_stats.phase2_leaf_fast_skips += 1;
                simplify_stats.simplify_rounds_skipped_unchanged += 2;
                continue;
            }

            let phase1_has_loops = phase1_summaries.get(idx).is_some_and(|s| s.has_loops);
            let mut changed = false;
            if has_ci {
                let inlined = if let Some(mb) = module.get(idx) {
                    let weights = &InputSiteWeights {
                        input: weights,
                        valid: |caller: BodyId| caller == body_id && unchanged[idx],
                    };
                    let caller_policy = if phase1_has_loops {
                        plan_reg_pressure_inline(
                            mb.func.view(),
                            body_id,
                            weights,
                            policy,
                            reg_budget,
                            alloc,
                        )
                        .effective_policy
                    } else {
                        policy
                    };
                    let overlay = ModuleBodies {
                        bodies: &module,
                        imports: &imports,
                        id_to_index: &id_to_index,
                        external,
                    };
                    Some(
                        inline_guided_with_cache(
                            mb.func.view(),
                            body_id,
                            &overlay,
                            weights,
                            caller_policy,
                            &mut summaries,
                            alloc,
                        )
                        .map_err(from_inline)?,
                    )
                } else {
                    None
                };

                if let Some(inlined) = inlined {
                    let spliced_count = inlined.read.len();
                    total_inlined_bodies += spliced_count;
                    let inlined_changed = spliced_count > 0
                        && module
                            .get(idx)
                            .is_some_and(|mb| !views_equal(mb.func.view(), inlined.func.view()));
                    if inlined_changed {
                        let (simplified, skipped) = simplify_body_counted(inlined.func.view(), alloc)?;
                        simplify_stats.simplify_body_runs += 1;
                        simplify_stats.simplify_subpasses_skipped += skipped;
                        if let Some(mb) = module.get_mut(idx) {
                            mb.func = simplified;
                        }
                        changed = true;
                    } else {
                        simplify_stats.simplify_rounds_skipped_unchanged += 1;
                    }
                    if let Some(slot) = reads.get_mut(idx) {
                        *slot = inlined.read;
                    }
                    if let Some(slot) = imports.get_mut(idx) {
                        *slot = inlined.imported_refs;
                    }
                }
            } else {
                simplify_stats.simplify_rounds_skipped_unchanged += 1;
            }

            let tce = if let Some(mb) = module.get(idx)
                && has_call_or_tailcall(mb.func.view())
            {
                let overlay = ModuleBodies {
                    bodies: &module,
                    imports: &imports,
                    id_to_index: &id_to_index,
                    external,
                };
                eliminate_self_tail_calls_if_any(mb.func.view(), body_id, &overlay, alloc)?
            } else {
                None
            };
            if let Some((tce_func, _)) = tce
                && module
                    .get(idx)
                    .is_some_and(|mb| !views_equal(mb.func.view(), tce_func.view()))
            {
                let (post_tce, skipped) = simplify_body_counted(tce_func.view(), alloc)?;
                simplify_stats.simplify_body_runs += 1;
                simplify_stats.simplify_subpasses_skipped += skipped;
                if let Some(mb) = module.get_mut(idx) {
                    mb.func = post_tce;
                }
                changed = true;
            } else {
                simplify_stats.simplify_rounds_skipped_unchanged += 1;
            }

            if let Some(mb) = module.get(idx) {
                let final_view = mb.func.view();
                let mut final_summary = if changed {
                    FnSummary::compute(final_view, &alloc)
                } else {
                    phase1_summaries
                        .get(idx)
                        .copied()
                        .unwrap_or_else(|| FnSummary::compute(final_view, &alloc))
                };
                if final_summary.escape_mask != 0 && has_direct_call_like(final_view) {
                    let my_scc = node_scc.get(idx).copied().unwrap_or(0);
                    let overlay = ModuleBodies {
                        bodies: &module,
                        imports: &imports,
                        id_to_index: &id_to_index,
                        external,
                    };
                    let refined = summarize_escape_with_callees(
                        final_view,
                        |ref_id| {
                            let (callee_id, _) = overlay.callee(body_id, ref_id)?;
                            let &c_idx = id_to_index.get(&callee_id)?;
                            if node_scc.get(c_idx).copied() == Some(my_scc) {
                                return None;
                            }
                            summaries.get(&callee_id).map(|s| s.escape_mask)
                        },
                        alloc,
                    );
                    if refined.param_escapes != final_summary.escape_mask {
                        final_summary = final_summary.with_escape_mask(refined.param_escapes);
                    }
                }
                summaries.insert(body_id, final_summary);
            }
            continue;
        }

        // Multi-node recursive SCC: compute every member against the frozen lower-SCC + Phase-1
        // snapshot first, then commit all members together.
        struct DeferredSccNode<A: Allocator> {
            idx: usize,
            func: Option<Func<A>>,
            summary: FnSummary,
            read: Option<Vec<BodyId, A>>,
            imported_refs: Option<Vec<ImportedRef, A>>,
        }
        let mut deferred: OwnVec<DeferredSccNode<A>, A> = OwnVec::with_capacity_in(comp.len(), alloc);
        for &node in comp {
            let idx = to_idx(node);
            let Some(mb) = module.get(idx) else {
                continue;
            };
            let Some(&phase1_summary) = phase1_summaries.get(idx) else {
                continue;
            };
            let body_id = mb.id;
            let phase1_view = mb.func.view();
            let has_ci = has_call_or_invoke(phase1_view);
            let has_ct = has_call_or_tailcall(phase1_view);
            if !has_ci && !has_ct {
                simplify_stats.phase2_leaf_fast_skips += 1;
                simplify_stats.simplify_rounds_skipped_unchanged += 2;
                deferred.push(DeferredSccNode {
                    idx,
                    func: None,
                    summary: phase1_summary,
                    read: None,
                    imported_refs: None,
                });
                continue;
            }

            let mut changed = false;
            let mut cur_owned: Option<Func<A>> = None;
            let mut read_vec = None;
            let mut imp_vec = None;

            if has_ci {
                let weights = &InputSiteWeights {
                    input: weights,
                    valid: |caller: BodyId| caller == body_id && unchanged[idx],
                };
                let caller_policy = if phase1_summary.has_loops {
                    plan_reg_pressure_inline(
                        phase1_view,
                        body_id,
                        weights,
                        policy,
                        reg_budget,
                        alloc,
                    )
                    .effective_policy
                } else {
                    policy
                };
                let mut local_sums: Map<BodyId, FnSummary, FixedState, A> = Map::new(MapOpts {
                    hasher: FixedState,
                    alloc,
                    capacity: None,
                });
                let inlined = {
                    let overlay = ModuleBodies {
                        bodies: &module,
                        imports: &imports,
                        id_to_index: &id_to_index,
                        external,
                    };
                    inline_guided_with_base_cache(
                        phase1_view,
                        body_id,
                        &overlay,
                        weights,
                        caller_policy,
                        Some(&summaries),
                        &mut local_sums,
                        alloc,
                    )
                    .map_err(from_inline)?
                };

                let spliced_count = inlined.read.len();
                total_inlined_bodies += spliced_count;
                let inlined_changed =
                    spliced_count > 0 && !views_equal(phase1_view, inlined.func.view());
                if inlined_changed {
                    let (simplified, skipped) = simplify_body_counted(inlined.func.view(), alloc)?;
                    simplify_stats.simplify_body_runs += 1;
                    simplify_stats.simplify_subpasses_skipped += skipped;
                    cur_owned = Some(simplified);
                    changed = true;
                } else {
                    simplify_stats.simplify_rounds_skipped_unchanged += 1;
                }
                read_vec = Some(inlined.read);
                imp_vec = Some(inlined.imported_refs);
            } else {
                simplify_stats.simplify_rounds_skipped_unchanged += 1;
            }

            let cur_view = cur_owned.as_ref().map_or(phase1_view, |f| f.view());
            let tce = if has_call_or_tailcall(cur_view) {
                let overlay = SelfImpModuleBodies {
                    self_id: body_id,
                    self_imports: imp_vec.as_ref().map_or(&[], |v| v.as_slice()),
                    bodies: &module,
                    imports: &imports,
                    id_to_index: &id_to_index,
                    external,
                };
                eliminate_self_tail_calls_if_any(cur_view, body_id, &overlay, alloc)?
            } else {
                None
            };
            if let Some((tce_func, _)) = tce
                && !views_equal(cur_view, tce_func.view())
            {
                let (post_tce, skipped) = simplify_body_counted(tce_func.view(), alloc)?;
                simplify_stats.simplify_body_runs += 1;
                simplify_stats.simplify_subpasses_skipped += skipped;
                cur_owned = Some(post_tce);
                changed = true;
            } else {
                simplify_stats.simplify_rounds_skipped_unchanged += 1;
            }

            let final_view = cur_owned.as_ref().map_or(phase1_view, |f| f.view());
            let mut final_summary = if changed {
                FnSummary::compute(final_view, &alloc)
            } else {
                phase1_summary
            };
            if final_summary.escape_mask != 0 && has_direct_call_like(final_view) {
                let my_scc = node_scc.get(idx).copied().unwrap_or(0);
                let overlay = SelfImpModuleBodies {
                    self_id: body_id,
                    self_imports: imp_vec.as_ref().map_or(&[], |v| v.as_slice()),
                    bodies: &module,
                    imports: &imports,
                    id_to_index: &id_to_index,
                    external,
                };
                let refined = summarize_escape_with_callees(
                    final_view,
                    |ref_id| {
                        let (callee_id, _) = overlay.callee(body_id, ref_id)?;
                        let &c_idx = id_to_index.get(&callee_id)?;
                        if node_scc.get(c_idx).copied() == Some(my_scc) {
                            return None;
                        }
                        summaries.get(&callee_id).map(|s| s.escape_mask)
                    },
                    alloc,
                );
                if refined.param_escapes != final_summary.escape_mask {
                    final_summary = final_summary.with_escape_mask(refined.param_escapes);
                }
            }
            deferred.push(DeferredSccNode {
                idx,
                func: cur_owned,
                summary: final_summary,
                read: read_vec,
                imported_refs: imp_vec,
            });
        }
        for item in deferred {
            if let Some(mb) = module.get_mut(item.idx) {
                summaries.insert(mb.id, item.summary);
                if let Some(f) = item.func {
                    mb.func = f;
                }
            }
            if let Some(read) = item.read
                && let Some(slot) = reads.get_mut(item.idx)
            {
                *slot = read;
            }
            if let Some(imported_refs) = item.imported_refs
                && let Some(slot) = imports.get_mut(item.idx)
            {
                *slot = imported_refs;
            }
        }
    }

    let mut out_bodies: OwnVec<OptimizedBody<A>, A> = OwnVec::with_capacity_in(n, alloc);
    let mut mod_iter = module.into_iter();
    let mut read_iter = reads.into_iter();
    let mut imp_iter = imports.into_iter();
    for idx in 0..n {
        let mb = mod_iter.next().expect("same length");
        let read = read_iter.next().expect("same length");
        let imported_refs = imp_iter.next().expect("same length");
        let prev_summary = prev_summaries[idx];
        let summary = *summaries.get(&mb.id).expect("summary computed");
        let summary_changed = summary.summary_hash != prev_summary.summary_hash;
        out_bodies.push(OptimizedBody {
            id: mb.id,
            func: mb.func,
            prev_summary,
            summary,
            read,
            imported_refs,
            summary_changed,
        });
    }

    Ok(ModuleLto {
        bodies: out_bodies,
        fastpath_splits: OwnVec::new_in(alloc),
        scc_count: sccs.len(),
        total_inlined_bodies,
        simplify_stats,
    })
}

/// Overlay for `eliminate_self_tail_calls_if_any` on a node whose own `imported_refs` have not yet
/// been committed to the module table (used for multi-node recursive SCCs in `lto_optimize_module`).
struct SelfImpModuleBodies<'a, A: Allocator> {
    self_id: BodyId,
    self_imports: &'a [ImportedRef],
    bodies: &'a [ModuleBody<A>],
    imports: &'a [Vec<ImportedRef, A>],
    id_to_index: &'a Map<BodyId, usize, FixedState, A>,
    external: &'a dyn Bodies,
}

impl<A: Allocator> SelfImpModuleBodies<'_, A> {
    fn resolve_origin(&self, mut from: BodyId, mut reference: RefId) -> (BodyId, RefId) {
        for _ in 0..32 {
            let found = if from == self.self_id {
                self.self_imports
                    .binary_search_by_key(&reference, |r| r.caller_ref)
                    .ok()
                    .and_then(|pos| self.self_imports.get(pos).copied())
            } else {
                self.id_to_index
                    .get(&from)
                    .and_then(|&idx| self.imports.get(idx))
                    .and_then(|imps| {
                        imps.binary_search_by_key(&reference, |r| r.caller_ref)
                            .ok()
                            .and_then(|pos| imps.get(pos).copied())
                    })
            };
            let Some(imp) = found else {
                break;
            };
            from = imp.source_body;
            reference = imp.source_ref;
        }
        (from, reference)
    }
}

impl<A: Allocator> Bodies for SelfImpModuleBodies<'_, A> {
    fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
        let (orig_from, orig_ref) = self.resolve_origin(from, reference);
        let (callee_id, ext_view) = self.external.callee(orig_from, orig_ref)?;
        if let Some(&idx) = self.id_to_index.get(&callee_id)
            && let Some(mb) = self.bodies.get(idx)
        {
            return Some((callee_id, mb.func.view()));
        }
        Some((callee_id, ext_view))
    }

    fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
        let (orig_from, orig_ref) = self.resolve_origin(from, reference);
        self.external.target(orig_from, orig_ref)
    }

    fn datum(&self, id: DatumId) -> Option<Datum<'_>> {
        self.external.datum(id)
    }

    fn body(&self, id: BodyId) -> Option<View<'_>> {
        if let Some(&idx) = self.id_to_index.get(&id) {
            return self.bodies.get(idx).map(|b| b.func.view());
        }
        self.external.body(id)
    }

    fn position(&self, item: u128, site: u32) -> Option<(u32, u32)> {
        self.external.position(item, site)
    }
}

/// Deterministic `#![no_std]` binary max-heap for Kahn DAG ready queues (`(priority, Reverse(id))`),
/// shared across `blaze-lir`, `blaze-ladder`, and `blaze-cli` (Rule 30: one-concept-one-home).
pub struct DagReadyHeap<A: Allocator> {
    entries: OwnVec<(u64, u32), A>,
}

impl<A: Allocator> DagReadyHeap<A> {
    pub fn with_capacity_in(cap: usize, alloc: A) -> Self {
        Self { entries: OwnVec::with_capacity_in(cap, alloc) }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    pub fn peek_priority(&self) -> Option<u64> {
        self.entries.first().map(|&(p, _)| p)
    }

    #[inline]
    fn higher(a: (u64, u32), b: (u64, u32)) -> bool {
        a.0 > b.0 || (a.0 == b.0 && a.1 < b.1)
    }

    pub fn push(&mut self, priority: u64, id: u32) {
        let mut idx = self.entries.len();
        self.entries.push((priority, id));
        while idx > 0 {
            let parent = (idx - 1) / 2;
            if let (Some(&cur), Some(&par)) = (self.entries.get(idx), self.entries.get(parent))
                && Self::higher(cur, par)
            {
                self.entries.swap(idx, parent);
                idx = parent;
            } else {
                break;
            }
        }
    }

    pub fn pop(&mut self) -> Option<(u64, u32)> {
        let len = self.entries.len();
        if len == 0 {
            return None;
        }
        if len == 1 {
            return self.entries.pop();
        }
        self.entries.swap(0, len - 1);
        let top = self.entries.pop();
        let new_len = self.entries.len();
        let mut idx = 0usize;
        loop {
            let left = idx.saturating_mul(2).saturating_add(1);
            if left >= new_len {
                break;
            }
            let right = left.saturating_add(1);
            let mut best = left;
            if right < new_len
                && let (Some(&l), Some(&r)) = (self.entries.get(left), self.entries.get(right))
                && Self::higher(r, l)
            {
                best = right;
            }
            if let (Some(&cur), Some(&child)) = (self.entries.get(idx), self.entries.get(best))
                && Self::higher(child, cur)
            {
                self.entries.swap(idx, best);
                idx = best;
            } else {
                break;
            }
        }
        top
    }
}

/// Read-only view of completed DAG task outputs handed to dependent tasks inside
/// [`LtoRunner::par_dag`]. Every dependency `dep` of the current task is guaranteed to be
/// published with Release/Acquire happens-before visibility before the current task starts.
pub trait DagOutputs<T>: Sync {
    fn get(&self, task_idx: usize) -> Option<&T>;
}

struct SequentialDagOutputs<'a, T> {
    slots: &'a [Option<T>],
}

impl<T: Sync> DagOutputs<T> for SequentialDagOutputs<'_, T> {
    #[inline]
    fn get(&self, task_idx: usize) -> Option<&T> {
        self.slots.get(task_idx).and_then(Option::as_ref)
    }
}

/// Deterministic sequential Kahn ready-queue DAG executor (`#![no_std]`, zero `unsafe`),
/// used as the default [`LtoRunner::par_dag`] implementation for single-threaded runners.
#[expect(clippy::too_many_arguments, reason = "Kahn DAG executor over task count, CSR reverse edges, LPT priorities, allocator, and task closure")]
pub fn run_dag_sequential<T: Send + Sync, F>(
    node_count: usize,
    deps_count: &[u32],
    dependents_offsets: &[u32],
    dependents: &[u32],
    priorities: &[u64],
    out_alloc: SharedAlloc<'static>,
    f: F,
) -> Result<OwnVec<T, SharedAlloc<'static>>, SimplifyError>
where
    F: Fn(usize, &dyn DagOutputs<T>, Alloc<'_>) -> T + Sync,
{
    if node_count == 0 {
        return Ok(OwnVec::new_in(out_alloc));
    }
    if deps_count.len() != node_count || priorities.len() != node_count || dependents_offsets.len() != node_count + 1 {
        return Err(SimplifyError::Refused { inst: 0, what: "LTO DAG table length mismatch" });
    }
    let mut remaining: OwnVec<u32, SharedAlloc<'static>> = OwnVec::with_capacity_in(node_count, out_alloc);
    remaining.extend_from_slice(deps_count);
    let mut ready = DagReadyHeap::with_capacity_in(node_count, out_alloc);
    for (u, &deg) in deps_count.iter().enumerate() {
        if deg == 0 {
            let prio = priorities.get(u).copied().unwrap_or(0);
            ready.push(prio, u32_of(u));
        }
    }
    let mut slots: OwnVec<Option<T>, SharedAlloc<'static>> = OwnVec::with_capacity_in(node_count, out_alloc);
    for _ in 0..node_count {
        slots.push(None);
    }
    let scratch = out_alloc.local();
    let mut completed = 0usize;
    while let Some((_, u_u32)) = ready.pop() {
        let u = to_idx(u_u32);
        let val = {
            let view = SequentialDagOutputs { slots: slots.as_slice() };
            f(u, &view, scratch)
        };
        if let Some(slot) = slots.get_mut(u) {
            *slot = Some(val);
        }
        completed += 1;
        let start = dependents_offsets.get(u).copied().map_or(0, to_idx);
        let end = dependents_offsets.get(u + 1).copied().map_or(start, to_idx);
        if let Some(deps) = dependents.get(start..end) {
            for &v_u32 in deps {
                let v = to_idx(v_u32);
                if let Some(rem) = remaining.get_mut(v)
                    && *rem > 0
                {
                    *rem -= 1;
                    if *rem == 0 {
                        let prio = priorities.get(v).copied().unwrap_or(0);
                        ready.push(prio, v_u32);
                    }
                }
            }
        }
    }
    if completed != node_count {
        return Err(SimplifyError::Refused { inst: 0, what: "LTO DAG contains cycle or unreachable task" });
    }
    let mut out = OwnVec::with_capacity_in(node_count, out_alloc);
    for slot in slots {
        let Some(item) = slot else {
            return Err(SimplifyError::Refused { inst: 0, what: "LTO DAG missed task output" });
        };
        out.push(item);
    }
    Ok(out)
}

/// Parallel execution strategy for [`lto_optimize_module_par`] (Rule 78: strategy-is-a-type-parameter).
///
/// Runs `f(idx, worker_scratch_alloc)` for every `idx` in `0..count` and returns results in exact
/// ascending `idx` order (Rule 25). Each worker provides a reusable scratch [`Alloc`] that is
/// reset between items while persistent outputs allocate in `out_alloc` (`SharedAlloc<'static>`).
pub trait LtoRunner {
    fn par_map<T: Send, F>(
        &self,
        count: usize,
        out_alloc: SharedAlloc<'static>,
        f: F,
    ) -> Result<OwnVec<T, SharedAlloc<'static>>, SimplifyError>
    where
        F: Fn(usize, Alloc<'_>) -> T + Sync;

    /// Maximum worker concurrency available to this runner (at least 1).
    fn max_workers(&self) -> usize {
        1
    }

    /// Executes an acyclic task DAG (`0..node_count`) with dynamic Kahn ready-queue LPT dispatch
    /// across all workers (zero level barriers), returning outputs in exact `0..node_count` order
    /// (Rule 25).
    #[expect(clippy::too_many_arguments, reason = "Kahn DAG dispatch over task count, CSR reverse edges, LPT priorities, allocator, and task closure")]
    fn par_dag<T: Send + Sync, F>(
        &self,
        node_count: usize,
        deps_count: &[u32],
        dependents_offsets: &[u32],
        dependents: &[u32],
        priorities: &[u64],
        out_alloc: SharedAlloc<'static>,
        f: F,
    ) -> Result<OwnVec<T, SharedAlloc<'static>>, SimplifyError>
    where
        F: Fn(usize, &dyn DagOutputs<T>, Alloc<'_>) -> T + Sync,
    {
        run_dag_sequential(node_count, deps_count, dependents_offsets, dependents, priorities, out_alloc, f)
    }
}

/// Optional live progress hook for [`lto_optimize_module_par_with_watch`] so CLI telemetry tracks
/// active workers during parallel LTO inlining and simplification (not only during emission).
pub trait LtoNodeWatch: Sync {
    fn begin_node(&self, _idx: usize) -> Option<usize> {
        None
    }

    fn end_node(&self, _slot: Option<usize>) {}
}

struct NoopLtoNodeWatch;
impl LtoNodeWatch for NoopLtoNodeWatch {}

struct LtoNodeWatchGuard<'w> {
    watch: &'w dyn LtoNodeWatch,
    slot: Option<usize>,
}

impl Drop for LtoNodeWatchGuard<'_> {
    fn drop(&mut self) {
        self.watch.end_node(self.slot);
    }
}

/// Sequential [`LtoRunner`] running every item inline on the caller's thread.
#[derive(Clone, Copy, Default, Debug)]
pub struct SequentialLtoRunner;

impl LtoRunner for SequentialLtoRunner {
    fn par_map<T: Send, F>(
        &self,
        count: usize,
        out_alloc: SharedAlloc<'static>,
        f: F,
    ) -> Result<OwnVec<T, SharedAlloc<'static>>, SimplifyError>
    where
        F: Fn(usize, Alloc<'_>) -> T + Sync,
    {
        let mut out = OwnVec::with_capacity_in(count, out_alloc);
        let scratch = out_alloc.local();
        for idx in 0..count {
            out.push(f(idx, scratch));
        }
        Ok(out)
    }
}

/// Result of optimizing one function node inside a dynamic Kahn DAG worker task.
/// `func == None` means Phase 2 left the Phase-1 body untouched (avoiding redundant copy into
/// `SharedAlloc`).
struct SccNodeResult {
    func: Option<Func<SharedAlloc<'static>>>,
    summary: FnSummary,
    read: OwnVec<BodyId, SharedAlloc<'static>>,
    imported_refs: OwnVec<ImportedRef, SharedAlloc<'static>>,
    stats: LtoSimplifyStats,
}

type DagTaskResult = Result<Option<SccNodeResult>, SimplifyError>;

/// Copies a slice of `Copy` items into an `OwnVec<T, A>`.
fn copy_own_vec<T: Copy, A: Allocator>(src: &[T], alloc: A) -> OwnVec<T, A> {
    let mut out = OwnVec::with_capacity_in(src.len(), alloc);
    out.extend_from_slice(src);
    out
}

/// Lock-free read-only overlay for a dynamic Kahn DAG worker task (`idx` in `my_scc`):
/// - For strictly lower SCCs (`node_scc[c] != my_scc`), reads the finalized Phase-2 `func` and
///   `imported_refs` published in `completed` (guaranteed visible by DAG happens-before).
/// - For same-SCC cyclic peers (`node_scc[c] == my_scc`), reads the frozen Phase-1 pre-simplified
///   `base_bodies[c]` with empty imports so all nodes of a giant recursive SCC run 100% in
///   parallel with zero data races and zero order-dependent cascade (Rule 25).
struct ParDagBodies<'a> {
    my_scc: u32,
    self_id: BodyId,
    self_imports: Option<&'a [ImportedRef]>,
    node_scc: &'a [u32],
    base_bodies: &'a [ModuleBody<SharedAlloc<'static>>],
    completed: &'a dyn DagOutputs<DagTaskResult>,
    id_to_index: &'a Map<BodyId, usize, FixedState, SharedAlloc<'static>>,
    external: &'a (dyn Bodies + Sync),
}

impl ParDagBodies<'_> {
    #[inline]
    fn completed_node(&self, idx: usize) -> Option<&SccNodeResult> {
        if self.node_scc.get(idx).copied() == Some(self.my_scc) {
            return None;
        }
        match self.completed.get(idx) {
            Some(Ok(Some(res))) => Some(res),
            _ => None,
        }
    }

    fn resolve_origin(&self, mut from: BodyId, mut reference: RefId) -> (BodyId, RefId) {
        for _ in 0..32 {
            let found = if from == self.self_id
                && let Some(self_imps) = self.self_imports
            {
                self_imps
                    .binary_search_by_key(&reference, |r| r.caller_ref)
                    .ok()
                    .and_then(|pos| self_imps.get(pos).copied())
            } else {
                self.id_to_index
                    .get(&from)
                    .and_then(|&idx| self.completed_node(idx))
                    .and_then(|res| {
                        res.imported_refs
                            .binary_search_by_key(&reference, |r| r.caller_ref)
                            .ok()
                            .and_then(|pos| res.imported_refs.get(pos).copied())
                    })
            };
            let Some(imp) = found else {
                break;
            };
            from = imp.source_body;
            reference = imp.source_ref;
        }
        (from, reference)
    }
}

impl Bodies for ParDagBodies<'_> {
    fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
        let (orig_from, orig_ref) = self.resolve_origin(from, reference);
        let (callee_id, ext_view) = self.external.callee(orig_from, orig_ref)?;
        if let Some(&idx) = self.id_to_index.get(&callee_id) {
            if let Some(done) = self.completed_node(idx)
                && let Some(ref f) = done.func
            {
                return Some((callee_id, f.view()));
            }
            if let Some(mb) = self.base_bodies.get(idx) {
                return Some((callee_id, mb.func.view()));
            }
        }
        Some((callee_id, ext_view))
    }

    fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
        let (orig_from, orig_ref) = self.resolve_origin(from, reference);
        self.external.target(orig_from, orig_ref)
    }

    fn datum(&self, id: DatumId) -> Option<Datum<'_>> {
        self.external.datum(id)
    }

    fn body(&self, id: BodyId) -> Option<View<'_>> {
        if let Some(&idx) = self.id_to_index.get(&id) {
            if let Some(done) = self.completed_node(idx)
                && let Some(ref f) = done.func
            {
                return Some(f.view());
            }
            return self.base_bodies.get(idx).map(|b| b.func.view());
        }
        self.external.body(id)
    }

    fn position(&self, item: u128, site: u32) -> Option<(u32, u32)> {
        self.external.position(item, site)
    }
}

/// Lock-free [`SummaryLookup`] reading finalized Phase-2 summaries from completed strictly lower
/// SCCs and frozen Phase-1 summaries for same-SCC cyclic peers.
struct ParDagSummaries<'a> {
    my_scc: u32,
    node_scc: &'a [u32],
    phase1_summaries: &'a [FnSummary],
    completed: &'a dyn DagOutputs<DagTaskResult>,
    id_to_index: &'a Map<BodyId, usize, FixedState, SharedAlloc<'static>>,
}

impl SummaryLookup for ParDagSummaries<'_> {
    #[inline]
    fn get_summary(&self, id: BodyId) -> Option<FnSummary> {
        let &idx = self.id_to_index.get(&id)?;
        if self.node_scc.get(idx).copied() != Some(self.my_scc)
            && let Some(Ok(Some(done))) = self.completed.get(idx)
        {
            return Some(done.summary);
        }
        self.phase1_summaries.get(idx).copied()
    }
}

/// Parallel deterministic bottom-up SCC ThinLTO optimization over `module`.
///
/// 1. Runs intra-procedural pre-inline `simplify_body` + `FnSummary` across all `n` bodies in
///    parallel using per-worker scratch frames.
/// 2. Builds an `O(V + E)` 2-tier Kahn dependency DAG over all `n` function nodes (with virtual
///    entry/exit gates for multi-node recursive SCCs so every member of a giant mutual-recursion
///    SCC executes 100% in parallel against finalized lower SCCs + frozen Phase-1 peers) and
///    dispatches tasks dynamically with critical-path LPT priority via [`LtoRunner::par_dag`],
///    eliminating level barriers while staying bit-for-bit identical to [`lto_optimize_module`]
///    (Rule 25).
pub fn lto_optimize_module_par<R: LtoRunner>(
    module: OwnVec<ModuleBody<SharedAlloc<'static>>, SharedAlloc<'static>>,
    external: &(dyn Bodies + Sync),
    weights: &(dyn SiteWeights + Sync),
    policy: InlinePolicy,
    alloc: SharedAlloc<'static>,
    runner: &R,
) -> Result<ModuleLto<SharedAlloc<'static>>, SimplifyError> {
    lto_optimize_module_par_with_watch(module, external, weights, policy, alloc, runner, &NoopLtoNodeWatch)
}

/// Same as [`lto_optimize_module_par`], notifying `watch` around each node's Phase-1 and Phase-2
/// worker execution for live worker-utilization telemetry (Rule 16).
#[expect(clippy::too_many_arguments, reason = "parallel Kahn-DAG ThinLTO over module, external bodies, PGO weights, policy, allocator, runner, and progress watch")]
pub fn lto_optimize_module_par_with_watch<R: LtoRunner>(
    module: OwnVec<ModuleBody<SharedAlloc<'static>>, SharedAlloc<'static>>,
    external: &(dyn Bodies + Sync),
    weights: &(dyn SiteWeights + Sync),
    policy: InlinePolicy,
    alloc: SharedAlloc<'static>,
    runner: &R,
    watch: &dyn LtoNodeWatch,
) -> Result<ModuleLto<SharedAlloc<'static>>, SimplifyError> {
    lto_optimize_module_par_with_budget_and_watch(
        module,
        external,
        weights,
        policy,
        RegBudget::AARCH64,
        alloc,
        runner,
        watch,
    )
}

/// Same as [`lto_optimize_module_par_with_watch`], parameterized by target [`RegBudget`] so
/// loop-bearing callers apply [`plan_reg_pressure_inline`] bit-identically with
/// [`lto_optimize_module_with_budget`].
#[expect(clippy::too_many_arguments, reason = "parallel Kahn-DAG ThinLTO over module, external bodies, PGO weights, policy, reg budget, allocator, runner, and progress watch")]
pub fn lto_optimize_module_par_with_budget_and_watch<R: LtoRunner>(
    mut module: OwnVec<ModuleBody<SharedAlloc<'static>>, SharedAlloc<'static>>,
    external: &(dyn Bodies + Sync),
    weights: &(dyn SiteWeights + Sync),
    policy: InlinePolicy,
    reg_budget: RegBudget,
    alloc: SharedAlloc<'static>,
    runner: &R,
    watch: &dyn LtoNodeWatch,
) -> Result<ModuleLto<SharedAlloc<'static>>, SimplifyError> {
    let n = module.len();
    if n == 0 {
        return Ok(ModuleLto {
            bodies: OwnVec::new_in(alloc),
            fastpath_splits: OwnVec::new_in(alloc),
            scc_count: 0,
            total_inlined_bodies: 0,
            simplify_stats: LtoSimplifyStats::default(),
        });
    }
    let mut id_to_index: Map<BodyId, usize, FixedState, SharedAlloc<'static>> = Map::new(MapOpts {
        hasher: FixedState,
        alloc,
        capacity: Some(n),
    });
    for (idx, mb) in module.iter().enumerate() {
        id_to_index.insert(mb.id, idx);
    }

    // Build intra-module call graph (including transitive external callback edges) in CSR form.
    let (adj_offsets, adj) = build_module_call_graph(module.as_slice(), &id_to_index, external, alloc);

    // Condense call graph into reverse-topological SCCs (callees before callers).
    let sccs = tarjan_sccs(n, &adj_offsets, &adj, alloc);
    let scc_count = sccs.len();

    // Phase 0 + Phase 1 (100% intra-procedural): compute initial summary, run pre-inline
    // `simplify_body_counted` in worker scratch, and refresh summary across all `n` bodies in
    // parallel. If `simplify_body_counted` left the IR identical to input, keep `mb.func` without
    // allocating a duplicate `Func` in `SharedAlloc`.
    let module_ref = module.as_slice();
    let pre_results = runner.par_map(
        n,
        alloc,
        |idx, scratch| -> Result<(FnSummary, FnSummary, Option<Func<SharedAlloc<'static>>>, usize), SimplifyError> {
            let _guard = LtoNodeWatchGuard { watch, slot: watch.begin_node(idx) };
            let Some(mb) = module_ref.get(idx) else {
                return Err(SimplifyError::Refused { inst: 0, what: "module index out of range" });
            };
            let view = mb.func.view();
            let prev = FnSummary::compute(view, &scratch);
            let (simplified, skipped) = simplify_body_counted(view, scratch)?;
            if views_equal(view, simplified.view()) {
                Ok((prev, prev, None, skipped))
            } else {
                let post = FnSummary::compute(simplified.view(), &scratch);
                let owned = simplified.view().to_func_in(alloc);
                Ok((prev, post, Some(owned), skipped))
            }
        },
    )?;

    let mut simplify_stats = LtoSimplifyStats::default();
    let mut prev_summaries: OwnVec<FnSummary, SharedAlloc<'static>> = OwnVec::with_capacity_in(n, alloc);
    let mut phase1_summaries: OwnVec<FnSummary, SharedAlloc<'static>> = OwnVec::with_capacity_in(n, alloc);
    let mut unchanged: OwnVec<bool, SharedAlloc<'static>> = OwnVec::with_capacity_in(n, alloc);
    for (idx, res) in pre_results.into_iter().enumerate() {
        let (prev, post, simplified, skipped) = res?;
        unchanged.push(simplified.is_none());
        simplify_stats.simplify_body_runs += 1;
        simplify_stats.simplify_subpasses_skipped += skipped;
        prev_summaries.push(prev);
        phase1_summaries.push(post);
        if let Some(f) = simplified
            && let Some(mb) = module.get_mut(idx)
        {
            mb.func = f;
        }
    }

    // Map each node to its Tarjan SCC and assign `O(V + E)` 2-tier Kahn DAG task IDs:
    // - `0..n`: function nodes (one task per body, so multi-node SCCs fan out across all cores).
    // - `n..total_tasks`: zero-work `(enter, exit)` gate tasks for multi-node SCCs (`|comp| > 1`).
    let mut node_scc: OwnVec<u32, SharedAlloc<'static>> = OwnVec::from_elem_in(0u32, n, alloc);
    let mut scc_enter: OwnVec<u32, SharedAlloc<'static>> = OwnVec::with_capacity_in(scc_count, alloc);
    let mut scc_exit: OwnVec<u32, SharedAlloc<'static>> = OwnVec::with_capacity_in(scc_count, alloc);
    let mut next_gate = n;
    for scc_idx in 0..scc_count {
        let scc_u32 = u32_of(scc_idx);
        let comp = sccs.component(scc_idx);
        for &node in comp {
            if let Some(slot) = node_scc.get_mut(to_idx(node)) {
                *slot = scc_u32;
            }
        }
        if let [sole] = *comp {
            scc_enter.push(sole);
            scc_exit.push(sole);
        } else {
            let enter = u32_of(next_gate);
            let exit = u32_of(next_gate + 1);
            next_gate += 2;
            scc_enter.push(enter);
            scc_exit.push(exit);
        }
    }
    let total_tasks = next_gate;

    // Collect deduplicated `(dep_task -> dependent_task)` DAG edges in `O(V + E)`.
    let mut dag_edges: OwnVec<(u32, u32), SharedAlloc<'static>> = OwnVec::with_capacity_in(adj.len().saturating_add(n.saturating_mul(2)), alloc);
    let mut deps_count: OwnVec<u32, SharedAlloc<'static>> = OwnVec::from_elem_in(0u32, total_tasks, alloc);
    let mut out_deg: OwnVec<u32, SharedAlloc<'static>> = OwnVec::from_elem_in(0u32, total_tasks, alloc);
    let mut seen_callee_scc: OwnVec<u32, SharedAlloc<'static>> = OwnVec::from_elem_in(u32::MAX, scc_count, alloc);
    for scc_idx in 0..scc_count {
        let scc_u32 = u32_of(scc_idx);
        let comp = sccs.component(scc_idx);
        let enter = scc_enter.get(scc_idx).copied().unwrap_or(0);
        let exit = scc_exit.get(scc_idx).copied().unwrap_or(0);
        for &node in comp {
            let ni = to_idx(node);
            let start = adj_offsets.get(ni).copied().map_or(0, to_idx);
            let end = adj_offsets.get(ni + 1).copied().map_or(start, to_idx);
            if let Some(callees) = adj.get(start..end) {
                for &callee in callees {
                    let cs = node_scc.get(to_idx(callee)).copied().map_or(scc_idx, to_idx);
                    if cs != scc_idx
                        && let Some(mark) = seen_callee_scc.get_mut(cs)
                        && *mark != scc_u32
                    {
                        *mark = scc_u32;
                        let dep = scc_exit.get(cs).copied().unwrap_or(0);
                        dag_edges.push((dep, enter));
                        if let Some(c) = deps_count.get_mut(to_idx(enter)) {
                            *c = c.saturating_add(1);
                        }
                        if let Some(d) = out_deg.get_mut(to_idx(dep)) {
                            *d = d.saturating_add(1);
                        }
                    }
                }
            }
        }
        if comp.len() > 1 {
            for &node in comp {
                dag_edges.push((enter, node));
                if let Some(c) = deps_count.get_mut(to_idx(node)) {
                    *c = c.saturating_add(1);
                }
                if let Some(d) = out_deg.get_mut(to_idx(enter)) {
                    *d = d.saturating_add(1);
                }
                dag_edges.push((node, exit));
                if let Some(c) = deps_count.get_mut(to_idx(exit)) {
                    *c = c.saturating_add(1);
                }
                if let Some(d) = out_deg.get_mut(to_idx(node)) {
                    *d = d.saturating_add(1);
                }
            }
        }
    }

    let mut dependents_offsets: OwnVec<u32, SharedAlloc<'static>> = OwnVec::with_capacity_in(total_tasks + 1, alloc);
    let mut sum_off = 0usize;
    for &deg in out_deg.iter() {
        dependents_offsets.push(u32_of(sum_off));
        sum_off = sum_off.saturating_add(to_idx(deg));
    }
    dependents_offsets.push(u32_of(sum_off));
    let mut cursor: OwnVec<usize, SharedAlloc<'static>> = OwnVec::with_capacity_in(total_tasks, alloc);
    for t in 0..total_tasks {
        cursor.push(dependents_offsets.get(t).copied().map_or(0, to_idx));
    }
    let mut dependents: OwnVec<u32, SharedAlloc<'static>> = OwnVec::from_elem_in(0u32, sum_off, alloc);
    for &(dep, dependent) in dag_edges.iter() {
        let di = to_idx(dep);
        if let Some(pos_slot) = cursor.get_mut(di) {
            let pos = *pos_slot;
            *pos_slot = pos.saturating_add(1);
            if let Some(dst) = dependents.get_mut(pos) {
                *dst = dependent;
            }
        }
    }
    drop(dag_edges);
    drop(out_deg);
    drop(cursor);

    // Compute critical-path LPT priority (`own_insts + max(dependent priority)`) in reverse
    // topological order so critical chains and giant functions dispatch first with zero barriers.
    let mut priorities: OwnVec<u64, SharedAlloc<'static>> = OwnVec::from_elem_in(0u64, total_tasks, alloc);
    let compute_prio = |task: usize, own: u64, priorities: &mut [u64]| {
        let start = dependents_offsets.get(task).copied().map_or(0, to_idx);
        let end = dependents_offsets.get(task + 1).copied().map_or(start, to_idx);
        let mut best_child = 0u64;
        if let Some(deps) = dependents.get(start..end) {
            for &v_u32 in deps {
                let p = priorities.get(to_idx(v_u32)).copied().unwrap_or(0);
                if p > best_child {
                    best_child = p;
                }
            }
        }
        if let Some(slot) = priorities.get_mut(task) {
            *slot = own.saturating_add(best_child);
        }
    };
    for scc_idx in (0..scc_count).rev() {
        let comp = sccs.component(scc_idx);
        if let [sole] = *comp {
            let idx = to_idx(sole);
            let own = u64::try_from(module.get(idx).map_or(1, |m| m.func.view().len().max(1))).unwrap_or(1);
            compute_prio(idx, own, priorities.as_mut_slice());
        } else {
            let exit = to_idx(scc_exit.get(scc_idx).copied().unwrap_or(0));
            compute_prio(exit, 0, priorities.as_mut_slice());
            for &node in comp {
                let idx = to_idx(node);
                let own = u64::try_from(module.get(idx).map_or(1, |m| m.func.view().len().max(1))).unwrap_or(1);
                compute_prio(idx, own, priorities.as_mut_slice());
            }
            let enter = to_idx(scc_enter.get(scc_idx).copied().unwrap_or(0));
            compute_prio(enter, 0, priorities.as_mut_slice());
        }
    }

    // Phase 2: dynamic Kahn ready-queue DAG execution across all workers (zero level barriers,
    // full intra-SCC parallelism for giant mutual-recursion SCCs).
    let module_ref = module.as_slice();
    let node_scc_ref = node_scc.as_slice();
    let phase1_ref = phase1_summaries.as_slice();
    let id_to_index_ref = &id_to_index;
    let dag_results = runner.par_dag(
        total_tasks,
        deps_count.as_slice(),
        dependents_offsets.as_slice(),
        dependents.as_slice(),
        priorities.as_slice(),
        alloc,
        |task_idx, completed, scratch| -> DagTaskResult {
            if task_idx >= n {
                return Ok(None);
            }
            let _guard = LtoNodeWatchGuard { watch, slot: watch.begin_node(task_idx) };
            let Some(mb) = module_ref.get(task_idx) else {
                return Err(SimplifyError::Refused { inst: 0, what: "module index out of range" });
            };
            let body_id = mb.id;
            let my_scc = node_scc_ref.get(task_idx).copied().unwrap_or(0);
            let phase1_view = mb.func.view();
            let has_ci = has_call_or_invoke(phase1_view);
            let has_ct = has_call_or_tailcall(phase1_view);
            let mut node_stats = LtoSimplifyStats::default();
            if !has_ci && !has_ct {
                // Pure leaf: zero calls/invokes/tailcalls -> bypass inliner, TCE, both
                // `simplify_body` rounds, redundant `FnSummary::compute`, and `SharedAlloc` clone.
                node_stats.phase2_leaf_fast_skips = 1;
                node_stats.simplify_rounds_skipped_unchanged = 2;
                let summary = phase1_ref
                    .get(task_idx)
                    .copied()
                    .unwrap_or_else(|| FnSummary::compute(phase1_view, &scratch));
                return Ok(Some(SccNodeResult {
                    func: None,
                    summary,
                    read: OwnVec::new_in(alloc),
                    imported_refs: OwnVec::new_in(alloc),
                    stats: node_stats,
                }));
            }

            let mut changed = false;
            let mut cur_scratch: Option<Func<Alloc<'_>>> = None;
            let mut read_shared: OwnVec<BodyId, SharedAlloc<'static>> = OwnVec::new_in(alloc);
            let mut imp_shared: OwnVec<ImportedRef, SharedAlloc<'static>> = OwnVec::new_in(alloc);

            let phase1_has_loops = phase1_ref.get(task_idx).is_some_and(|s| s.has_loops);
            if has_ci {
                let weights = &InputSiteWeights {
                    input: weights,
                    valid: |caller: BodyId| caller == body_id && unchanged[task_idx],
                };
                let caller_policy = if phase1_has_loops {
                    plan_reg_pressure_inline(
                        phase1_view,
                        body_id,
                        weights,
                        policy,
                        reg_budget,
                        scratch,
                    )
                    .effective_policy
                } else {
                    policy
                };
                let overlay = ParDagBodies {
                    my_scc,
                    self_id: body_id,
                    self_imports: None,
                    node_scc: node_scc_ref,
                    base_bodies: module_ref,
                    completed,
                    id_to_index: id_to_index_ref,
                    external,
                };
                let base_sums = ParDagSummaries {
                    my_scc,
                    node_scc: node_scc_ref,
                    phase1_summaries: phase1_ref,
                    completed,
                    id_to_index: id_to_index_ref,
                };
                let mut local_sums: Map<BodyId, FnSummary, FixedState, Alloc<'_>> = Map::new(MapOpts {
                    hasher: FixedState,
                    alloc: scratch,
                    capacity: None,
                });
                let inlined = inline_guided_with_base_cache(
                    phase1_view,
                    body_id,
                    &overlay,
                    weights,
                    caller_policy,
                    Some(&base_sums),
                    &mut local_sums,
                    scratch,
                )
                .map_err(from_inline)?;
                let spliced_count = inlined.read.len();
                let inlined_changed =
                    spliced_count > 0 && !views_equal(phase1_view, inlined.func.view());
                if inlined_changed {
                    let (simplified, skipped) = simplify_body_counted(inlined.func.view(), scratch)?;
                    node_stats.simplify_body_runs += 1;
                    node_stats.simplify_subpasses_skipped += skipped;
                    cur_scratch = Some(simplified);
                    changed = true;
                } else {
                    node_stats.simplify_rounds_skipped_unchanged += 1;
                }
                read_shared = copy_own_vec(inlined.read.as_slice(), alloc);
                imp_shared = copy_own_vec(inlined.imported_refs.as_slice(), alloc);
            } else {
                node_stats.simplify_rounds_skipped_unchanged += 1;
            }

            let cur_view = cur_scratch.as_ref().map_or(phase1_view, |f| f.view());
            if has_call_or_tailcall(cur_view) {
                let tce_overlay = ParDagBodies {
                    my_scc,
                    self_id: body_id,
                    self_imports: Some(imp_shared.as_slice()),
                    node_scc: node_scc_ref,
                    base_bodies: module_ref,
                    completed,
                    id_to_index: id_to_index_ref,
                    external,
                };
                if let Some((tce_func, _)) =
                    eliminate_self_tail_calls_if_any(cur_view, body_id, &tce_overlay, scratch)?
                    && !views_equal(cur_view, tce_func.view())
                {
                    let (post_tce, skipped) = simplify_body_counted(tce_func.view(), scratch)?;
                    node_stats.simplify_body_runs += 1;
                    node_stats.simplify_subpasses_skipped += skipped;
                    cur_scratch = Some(post_tce);
                    changed = true;
                } else {
                    node_stats.simplify_rounds_skipped_unchanged += 1;
                }
            } else {
                node_stats.simplify_rounds_skipped_unchanged += 1;
            }

            let (func_out, mut final_summary) = if changed
                && let Some(ref f) = cur_scratch
            {
                let sum = FnSummary::compute(f.view(), &scratch);
                (Some(f.view().to_func_in(alloc)), sum)
            } else {
                let sum = phase1_ref
                    .get(task_idx)
                    .copied()
                    .unwrap_or_else(|| FnSummary::compute(phase1_view, &scratch));
                (None, sum)
            };
            let final_view = cur_scratch.as_ref().map_or(phase1_view, |f| f.view());
            if final_summary.escape_mask != 0 && has_direct_call_like(final_view) {
                let esc_overlay = ParDagBodies {
                    my_scc,
                    self_id: body_id,
                    self_imports: Some(imp_shared.as_slice()),
                    node_scc: node_scc_ref,
                    base_bodies: module_ref,
                    completed,
                    id_to_index: id_to_index_ref,
                    external,
                };
                let refined = summarize_escape_with_callees(
                    final_view,
                    |ref_id| {
                        let (callee_id, _) = esc_overlay.callee(body_id, ref_id)?;
                        let &c_idx = id_to_index_ref.get(&callee_id)?;
                        if node_scc_ref.get(c_idx).copied() == Some(my_scc) {
                            return None;
                        }
                        match completed.get(c_idx) {
                            Some(Ok(Some(done))) => Some(done.summary.escape_mask),
                            _ => None,
                        }
                    },
                    scratch,
                );
                if refined.param_escapes != final_summary.escape_mask {
                    final_summary = final_summary.with_escape_mask(refined.param_escapes);
                }
            }
            Ok(Some(SccNodeResult {
                func: func_out,
                summary: final_summary,
                read: read_shared,
                imported_refs: imp_shared,
                stats: node_stats,
            }))
        },
    )?;

    let mut total_inlined_bodies = 0usize;
    let mut out_bodies: OwnVec<OptimizedBody<SharedAlloc<'static>>, SharedAlloc<'static>> = OwnVec::with_capacity_in(n, alloc);
    let mut mod_iter = module.into_iter();
    let mut dag_iter = dag_results.into_iter();
    for idx in 0..n {
        let Some(mb) = mod_iter.next() else {
            return Err(SimplifyError::Refused { inst: 0, what: "module length mismatch" });
        };
        let Some(task_res) = dag_iter.next() else {
            return Err(SimplifyError::Refused { inst: 0, what: "DAG output length mismatch" });
        };
        let Some(done) = task_res? else {
            return Err(SimplifyError::Refused { inst: 0, what: "missing function node DAG output" });
        };
        simplify_stats.add_assign(done.stats);
        total_inlined_bodies += done.read.len();
        let final_func = done.func.unwrap_or(mb.func);
        let prev_summary = prev_summaries.get(idx).copied().unwrap_or_else(|| FnSummary::compute(final_func.view(), &alloc));
        let summary = done.summary;
        let summary_changed = summary.summary_hash != prev_summary.summary_hash;
        let mut read = Vec::with_capacity_in(done.read.len(), alloc);
        read.extend_from_slice(done.read.as_slice());
        let mut imported_refs = Vec::with_capacity_in(done.imported_refs.len(), alloc);
        imported_refs.extend_from_slice(done.imported_refs.as_slice());
        out_bodies.push(OptimizedBody {
            id: mb.id,
            func: final_func,
            prev_summary,
            summary,
            read,
            imported_refs,
            summary_changed,
        });
    }

    Ok(ModuleLto {
        bodies: out_bodies,
        fastpath_splits: OwnVec::new_in(alloc),
        scc_count,
        total_inlined_bodies,
        simplify_stats,
    })
}

/// Ranks optimized bodies for on-the-fly JIT Tier-1 recompilation and atomic trampoline patching
/// (`blaze-inproc::JitPool::retarget`).
///
/// Cold functions (`summary.is_cold`) and bodies below `min_weight` are excluded. Functions with
/// loops receive a `4x` priority boost because loop bodies amortize JIT compile time fastest.
pub fn advise_jit_tier_up<A: Allocator + Copy>(
    bodies: &[OptimizedBody<A>],
    pgo: &PgoSiteTable<A>,
    min_weight: u64,
    alloc: A,
) -> OwnVec<TierUpCandidate, A> {
    let mut out = OwnVec::with_capacity_in(bodies.len(), alloc);
    for b in bodies {
        if b.summary.is_cold || b.summary.has_forbidden_ops {
            continue;
        }
        let weight = pgo.body_weight(b.id);
        if weight < min_weight {
            continue;
        }
        let loop_boost = if b.summary.has_loops { 4u64 } else { 1u64 };
        let priority = weight.saturating_mul(loop_boost);
        out.push(TierUpCandidate {
            body: b.id,
            weight,
            insts: b.summary.insts,
            has_loops: b.summary.has_loops,
            priority,
            summary_hash: b.summary.summary_hash,
        });
    }
    out.sort_unstable_by(|a, b| {
        b.priority
            .cmp(&a.priority)
            .then_with(|| b.weight.cmp(&a.weight))
            .then_with(|| a.insts.cmp(&b.insts))
            .then_with(|| a.body.cmp(&b.body))
    });
    out
}

/// Supplies PGO-observed indirect-call targets (`dyn Trait` / `using` / fn pointers) for each
/// body in a module during [`lto_optimize_module_opt`].
pub trait IndirectProfiles {
    /// Pre-resolved per-caller [`IndirectTarget`]s (with caller-local `RefId`s).
    fn targets(&self, _body: BodyId) -> &[IndirectTarget] {
        &[]
    }

    /// Persisted `BPG1` [`IndirectSiteEntry`] observations keyed by callee `BodyId` (resolved to
    /// caller `RefId`s and paired with expected vtable guards automatically by CHA/PIC).
    fn indirect_sites(&self, _body: BodyId) -> &[IndirectSiteEntry] {
        &[]
    }
}

/// Empty indirect-call profile provider (disables PGO speculative devirtualization while still
/// permitting closed-world CHA).
pub struct NoIndirectProfiles;
impl IndirectProfiles for NoIndirectProfiles {}

/// Configuration for [`lto_optimize_module_opt`].
#[derive(Clone, Copy, Debug)]
pub struct OptLtoOpts {
    pub reg_budget: RegBudget,
    pub min_devirt_hit_percent: u8,
    pub auto_vectorize: bool,
    pub scalar_unroll: bool,
    /// Leave register-only paths in the parent and tail-call the outlined remainder.
    pub split_fastpaths: bool,
    pub superopt: Option<SuperoptOpts>,
}

impl Default for OptLtoOpts {
    fn default() -> Self {
        Self {
            reg_budget: RegBudget::AARCH64,
            min_devirt_hit_percent: 80,
            auto_vectorize: true,
            scalar_unroll: true,
            split_fastpaths: true,
            superopt: Some(SuperoptOpts::apple_silicon()),
        }
    }
}

/// Stamps `Flags::PURE` onto every direct `Op::Call` in `func` whose resolved callee carries
/// verified `FnAttrs::PURE` (Rule 74: propagates the verified proof bit across call edges without
/// re-verifying purity).
fn stamp_pure_call_flags<A: Allocator>(
    func: &mut Func<A>,
    body_id: BodyId,
    bodies: &dyn Bodies,
) -> u32 {
    let mut stamped = 0u32;
    let len = func.ops.len();
    for inst in 0..len {
        if func.ops.get(inst).copied().and_then(Op::from_byte) != Some(Op::Call) {
            continue;
        }
        let cur_flags = Flags(func.flags.get(inst).copied().unwrap_or(0));
        if cur_flags.contains(Flags::PURE) {
            continue;
        }
        let Some(extra_at) = func.data.get(inst).copied().and_then(|d| usize::try_from(d).ok())
        else {
            continue;
        };
        let Some(&ref_word) = func.extra.get(extra_at) else {
            continue;
        };
        let Some((_, callee_view)) = bodies.callee(body_id, RefId(ref_word)) else {
            continue;
        };
        if FnAttrs(callee_view.head.attrs).is_pure()
            && let Some(fl) = func.flags.get_mut(inst)
        {
            *fl = cur_flags.union(Flags::PURE).0;
            stamped = stamped.saturating_add(1);
        }
    }
    stamped
}

/// Runs the full cross-function post-inline optimizer pipeline on one body:
/// `SROA -> prop -> if_convert(4) -> thread_jumps -> prop -> DCE -> stream_fusion -> semproof -> aegraph -> LICM -> BCE -> Loop Unswitching -> if_convert(32) -> Memory LICM/DSE -> local AoS->SoA -> 4x SIMD Auto-Vectorization -> 4x Scalar Unrolling -> Bounded E-Graph Superopt`.
fn opt_optimize_body<A: Allocator + Copy>(
    view: View<'_>,
    opts: OptLtoOpts,
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    let _ = opts.reg_budget;
    let mut cur = if !view.slots.is_empty() {
        scalar_replace(view, alloc)?
    } else {
        view.to_func_in(alloc)
    };
    cur = propagate(cur.view(), alloc)?;
    if cur.view().blocks() >= 3 {
        let ifc4 = if_convert(cur.view(), 4, alloc)?;
        if ifc4.stats.branches_converted > 0 {
            cur = ifc4.func;
        }
    }
    if cur.view().blocks() > 1 || block0_has_cfg_branch(cur.view()) {
        let threaded = thread_jumps(cur.view(), alloc)?;
        if !views_equal(cur.view(), threaded.view()) {
            cur = propagate(threaded.view(), alloc)?;
        }
    }
    cur = dead(cur.view(), alloc)?;
    if cur.view().blocks() >= 3 {
        let sf = fuse_streams(cur.view(), alloc)?;
        if sf.stats.tag_checks_folded > 0
            || sf.stats.branches_canonicalized > 0
            || sf.stats.filter_diamonds_folded > 0
        {
            cur = sf.func;
        }
    }
    let sp = apply_semantic_proofs_auto(cur.view(), alloc)?;
    if sp.stats.nonzero_guards_elided > 0
        || sp.stats.range_checks_elided > 0
        || sp.stats.switch_defaults_elided > 0
        || sp.stats.pure_calls_deduped > 0
        || sp.stats.pure_calls_hoisted > 0
    {
        cur = sp.func;
    }
    let has_loops = {
        let erased = Erased::new(alloc);
        let ae = aegraph_optimize(cur.view(), AegraphOpts::new(true), erased.handle())?;
        let has_loops = ae.stats.natural_loops > 0;
        cur = ae.func.view().to_func_in(alloc);
        has_loops
    };
    if has_loops {
        let (hoisted, hoisted_count) = hoist_loop_invariants(cur.view(), alloc)?;
        if hoisted_count > 0 {
            cur = hoisted;
        }
    }
    let bce_changed = if cur.view().blocks() > 1 {
        let bce = eliminate_redundant_checks(cur.view(), alloc)?;
        let changed = bce.stats.checks_eliminated > 0;
        if changed {
            cur = bce.func;
        }
        changed
    } else {
        false
    };
    let unsw_changed = if has_loops {
        let unsw = unswitch_loops(cur.view(), 2, alloc)?;
        let changed = unsw.stats.loops_unswitched > 0;
        if changed {
            cur = unsw.func;
        }
        changed
    } else {
        false
    };
    let ifc_changed = if cur.view().blocks() >= 3 {
        let ifc = if_convert(cur.view(), 32, alloc)?;
        let changed = ifc.stats.branches_converted > 0;
        if changed {
            cur = ifc.func;
        }
        changed
    } else {
        false
    };
    if bce_changed || unsw_changed || ifc_changed {
        let erased = Erased::new(alloc);
        cur = aegraph_optimize(cur.view(), AegraphOpts::new(true), erased.handle())?
            .func
            .view()
            .to_func_in(alloc);
    }
    let stores = (0..cur.view().len()).filter(|&i| cur.view().op(i) == Op::Store).count();
    if has_loops || stores >= 2 {
        cur = optimize_memssa(cur.view(), alloc)?.func;
    }
    if has_loops && !cur.view().slots.is_empty() {
        let soa = rewrite_local_aos_to_soa(cur.view(), alloc)?;
        if soa.stats.columns_created > 0 {
            cur = soa.func;
        }
    }
    let mut vectorized = false;
    if opts.auto_vectorize {
        if has_loops {
            // Vectorize every eligible loop in the function (bounded at 16 rounds; vectorized
            // loops' scalar tails gain a third predecessor so they are never re-matched).
            for _ in 0..16 {
                let vout = auto_vectorize_loops(cur.view(), alloc)?;
                if vout.stats.loops_vectorized == 0 {
                    break;
                }
                vectorized = true;
                cur = vout.func;
            }
            if vectorized {
                cur = propagate(cur.view(), alloc)?;
                cur = dead(cur.view(), alloc)?;
            }
            if !vectorized {
                let mout = vectorize_memchr_loops(cur.view(), alloc)?;
                vectorized = mout.stats.loops_vectorized > 0;
                cur = mout.func;
            }
        }
        if !vectorized && stores >= 2 {
            cur = slp_vectorize(cur.view(), alloc)?.func;
        }
    }
    if has_loops && cur.view().ops.contains(&Op::Urem.to_byte()) {
        cur = reduce_mod_ivs(cur.view(), alloc)?.func;
    }
    if has_loops && opts.scalar_unroll && !vectorized {
        cur = unroll_scalar_loops(cur.view(), alloc)?.func;
    }
    if has_loops && opts.auto_vectorize {
        cur = tail_duplicate_dispatch(cur.view(), alloc)?.func;
    }
    if has_loops && let Some(sopts) = opts.superopt {
        if let Ok(sout) = superopt_a64(cur.view(), sopts, |_| true, alloc) {
            cur = sout.func;
        }
    }
    if cur.view().len() > 16 || has_loops {
        cur = schedule_dag(cur.view(), alloc)?.func;
    }
    Ok(cur)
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
fn trunc_u32(v: u64) -> u32 {
    let b = v.to_le_bytes();
    u32::from_le_bytes([b[0], b[1], b[2], b[3]])
}

#[inline]
fn at<T: Copy>(s: &[T], i: usize, default: T) -> T {
    s.get(i).copied().unwrap_or(default)
}

#[inline]
fn set_at<T>(s: &mut [T], i: usize, val: T) {
    if let Some(slot) = s.get_mut(i) {
        *slot = val;
    }
}

/// Clones `callee` with entry parameter `param_idx` specialized to compile-time integer constant
/// `const_val` (preserving the original C/Rust signature so callers keep an identical ABI) and runs
/// the full optimizer pipeline (`SROA -> aegraph -> BCE -> unswitch -> ifconv -> SIMD -> superopt`)
/// over the specialized clone!
///
/// Ideal for hot functions called with constant mode flags, enum tags, strides, or divisors that
/// are too large to inline directly.
pub fn specialize_body_const_param<A: Allocator + Copy>(
    callee: View<'_>,
    param_idx: usize,
    const_val: u64,
    opts: OptLtoOpts,
    alloc: A,
) -> Result<Func<A>, SimplifyError> {
    use crate::{
        Block, Flags, Ty,
        op::{Field, Layout},
        verify,
    };

    if callee.blocks() == 0 {
        return Ok(callee.to_func_in(alloc));
    }
    let entry_params = callee.params(Block(0));
    if param_idx >= entry_params.len() {
        return Err(SimplifyError::Refused { inst: 0, what: "specialize param_idx out of range" });
    }
    let target_param = entry_params.start + param_idx;
    let pty = Ty(at(callee.tys, target_param, 0));
    if !(pty.is_scalar() && pty.is_int() && pty.bits(64) <= 64) {
        return Err(SimplifyError::Refused { inst: target_param, what: "non-integer specialize parameter" });
    }

    let len = callee.len();
    let mut func = callee.to_func_in(alloc);
    func.ops.clear();
    func.flags.clear();
    func.tys.clear();
    func.data.clear();
    func.extra.clear();
    func.attrs.clear();
    func.locs.clear();
    func.block_starts.clear();
    func.block_kinds.clear();

    let mut val_map: OwnVec<u32, A> = OwnVec::from_elem_in(crate::func::NONE, len, alloc);
    for b in 0..callee.blocks() {
        func.block_starts.push(u32_of(func.ops.len()));
        func.block_kinds.push(at(callee.block_kinds, b, 0));
        let blk = Block(u32_of(b));
        let range = callee.block(blk);
        let params_end = callee.params(blk).end;

        // Copy all `Op::Param`s first (preserving exact function signature!).
        for inst in range.start..params_end {
            let idx = u32_of(func.ops.len());
            func.ops.push(at(callee.ops, inst, 0));
            func.flags.push(at(callee.flags, inst, 0));
            func.tys.push(at(callee.tys, inst, 0));
            func.data.push(at(callee.data, inst, 0));
            func.attrs.push(at(callee.attrs, inst, 0));
            func.locs.push(at(callee.locs, inst, 0));
            set_at(&mut val_map, inst, idx);
        }
        // Immediately after block 0's params, materialize `const_val` and redirect all uses of
        // `target_param` to that constant!
        if b == 0 {
            let c_idx = u32_of(func.ops.len());
            if pty.bits(64) <= 32 {
                func.ops.push(Op::Iconst.to_byte());
                func.flags.push(Flags::NONE.0);
                func.tys.push(pty.0);
                func.data.push(trunc_u32(const_val));
            } else if let Ok(v32) = i32::try_from(const_val.cast_signed()) {
                func.ops.push(Op::Iconst.to_byte());
                func.flags.push(Flags::NONE.0);
                func.tys.push(pty.0);
                func.data.push(v32.cast_unsigned());
            } else {
                let extra_at = u32_of(func.extra.len());
                func.extra.push(trunc_u32(const_val));
                func.extra.push(trunc_u32(const_val >> 32));
                func.ops.push(Op::IconstWide.to_byte());
                func.flags.push(Flags::NONE.0);
                func.tys.push(pty.0);
                func.data.push(extra_at);
            }
            func.attrs.push(0);
            func.locs.push(0);
            set_at(&mut val_map, target_param, c_idx);
        }

        for inst in params_end..range.end {
            let op = callee.op(inst);
            let data = match op.info().layout {
                Layout::None => 0,
                Layout::Data(Field::Value) => at(&val_map, to_idx(at(callee.data, inst, 0)), crate::func::NONE),
                Layout::Data(_) => at(callee.data, inst, 0),
                Layout::Extra(fields) => {
                    let src = to_idx(at(callee.data, inst, 0));
                    let dst = u32_of(func.extra.len());
                    let mut p = src;
                    for &f in fields {
                        match f {
                            Field::Value => {
                                func.extra.push(at(&val_map, to_idx(at(callee.extra, p, 0)), crate::func::NONE));
                                p += 1;
                            }
                            Field::Values => {
                                let n_u32 = at(callee.extra, p, 0);
                                let n = to_idx(n_u32);
                                func.extra.push(n_u32);
                                p += 1;
                                for k in 0..n {
                                    func.extra.push(at(&val_map, to_idx(at(callee.extra, p + k, 0)), crate::func::NONE));
                                }
                                p += n;
                            }
                            Field::Target => {
                                func.extra.push(at(callee.extra, p, 0));
                                let n_u32 = at(callee.extra, p + 1, 0);
                                let n = to_idx(n_u32);
                                func.extra.push(n_u32);
                                p += 2;
                                for k in 0..n {
                                    func.extra.push(at(&val_map, to_idx(at(callee.extra, p + k, 0)), crate::func::NONE));
                                }
                                p += n;
                            }
                            Field::Cases => {
                                let n_u32 = at(callee.extra, p, 0);
                                let n = to_idx(n_u32);
                                func.extra.push(n_u32);
                                p += 1;
                                let scrutinee = at(callee.extra, src, 0);
                                let w = to_idx(Ty(at(callee.tys, to_idx(scrutinee), 0)).const_words());
                                for _ in 0..n {
                                    for k in 0..w {
                                        func.extra.push(at(callee.extra, p + k, 0));
                                    }
                                    p += w;
                                    func.extra.push(at(callee.extra, p, 0));
                                    let an_u32 = at(callee.extra, p + 1, 0);
                                    let an = to_idx(an_u32);
                                    func.extra.push(an_u32);
                                    p += 2;
                                    for k in 0..an {
                                        func.extra.push(at(&val_map, to_idx(at(callee.extra, p + k, 0)), crate::func::NONE));
                                    }
                                    p += an;
                                }
                            }
                            Field::Mask | Field::Blocks => {
                                let n_u32 = at(callee.extra, p, 0);
                                let n = to_idx(n_u32);
                                func.extra.push(n_u32);
                                p += 1;
                                for k in 0..n {
                                    func.extra.push(at(callee.extra, p + k, 0));
                                }
                                p += n;
                            }
                            Field::Const => {
                                let w = to_idx(Ty(at(callee.tys, inst, 0)).const_words());
                                for k in 0..w {
                                    func.extra.push(at(callee.extra, p + k, 0));
                                }
                                p += w;
                            }
                            _ => {
                                func.extra.push(at(callee.extra, p, 0));
                                p += 1;
                            }
                        }
                    }
                    dst
                }
            };
            let idx = u32_of(func.ops.len());
            func.ops.push(at(callee.ops, inst, 0));
            func.flags.push(at(callee.flags, inst, 0));
            func.tys.push(at(callee.tys, inst, 0));
            func.data.push(data);
            func.attrs.push(at(callee.attrs, inst, 0));
            func.locs.push(at(callee.locs, inst, 0));
            set_at(&mut val_map, inst, idx);
        }
    }

    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    opt_optimize_body(func.view(), opts, alloc)
}

/// Telemetry from [`eliminate_self_tail_calls`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct SelfTceStats {
    /// Number of direct self-tail-call sites rewritten into entry loop back-edges.
    pub tail_calls_eliminated: u32,
}

/// Output of [`eliminate_self_tail_calls`].
#[derive(Debug)]
pub struct SelfTceOutput<A: Allocator> {
    pub func: Func<A>,
    pub stats: SelfTceStats,
}

/// Pending value operand fixup for forward dominating references across non-RPO blocks.
#[derive(Clone, Copy)]
struct TceValFixup {
    in_extra: bool,
    pos: usize,
    old_val: u32,
}

/// Resolves whether a direct call reference in `self_id` targets `self_id` itself.
fn is_self_target(bodies: &dyn Bodies, self_id: BodyId, reference: RefId) -> bool {
    if let Some((callee_id, _)) = bodies.callee(self_id, reference) {
        return callee_id == self_id;
    }
    matches!(bodies.target(self_id, reference), Some(Target::Func(callee_id)) if callee_id == self_id)
}

/// Returns `true` if `inst` is safe to discard when it appears between a self-tail-call and `Op::Return`.
///
/// Only non-trapping pure operations, compound `Project` extractions, `Assume`, and stack-slot
/// lifetime markers (`SlotLive`/`SlotDead`) are permitted; all memory accesses, calls, trapping
/// divisions/remainders, provenance exposures, and meaning-flagged ops stop the scan.
fn is_tail_trailing_allowed(view: &View<'_>, inst: usize) -> bool {
    let op = view.op(inst);
    if matches!(op, Op::Project | Op::SlotDead | Op::SlotLive | Op::Assume) {
        return true;
    }
    if op.info().flags.meanings_only(view.flags(inst)).0 != 0 {
        return false;
    }
    crate::simplify::dce::removable(op) || matches!(op, Op::FromExposed | Op::TlsAddr | Op::Swizzle)
}

/// Returns `true` if any value operand of `inst` is tainted in `taint`.
fn any_value_operand_tainted(view: &View<'_>, inst: usize, taint: &[bool]) -> bool {
    use crate::{
        Ty,
        op::{Field, Layout},
    };

    let op = view.op(inst);
    match op.info().layout {
        Layout::None => false,
        Layout::Data(Field::Value) => at(taint, to_idx(at(view.data, inst, 0)), false),
        Layout::Data(_) => false,
        Layout::Extra(fields) => {
            let src = to_idx(at(view.data, inst, 0));
            let mut p = src;
            for &f in fields {
                match f {
                    Field::Value => {
                        if at(taint, to_idx(at(view.extra, p, 0)), false) {
                            return true;
                        }
                        p += 1;
                    }
                    Field::Values => {
                        let n = to_idx(at(view.extra, p, 0));
                        p += 1;
                        for k in 0..n {
                            if at(taint, to_idx(at(view.extra, p + k, 0)), false) {
                                return true;
                            }
                        }
                        p += n;
                    }
                    Field::Target => {
                        let n = to_idx(at(view.extra, p + 1, 0));
                        p += 2;
                        for k in 0..n {
                            if at(taint, to_idx(at(view.extra, p + k, 0)), false) {
                                return true;
                            }
                        }
                        p += n;
                    }
                    Field::Cases => {
                        let n = to_idx(at(view.extra, p, 0));
                        p += 1;
                        let scrutinee = at(view.extra, src, 0);
                        let w = to_idx(Ty(at(view.tys, to_idx(scrutinee), 0)).const_words());
                        for _ in 0..n {
                            p += w;
                            let an = to_idx(at(view.extra, p + 1, 0));
                            p += 2;
                            for k in 0..an {
                                if at(taint, to_idx(at(view.extra, p + k, 0)), false) {
                                    return true;
                                }
                            }
                            p += an;
                        }
                    }
                    Field::Mask | Field::Blocks => {
                        let n = to_idx(at(view.extra, p, 0));
                        p += 1 + n;
                    }
                    Field::Const => {
                        let w = to_idx(Ty(at(view.tys, inst, 0)).const_words());
                        p += w;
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
                    | Field::Asm
                    | Field::Block => {
                        p += 1;
                    }
                }
            }
            false
        }
    }
}

/// Sound escape check for local `StackSlot`s: returns `true` if any `Op::SlotAddr` (or pointer
/// derived from it through `PtrAdd`/`PtrWithAddr`/`Freeze`/`Select`/block-param edges) could
/// escape into memory, a callee, a return value, an address cast, or an entry parameter.
///
/// Local stack slots used strictly as address operands of `Load`/`Store`/`Memcpy`/`Memmove`/
/// `Memset`/`Memcmp`/atomics/`MaskedLoad`/`MaskedStore` (such as `slice::swap`'s temporary
/// `StackSlot` in `Op::Memmove`) do NOT escape and remain 100% sound to reuse across loop
/// iterations after tail-call elimination.
fn any_slot_escapes<A: Allocator + Copy>(view: &View<'_>, alloc: A) -> bool {
    use crate::Block;

    if view.slots.is_empty() {
        return false;
    }
    let len = view.len();
    let mut taint: OwnVec<bool, A> = OwnVec::from_elem_in(false, len, alloc);
    let mut has_slot_addr = false;
    for inst in 0..len {
        if view.op(inst) == Op::SlotAddr {
            set_at(&mut taint, inst, true);
            has_slot_addr = true;
        }
    }
    if !has_slot_addr {
        return false;
    }

    // Phase 1: monotone fixed-point propagation of slot-derived pointers (bounded by `len + 1`).
    for _ in 0..=len {
        let mut changed = false;
        for inst in 0..len {
            match view.op(inst) {
                Op::PtrAdd | Op::PtrWithAddr => {
                    let mut o = view.operands(inst);
                    let base = o.value().index();
                    if at(&taint, base, false) && !at(&taint, inst, false) {
                        set_at(&mut taint, inst, true);
                        changed = true;
                    }
                }
                Op::Freeze => {
                    let v = to_idx(at(view.data, inst, 0));
                    if at(&taint, v, false) && !at(&taint, inst, false) {
                        set_at(&mut taint, inst, true);
                        changed = true;
                    }
                }
                Op::Select => {
                    let mut o = view.operands(inst);
                    let _cond = o.value();
                    let a = o.value().index();
                    let b = o.value().index();
                    if (at(&taint, a, false) || at(&taint, b, false)) && !at(&taint, inst, false) {
                        set_at(&mut taint, inst, true);
                        changed = true;
                    }
                }
                Op::Jump => {
                    let mut o = view.operands(inst);
                    let target = o.target();
                    let params = view.params(target.block);
                    for (k, arg) in target.args.iter().enumerate() {
                        if at(&taint, arg.index(), false) {
                            let p_inst = params.start + k;
                            if !at(&taint, p_inst, false) {
                                set_at(&mut taint, p_inst, true);
                                changed = true;
                            }
                        }
                    }
                }
                Op::Br => {
                    let mut o = view.operands(inst);
                    let _cond = o.value();
                    for target in [o.target(), o.target()] {
                        let params = view.params(target.block);
                        for (k, arg) in target.args.iter().enumerate() {
                            if at(&taint, arg.index(), false) {
                                let p_inst = params.start + k;
                                if !at(&taint, p_inst, false) {
                                    set_at(&mut taint, p_inst, true);
                                    changed = true;
                                }
                            }
                        }
                    }
                }
                Op::Switch => {
                    let mut o = view.operands(inst);
                    let scrut = o.value();
                    let def = o.target();
                    let def_params = view.params(def.block);
                    for (k, arg) in def.args.iter().enumerate() {
                        if at(&taint, arg.index(), false) {
                            let p_inst = def_params.start + k;
                            if !at(&taint, p_inst, false) {
                                set_at(&mut taint, p_inst, true);
                                changed = true;
                            }
                        }
                    }
                    for (_, target) in o.cases(scrut) {
                        let params = view.params(target.block);
                        for (k, arg) in target.args.iter().enumerate() {
                            if at(&taint, arg.index(), false) {
                                let p_inst = params.start + k;
                                if !at(&taint, p_inst, false) {
                                    set_at(&mut taint, p_inst, true);
                                    changed = true;
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        if !changed {
            break;
        }
    }

    // If any back-edge carried a slot pointer into an entry param, refuse conservatively.
    for p in view.params(Block(0)) {
        if at(&taint, p, false) {
            return true;
        }
    }

    // Phase 2: verify every use of every slot-derived value is strictly a non-escaping address use.
    for inst in 0..len {
        match view.op(inst) {
            Op::Param
            | Op::SlotAddr
            | Op::PtrAdd
            | Op::PtrWithAddr
            | Op::Freeze
            | Op::Select
            | Op::Jump
            | Op::Br
            | Op::Switch
            | Op::Load
            | Op::AtomicLoad
            | Op::Memcpy
            | Op::Memmove
            | Op::Memset
            | Op::Memcmp
            | Op::Icmp => {}
            Op::Store | Op::AtomicStore => {
                let mut o = view.operands(inst);
                let val = o.value();
                if at(&taint, val.index(), false) {
                    return true;
                }
            }
            Op::AtomicRmw => {
                let mut o = view.operands(inst);
                let _rmw = o.rmw();
                let _ptr = o.value();
                let val = o.value();
                if at(&taint, val.index(), false) {
                    return true;
                }
            }
            Op::Cmpxchg => {
                let mut o = view.operands(inst);
                let _ptr = o.value();
                let exp = o.value();
                let new = o.value();
                if at(&taint, exp.index(), false) || at(&taint, new.index(), false) {
                    return true;
                }
            }
            Op::MaskedLoad => {
                let mut o = view.operands(inst);
                let _ptr = o.value();
                let _mask = o.value();
                let pass = o.value();
                if at(&taint, pass.index(), false) {
                    return true;
                }
            }
            Op::MaskedStore => {
                let mut o = view.operands(inst);
                let val = o.value();
                if at(&taint, val.index(), false) {
                    return true;
                }
            }
            _ => {
                if any_value_operand_tainted(view, inst, &taint) {
                    return true;
                }
            }
        }
    }
    false
}

/// Checks whether `call_inst` (an `Op::Call` inside a block ending with `Op::Return` at `term`)
/// is a sound direct self-tail-call matching `self_id`'s entry signature and return values.
fn is_eligible_self_tail_call(
    view: &View<'_>,
    call_inst: usize,
    term: usize,
    self_id: BodyId,
    bodies: &dyn Bodies,
    entry_params: &core::ops::Range<usize>,
    own_sig: &crate::func::Sig<'_>,
) -> bool {
    use crate::{
        Ty,
        func::{RefKind, SigRec},
    };

    let mut o = view.operands(call_inst);
    let callee_ref = o.reference();
    let call_sig_id = o.sig();
    let call_args = o.values();

    if RefKind::from_word(view.reference(callee_ref).kind) != Some(RefKind::Func) {
        return false;
    }
    if !is_self_target(bodies, self_id, callee_ref) {
        return false;
    }

    let call_sig = view.sig(call_sig_id);
    if (call_sig.bits & SigRec::VARIADIC) != 0 || call_sig.conv != own_sig.conv {
        return false;
    }
    if call_args.len() != entry_params.len() {
        return false;
    }
    for (k, param_inst) in (entry_params.start..entry_params.end).enumerate() {
        if view.ty(call_args.get(k)) != Ty(at(view.tys, param_inst, 0)) {
            return false;
        }
    }
    if call_sig.rets.len() != own_sig.rets.len()
        || !call_sig.rets.iter().map(|r| r.ty).eq(own_sig.rets.iter().map(|r| r.ty))
    {
        return false;
    }

    let mut ro = view.operands(term);
    let ret_vals = ro.values();
    if ret_vals.len() != own_sig.rets.len() {
        return false;
    }
    match ret_vals.len() {
        0 => Ty(at(view.tys, call_inst, 0)) == Ty::NONE,
        1 => ret_vals.get(0).index() == call_inst,
        k => {
            for idx in 0..k {
                let rv = ret_vals.get(idx).index();
                if rv <= call_inst || rv >= term || view.op(rv) != Op::Project {
                    return false;
                }
                let mut po = view.operands(rv);
                let src = po.value();
                let member = po.imm();
                if src.index() != call_inst || member != u32_of(idx) {
                    return false;
                }
            }
            true
        }
    }
}

fn emit_remapped_inst<A: Allocator>(
    view: &View<'_>,
    inst: usize,
    blk_shift: u32,
    val_map: &[u32],
    fixups: &mut OwnVec<TceValFixup, A>,
    func: &mut Func<A>,
) -> u32 {
    use crate::{
        Ty,
        op::{Field, Layout},
    };

    let op = view.op(inst);
    let new_idx = func.ops.len();
    let data = match op.info().layout {
        Layout::None => 0,
        Layout::Data(Field::Value) => {
            let old_v = at(view.data, inst, 0);
            let mapped = at(val_map, to_idx(old_v), crate::func::NONE);
            if mapped == crate::func::NONE {
                fixups.push(TceValFixup { in_extra: false, pos: new_idx, old_val: old_v });
            }
            mapped
        }
        Layout::Data(Field::Block) => at(view.data, inst, 0).wrapping_add(blk_shift),
        Layout::Data(_) => at(view.data, inst, 0),
        Layout::Extra(fields) => {
            let src = to_idx(at(view.data, inst, 0));
            let dst = u32_of(func.extra.len());
            let mut p = src;
            for &f in fields {
                match f {
                    Field::Value => {
                        let old_v = at(view.extra, p, 0);
                        let mapped = at(val_map, to_idx(old_v), crate::func::NONE);
                        let pos = func.extra.len();
                        func.extra.push(mapped);
                        if mapped == crate::func::NONE {
                            fixups.push(TceValFixup { in_extra: true, pos, old_val: old_v });
                        }
                        p += 1;
                    }
                    Field::Block => {
                        func.extra.push(at(view.extra, p, 0).wrapping_add(blk_shift));
                        p += 1;
                    }
                    Field::Values => {
                        let n_u32 = at(view.extra, p, 0);
                        let n = to_idx(n_u32);
                        func.extra.push(n_u32);
                        p += 1;
                        for k in 0..n {
                            let old_v = at(view.extra, p + k, 0);
                            let mapped = at(val_map, to_idx(old_v), crate::func::NONE);
                            let pos = func.extra.len();
                            func.extra.push(mapped);
                            if mapped == crate::func::NONE {
                                fixups.push(TceValFixup { in_extra: true, pos, old_val: old_v });
                            }
                        }
                        p += n;
                    }
                    Field::Target => {
                        func.extra.push(at(view.extra, p, 0).wrapping_add(blk_shift));
                        let n_u32 = at(view.extra, p + 1, 0);
                        let n = to_idx(n_u32);
                        func.extra.push(n_u32);
                        p += 2;
                        for k in 0..n {
                            let old_v = at(view.extra, p + k, 0);
                            let mapped = at(val_map, to_idx(old_v), crate::func::NONE);
                            let pos = func.extra.len();
                            func.extra.push(mapped);
                            if mapped == crate::func::NONE {
                                fixups.push(TceValFixup { in_extra: true, pos, old_val: old_v });
                            }
                        }
                        p += n;
                    }
                    Field::Cases => {
                        let n_u32 = at(view.extra, p, 0);
                        let n = to_idx(n_u32);
                        func.extra.push(n_u32);
                        p += 1;
                        let scrutinee = at(view.extra, src, 0);
                        let w = to_idx(Ty(at(view.tys, to_idx(scrutinee), 0)).const_words());
                        for _ in 0..n {
                            for k in 0..w {
                                func.extra.push(at(view.extra, p + k, 0));
                            }
                            p += w;
                            func.extra.push(at(view.extra, p, 0).wrapping_add(blk_shift));
                            let an_u32 = at(view.extra, p + 1, 0);
                            let an = to_idx(an_u32);
                            func.extra.push(an_u32);
                            p += 2;
                            for k in 0..an {
                                let old_v = at(view.extra, p + k, 0);
                                let mapped = at(val_map, to_idx(old_v), crate::func::NONE);
                                let pos = func.extra.len();
                                func.extra.push(mapped);
                                if mapped == crate::func::NONE {
                                    fixups.push(TceValFixup { in_extra: true, pos, old_val: old_v });
                                }
                            }
                            p += an;
                        }
                    }
                    Field::Blocks => {
                        let n_u32 = at(view.extra, p, 0);
                        let n = to_idx(n_u32);
                        func.extra.push(n_u32);
                        p += 1;
                        for k in 0..n {
                            func.extra.push(at(view.extra, p + k, 0).wrapping_add(blk_shift));
                        }
                        p += n;
                    }
                    Field::Mask => {
                        let n_u32 = at(view.extra, p, 0);
                        let n = to_idx(n_u32);
                        func.extra.push(n_u32);
                        p += 1;
                        for k in 0..n {
                            func.extra.push(at(view.extra, p + k, 0));
                        }
                        p += n;
                    }
                    Field::Const => {
                        let w = to_idx(Ty(at(view.tys, inst, 0)).const_words());
                        for k in 0..w {
                            func.extra.push(at(view.extra, p + k, 0));
                        }
                        p += w;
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
                        func.extra.push(at(view.extra, p, 0));
                        p += 1;
                    }
                }
            }
            dst
        }
    };
    func.ops.push(at(view.ops, inst, 0));
    func.flags.push(at(view.flags, inst, 0));
    func.tys.push(at(view.tys, inst, 0));
    func.data.push(data);
    func.attrs.push(at(view.attrs, inst, 0));
    func.locs.push(at(view.locs, inst, 0));
    u32_of(new_idx)
}

fn emit_tail_jump<A: Allocator>(
    view: &View<'_>,
    call_inst: usize,
    loop_header_blk: u32,
    val_map: &[u32],
    fixups: &mut OwnVec<TceValFixup, A>,
    func: &mut Func<A>,
) {
    use crate::{Flags, Ty};

    let mut o = view.operands(call_inst);
    let _callee_ref = o.reference();
    let _sig = o.sig();
    let args = o.values();

    let extra_at = u32_of(func.extra.len());
    func.extra.push(loop_header_blk);
    func.extra.push(u32_of(args.len()));
    for arg in args.iter() {
        let old_v = arg.0;
        let mapped = at(val_map, to_idx(old_v), crate::func::NONE);
        let pos = func.extra.len();
        func.extra.push(mapped);
        if mapped == crate::func::NONE {
            fixups.push(TceValFixup { in_extra: true, pos, old_val: old_v });
        }
    }
    func.ops.push(Op::Jump.to_byte());
    func.flags.push(Flags::NONE.0);
    func.tys.push(Ty::NONE.0);
    func.data.push(extra_at);
    func.attrs.push(0);
    func.locs.push(at(view.locs, call_inst, 0));
}

/// Internal zero-clone helper: returns `Ok(None)` when no eligible self-tail-call sites exist.
fn eliminate_self_tail_calls_if_any<A: Allocator + Copy>(
    view: View<'_>,
    self_id: BodyId,
    bodies: &dyn Bodies,
    alloc: A,
) -> Result<Option<(Func<A>, SelfTceStats)>, SimplifyError> {
    use crate::{
        Block, BlockKind, Flags, Ty,
        func::{ParamKind, SigId, SigRec},
        verify,
    };

    let old_blocks = view.blocks();
    let len = view.len();
    if old_blocks == 0 || len == 0 || view.block_kind(Block(0)) != BlockKind::Normal {
        return Ok(None);
    }

    let own_sig = view.sig(SigId(view.head.sig));
    if (own_sig.bits & SigRec::VARIADIC) != 0 {
        return Ok(None);
    }
    if own_sig.params.iter().any(|p| ParamKind::from_byte(p.kind) == Some(ParamKind::Byval)) {
        return Ok(None);
    }

    // Refuse coroutines and frame-introspection ops; also collect slots closed by `SlotDead`.
    let mut has_slot_dead: OwnVec<bool, A> = OwnVec::from_elem_in(false, view.slots.len(), alloc);
    for inst in 0..len {
        match view.op(inst) {
            Op::Suspend
            | Op::FrameAddress
            | Op::ReturnAddress
            | Op::StackPointer
            | Op::DynAlloca
            | Op::StackSave
            | Op::StackRestore => return Ok(None),
            Op::SlotDead => set_at(&mut has_slot_dead, to_idx(at(view.data, inst, 0)), true),
            _ => {}
        }
    }

    let entry_range = view.block(Block(0));
    let entry_params = view.params(Block(0));
    let mut tail_call_at: OwnVec<u32, A> = OwnVec::from_elem_in(crate::func::NONE, old_blocks, alloc);
    let mut sites = 0u32;

    for b in 0..old_blocks {
        let blk = Block(u32_of(b));
        let range = view.block(blk);
        let term = range.end - 1;
        if view.op(term) != Op::Return {
            continue;
        }
        let params_end = view.params(blk).end;
        for inst in (params_end..term).rev() {
            if view.op(inst) == Op::Call {
                if is_eligible_self_tail_call(&view, inst, term, self_id, bodies, &entry_params, &own_sig) {
                    set_at(&mut tail_call_at, b, u32_of(inst));
                    sites += 1;
                }
                break;
            }
            if !is_tail_trailing_allowed(&view, inst) {
                break;
            }
        }
    }

    if sites == 0 {
        return Ok(None);
    }

    // Soundness check: if any local StackSlot address can escape to memory, a callee, or a return,
    // skip TCE conservatively so distinct recursive frames never alias a single loop frame.
    if any_slot_escapes(&view, alloc) {
        return Ok(None);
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

    let mut val_map: OwnVec<u32, A> = OwnVec::from_elem_in(crate::func::NONE, len, alloc);
    let mut fixups: OwnVec<TceValFixup, A> = OwnVec::new_in(alloc);

    // New Block(0): tiny entry pre-header forwarding entry params to `loop_header` (Block(1)).
    let param_count = entry_params.len();
    func.block_starts.push(0);
    func.block_kinds.push(at(view.block_kinds, 0, 0));
    for inst in entry_params.start..entry_params.end {
        func.ops.push(at(view.ops, inst, 0));
        func.flags.push(at(view.flags, inst, 0));
        func.tys.push(at(view.tys, inst, 0));
        func.data.push(at(view.data, inst, 0));
        func.attrs.push(at(view.attrs, inst, 0));
        func.locs.push(at(view.locs, inst, 0));
    }
    let pre_jump_extra = u32_of(func.extra.len());
    func.extra.push(1); // Block(1) = loop_header
    func.extra.push(u32_of(param_count));
    for k in 0..param_count {
        func.extra.push(u32_of(k));
    }
    func.ops.push(Op::Jump.to_byte());
    func.flags.push(Flags::NONE.0);
    func.tys.push(Ty::NONE.0);
    func.data.push(pre_jump_extra);
    func.attrs.push(0);
    func.locs.push(0);

    // New Block(1): `loop_header` receiving original entry params and holding original Block(0)'s body.
    func.block_starts.push(u32_of(func.ops.len()));
    func.block_kinds.push(at(view.block_kinds, 0, 0));
    for inst in entry_params.start..entry_params.end {
        let idx = u32_of(func.ops.len());
        func.ops.push(at(view.ops, inst, 0));
        func.flags.push(at(view.flags, inst, 0));
        func.tys.push(at(view.tys, inst, 0));
        func.data.push(at(view.data, inst, 0));
        func.attrs.push(at(view.attrs, inst, 0));
        func.locs.push(at(view.locs, inst, 0));
        set_at(&mut val_map, inst, idx);
    }
    for (slot_idx, &had_dead) in has_slot_dead.iter().enumerate() {
        if had_dead {
            func.ops.push(Op::SlotLive.to_byte());
            func.flags.push(Flags::NONE.0);
            func.tys.push(Ty::NONE.0);
            func.data.push(u32_of(slot_idx));
            func.attrs.push(0);
            func.locs.push(0);
        }
    }
    let tc0 = at(&tail_call_at, 0, crate::func::NONE);
    if tc0 == crate::func::NONE {
        for inst in entry_params.end..entry_range.end {
            let idx = emit_remapped_inst(&view, inst, 1, &val_map, &mut fixups, &mut func);
            set_at(&mut val_map, inst, idx);
        }
    } else {
        let call_inst = to_idx(tc0);
        for inst in entry_params.end..call_inst {
            let idx = emit_remapped_inst(&view, inst, 1, &val_map, &mut fixups, &mut func);
            set_at(&mut val_map, inst, idx);
        }
        emit_tail_jump(&view, call_inst, 1, &val_map, &mut fixups, &mut func);
    }

    // Remaining blocks `1..old_blocks` shifted to `2..=old_blocks`.
    for b in 1..old_blocks {
        func.block_starts.push(u32_of(func.ops.len()));
        func.block_kinds.push(at(view.block_kinds, b, 0));
        let range = view.block(Block(u32_of(b)));
        let tc = at(&tail_call_at, b, crate::func::NONE);
        if tc == crate::func::NONE {
            for inst in range {
                let idx = emit_remapped_inst(&view, inst, 1, &val_map, &mut fixups, &mut func);
                set_at(&mut val_map, inst, idx);
            }
        } else {
            let call_inst = to_idx(tc);
            for inst in range.start..call_inst {
                let idx = emit_remapped_inst(&view, inst, 1, &val_map, &mut fixups, &mut func);
                set_at(&mut val_map, inst, idx);
            }
            emit_tail_jump(&view, call_inst, 1, &val_map, &mut fixups, &mut func);
        }
    }

    // Patch any forward cross-block dominating value references.
    for fix in fixups.iter() {
        let mapped = at(&val_map, to_idx(fix.old_val), crate::func::NONE);
        if mapped == crate::func::NONE {
            return Err(SimplifyError::Refused {
                inst: to_idx(fix.old_val),
                what: "unmapped value in self-tail-call elimination",
            });
        }
        if fix.in_extra {
            set_at(&mut func.extra, fix.pos, mapped);
        } else {
            set_at(&mut func.data, fix.pos, mapped);
        }
    }

    verify::verify_in(func.view(), func.allocator()).map_err(SimplifyError::Verify)?;
    Ok(Some((func, SelfTceStats { tail_calls_eliminated: sites })))
}

/// Converts direct self-tail-calls (`Op::Call` to `self_id` whose exact results feed `Op::Return`
/// with no intervening side effects and no escaping local `StackSlot`s) into `Op::Jump` back-edges
/// to a newly created entry loop header (`Block(1)`).
pub fn eliminate_self_tail_calls<A: Allocator + Copy>(
    view: View<'_>,
    self_id: BodyId,
    bodies: &dyn Bodies,
    alloc: A,
) -> Result<SelfTceOutput<A>, SimplifyError> {
    match eliminate_self_tail_calls_if_any(view, self_id, bodies, alloc)? {
        Some((func, stats)) => Ok(SelfTceOutput { func, stats }),
        None => Ok(SelfTceOutput { func: view.to_func_in(alloc), stats: SelfTceStats::default() }),
    }
}

/// Internal `Bodies` overlay over [`OptimizedBody`]s that resolves transitive `ImportedRef` chains
/// created during bottom-up inlining so post-inline passes (like [`eliminate_self_tail_calls`])
/// resolve self-calls exposed by inlining.
struct OptimizedBodies<'a, A: Allocator> {
    bodies: &'a [OptimizedBody<A>],
    id_to_index: &'a Map<BodyId, usize, FixedState, A>,
    external: &'a dyn Bodies,
}

impl<A: Allocator> OptimizedBodies<'_, A> {
    fn resolve_origin(&self, mut from: BodyId, mut reference: RefId) -> (BodyId, RefId) {
        for _ in 0..32 {
            if reference == ImportedRef::DIRECT_BODY_REF {
                break;
            }
            let Some(&idx) = self.id_to_index.get(&from) else {
                break;
            };
            let Some(ob) = self.bodies.get(idx) else {
                break;
            };
            let Some(imp) = ob
                .imported_refs
                .binary_search_by_key(&reference, |r| r.caller_ref)
                .ok()
                .and_then(|pos| ob.imported_refs.get(pos))
            else {
                break;
            };
            from = imp.source_body;
            reference = imp.source_ref;
        }
        (from, reference)
    }
}

impl<A: Allocator> Bodies for OptimizedBodies<'_, A> {
    fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
        let (orig_from, orig_ref) = self.resolve_origin(from, reference);
        if orig_ref == ImportedRef::DIRECT_BODY_REF {
            if let Some(&idx) = self.id_to_index.get(&orig_from)
                && let Some(ob) = self.bodies.get(idx)
            {
                return Some((orig_from, ob.func.view()));
            }
            return self.external.body(orig_from).map(|v| (orig_from, v));
        }
        if let Some((callee_id, ext_view)) = self.external.callee(orig_from, orig_ref) {
            if let Some(&idx) = self.id_to_index.get(&callee_id)
                && let Some(ob) = self.bodies.get(idx)
            {
                return Some((callee_id, ob.func.view()));
            }
            return Some((callee_id, ext_view));
        }
        if let Some(Target::Func(callee_id)) = self.external.target(orig_from, orig_ref)
            && let Some(&idx) = self.id_to_index.get(&callee_id)
            && let Some(ob) = self.bodies.get(idx)
        {
            return Some((callee_id, ob.func.view()));
        }
        None
    }

    fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
        let (orig_from, orig_ref) = self.resolve_origin(from, reference);
        if orig_ref == ImportedRef::DIRECT_BODY_REF {
            return Some(Target::Func(orig_from));
        }
        self.external.target(orig_from, orig_ref)
    }

    fn datum(&self, id: DatumId) -> Option<Datum<'_>> {
        self.external.datum(id)
    }

    fn body(&self, id: BodyId) -> Option<View<'_>> {
        if let Some(&idx) = self.id_to_index.get(&id) {
            return self.bodies.get(idx).map(|b| b.func.view());
        }
        self.external.body(id)
    }

    fn position(&self, item: u128, site: u32) -> Option<(u32, u32)> {
        self.external.position(item, site)
    }
}

/// `Bodies` overlay that resolves `ImportedRef` entries synthesized by whole-program CHA / PIC
/// devirtualization before delegating to `external`.
struct ChaBodiesOverlay<'a, A: Allocator> {
    id_to_index: &'a Map<BodyId, usize, FixedState, A>,
    cha_imports: &'a [OwnVec<ImportedRef, A>],
    external: &'a dyn Bodies,
}

impl<A: Allocator> ChaBodiesOverlay<'_, A> {
    fn resolve(&self, from: BodyId, reference: RefId) -> (BodyId, RefId) {
        if let Some(&idx) = self.id_to_index.get(&from)
            && let Some(list) = self.cha_imports.get(idx)
            && let Ok(pos) = list.binary_search_by_key(&reference, |r| r.caller_ref)
            && let Some(imp) = list.get(pos)
        {
            return (imp.source_body, imp.source_ref);
        }
        (from, reference)
    }
}

impl<A: Allocator> Bodies for ChaBodiesOverlay<'_, A> {
    fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
        let (orig_from, orig_ref) = self.resolve(from, reference);
        if orig_ref == ImportedRef::DIRECT_BODY_REF {
            return self.external.body(orig_from).map(|v| (orig_from, v));
        }
        self.external.callee(orig_from, orig_ref)
    }

    fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
        let (orig_from, orig_ref) = self.resolve(from, reference);
        if orig_ref == ImportedRef::DIRECT_BODY_REF {
            return Some(Target::Func(orig_from));
        }
        self.external.target(orig_from, orig_ref)
    }

    fn datum(&self, id: DatumId) -> Option<Datum<'_>> {
        self.external.datum(id)
    }

    fn body(&self, id: BodyId) -> Option<View<'_>> {
        self.external.body(id)
    }

    fn position(&self, item: u128, site: u32) -> Option<(u32, u32)> {
        self.external.position(item, site)
    }
}

#[derive(Clone, Copy)]
struct ChaImplEntry {
    sig_fp: u64,
    callee_id: BodyId,
    source_body: BodyId,
    source_ref: RefId,
    ref_kind: u32,
}

#[derive(Clone, Copy)]
struct VtableSlotEntry {
    vtable_id: DatumId,
    vtable_source_body: BodyId,
    vtable_source_ref: RefId,
    vtable_ref_kind: u32,
    slot_offset: i32,
    sig_fp: u64,
    callee_id: BodyId,
}

/// Ensures `func.refs` contains a `RefKind::Func` `RefId` targeting `entry.callee_id` (reusing an
/// existing ref when present, or importing a fresh `RefRec` tracked in `cha_imports`).
fn ensure_cha_callee_ref<A: Allocator>(
    caller_id: BodyId,
    func: &mut Func<A>,
    entry: ChaImplEntry,
    external: &dyn Bodies,
    cha_imports: &mut OwnVec<ImportedRef, A>,
) -> Option<RefId> {
    for (idx, rec) in func.refs.iter().enumerate() {
        if RefKind::from_word(rec.kind) != Some(RefKind::Func) {
            continue;
        }
        let Ok(idx_u32) = u32::try_from(idx) else {
            continue;
        };
        let rid = RefId(idx_u32);
        if external.target(caller_id, rid) == Some(Target::Func(entry.callee_id)) {
            return Some(rid);
        }
        if let Ok(pos) = cha_imports.binary_search_by_key(&rid, |r| r.caller_ref)
            && let Some(imp) = cha_imports.get(pos)
        {
            let target = if imp.source_ref == ImportedRef::DIRECT_BODY_REF {
                Some(Target::Func(imp.source_body))
            } else {
                external.target(imp.source_body, imp.source_ref)
            };
            if target == Some(Target::Func(entry.callee_id)) {
                return Some(rid);
            }
        }
    }

    let mut next_place = 0u32;
    for rec in func.refs.iter() {
        if RefKind::from_word(rec.kind) == Some(RefKind::Func) {
            next_place = next_place.max(rec.place.saturating_add(1));
        }
    }
    let caller_ref = RefId(u32::try_from(func.refs.len()).ok()?);
    let rec = RefRec { place: next_place, kind: entry.ref_kind };
    func.refs.push(rec);
    cha_imports.push(ImportedRef {
        caller_ref,
        source_body: entry.source_body,
        source_ref: entry.source_ref,
        rec,
    });
    Some(caller_ref)
}

/// Ensures `func.refs` contains a `RefKind::Vtable` `RefId` targeting `vt.vtable_id` (reusing an
/// existing ref when present, or importing a fresh `RefRec` tracked in `cha_imports`).
fn ensure_cha_vtable_ref<A: Allocator>(
    caller_id: BodyId,
    func: &mut Func<A>,
    vt: VtableSlotEntry,
    external: &dyn Bodies,
    cha_imports: &mut OwnVec<ImportedRef, A>,
) -> Option<RefId> {
    for (idx, rec) in func.refs.iter().enumerate() {
        if RefKind::from_word(rec.kind) != Some(RefKind::Vtable) {
            continue;
        }
        let Ok(idx_u32) = u32::try_from(idx) else {
            continue;
        };
        let rid = RefId(idx_u32);
        if external.target(caller_id, rid) == Some(Target::Datum(vt.vtable_id)) {
            return Some(rid);
        }
        if let Ok(pos) = cha_imports.binary_search_by_key(&rid, |r| r.caller_ref)
            && let Some(imp) = cha_imports.get(pos)
            && external.target(imp.source_body, imp.source_ref) == Some(Target::Datum(vt.vtable_id))
        {
            return Some(rid);
        }
    }

    let mut next_place = 0u32;
    for rec in func.refs.iter() {
        if RefKind::from_word(rec.kind) == Some(RefKind::Vtable) {
            next_place = next_place.max(rec.place.saturating_add(1));
        }
    }
    let caller_ref = RefId(u32::try_from(func.refs.len()).ok()?);
    let rec = RefRec { place: next_place, kind: vt.vtable_ref_kind };
    func.refs.push(rec);
    cha_imports.push(ImportedRef {
        caller_ref,
        source_body: vt.vtable_source_body,
        source_ref: vt.vtable_source_ref,
        rec,
    });
    Some(caller_ref)
}

/// Returns the unique [`VtableSlotEntry`] for `(slot_offset, sig_fp, callee_id)` iff exactly one
/// vtable in `vtable_slots` maps that slot to `callee_id` (sound condition for emitting a fast
/// `if vtable == EXPECTED_VTABLE` PIC guard).
fn unique_vtable_for_callee(
    vtable_slots: &[VtableSlotEntry],
    slot_offset: i32,
    sig_fp: u64,
    callee_id: BodyId,
) -> Option<VtableSlotEntry> {
    let mut found: Option<VtableSlotEntry> = None;
    for &entry in vtable_slots {
        if entry.slot_offset == slot_offset && entry.sig_fp == sig_fp && entry.callee_id == callee_id {
            if let Some(prev) = found {
                if prev.vtable_id != entry.vtable_id {
                    return None;
                }
            } else {
                found = Some(entry);
            }
        }
    }
    found
}

/// Looks up a [`ChaImplEntry`] for `callee_id` (preferring an existing entry in `impls`, falling
/// back to a direct body reference when `callee_id` is in `module` with matching `sig_fp`).
fn cha_entry_for_callee(
    impls: &[ChaImplEntry],
    id_to_index: &Map<BodyId, usize, FixedState, impl Allocator>,
    body_sig_fps: &[Option<u64>],
    callee_id: BodyId,
    sig_fp: u64,
) -> Option<ChaImplEntry> {
    let &cidx = id_to_index.get(&callee_id)?;
    if body_sig_fps.get(cidx).copied().flatten() != Some(sig_fp) {
        return None;
    }
    let start = impls.partition_point(|e| e.sig_fp < sig_fp);
    let mut i = start;
    while let Some(&e) = impls.get(i) {
        if e.sig_fp != sig_fp {
            break;
        }
        if e.callee_id == callee_id {
            return Some(e);
        }
        i += 1;
    }
    Some(ChaImplEntry {
        sig_fp,
        callee_id,
        source_body: callee_id,
        source_ref: ImportedRef::DIRECT_BODY_REF,
        ref_kind: RefKind::Func as u32,
    })
}

/// Whole-program Class Hierarchy Analysis (CHA) + Profile-Guided PIC devirtualization over `module`:
///
/// 1. Direct (`Op::Call`, zero guard) when:
///    - `fp` is directly `Op::FuncAddr`,
///    - `fp` is loaded from a concrete `Op::DataAddr(RefKind::Vtable)` whose datum resolves the slot,
///    - or the module is provably closed-world and a `&dyn Trait` / `using` vtable slot (or fn-ptr
///      signature) has **exactly 1** concrete reachable implementer!
/// 2. Profile-Guided PIC (`speculative_devirt`) from `IndirectProfiles::targets` and persisted
///    `BPG1` [`IndirectSiteEntry`] records (`>= 90%` dominant monomorphic or top-2 bimorphic),
///    preferring fast `if vtable == EXPECTED_VTABLE { direct_call(); } else { indirect_call(); }`
///    guards for vtable-site calls!
/// 3. Open-world guarded mono/bimorphic CHA `speculative_devirt` for remaining unprofiled indirect
///    sites whose vtable slot or signature has 1 or 2 reachable implementers in the module.
fn devirt_module_cha_and_pgo<A: Allocator + Copy>(
    module: &mut [ModuleBody<A>],
    renumbered: &mut Set<BodyId, FixedState, A>,
    id_to_index: &Map<BodyId, usize, FixedState, A>,
    external: &dyn Bodies,
    indirect: &dyn IndirectProfiles,
    min_hit_percent: u8,
    alloc: A,
) -> Result<OwnVec<OwnVec<ImportedRef, A>, A>, SimplifyError> {
    /// Dominant monomorphic threshold for `BPG1` PIC: when target #0 accounts for `>= 90%` of
    /// executions, emit a single fast branch without a second cold check arm.
    const PIC_DOMINANT_PERCENT: u8 = 90;

    let n = module.len();
    let mut cha_imports: OwnVec<OwnVec<ImportedRef, A>, A> = OwnVec::with_capacity_in(n, alloc);
    for _ in 0..n {
        cha_imports.push(OwnVec::new_in(alloc));
    }
    if n == 0 {
        return Ok(cha_imports);
    }

    // 1. Collect per-body signature fingerprints, vtable slot maps, and address-taken implementers.
    let mut body_sig_fps: OwnVec<Option<u64>, A> = OwnVec::with_capacity_in(n, alloc);
    for mb in module.iter() {
        let view = mb.func.view();
        body_sig_fps.push(sig_fingerprint(view, SigId(view.head.sig)));
    }

    let mut impls: OwnVec<ChaImplEntry, A> = OwnVec::new_in(alloc);
    let mut vtable_slots: OwnVec<VtableSlotEntry, A> = OwnVec::new_in(alloc);
    let mut internally_reached: OwnVec<bool, A> = OwnVec::from_elem_in(false, n, alloc);
    let mut module_is_closed = true;
    let mut any_indirect_call = false;

    for mb in module.iter() {
        let view = mb.func.view();
        for (ref_idx, r) in view.refs.iter().enumerate() {
            let Ok(ref_idx_u32) = u32::try_from(ref_idx) else {
                module_is_closed = false;
                continue;
            };
            let rid = RefId(ref_idx_u32);
            match RefKind::from_word(r.kind) {
                Some(RefKind::Vtable) => {
                    if let Some(Target::Datum(vtable_id)) = external.target(mb.id, rid)
                        && let Some(datum) = external.datum(vtable_id)
                        && !datum.writable
                    {
                        for reloc in datum.relocs {
                            let Ok(slot_off) = i32::try_from(reloc.offset) else {
                                module_is_closed = false;
                                continue;
                            };
                            if reloc.addend == 0
                                && let Target::Func(cid) = reloc.target
                            {
                                if let Some(&cidx) = id_to_index.get(&cid)
                                    && let Some(Some(fp)) = body_sig_fps.get(cidx).copied()
                                {
                                    if let Some(slot) = internally_reached.get_mut(cidx) {
                                        *slot = true;
                                    }
                                    vtable_slots.push(VtableSlotEntry {
                                        vtable_id,
                                        vtable_source_body: mb.id,
                                        vtable_source_ref: rid,
                                        vtable_ref_kind: r.kind,
                                        slot_offset: slot_off,
                                        sig_fp: fp,
                                        callee_id: cid,
                                    });
                                    impls.push(ChaImplEntry {
                                        sig_fp: fp,
                                        callee_id: cid,
                                        source_body: cid,
                                        source_ref: ImportedRef::DIRECT_BODY_REF,
                                        ref_kind: RefKind::Func as u32,
                                    });
                                } else if slot_off >= 24 {
                                    // Unresolved method slot (`>= 24`) means an out-of-module impl
                                    // is reachable through this vtable (`offset 0` is `drop_in_place`).
                                    module_is_closed = false;
                                }
                            } else if slot_off >= 24 {
                                module_is_closed = false;
                            }
                        }
                    } else {
                        module_is_closed = false;
                    }
                }
                Some(RefKind::Static) => {
                    if let Some(Target::Datum(sid)) = external.target(mb.id, rid)
                        && let Some(datum) = external.datum(sid)
                        && !datum.writable
                    {
                        for reloc in datum.relocs {
                            match reloc.target {
                                Target::Func(cid) => {
                                    if let Some(&cidx) = id_to_index.get(&cid)
                                        && let Some(Some(fp)) = body_sig_fps.get(cidx).copied()
                                    {
                                        if let Some(slot) = internally_reached.get_mut(cidx) {
                                            *slot = true;
                                        }
                                        impls.push(ChaImplEntry {
                                            sig_fp: fp,
                                            callee_id: cid,
                                            source_body: cid,
                                            source_ref: ImportedRef::DIRECT_BODY_REF,
                                            ref_kind: RefKind::Func as u32,
                                        });
                                    } else {
                                        module_is_closed = false;
                                    }
                                }
                                Target::Datum(_) => {
                                    module_is_closed = false;
                                }
                            }
                        }
                    } else {
                        module_is_closed = false;
                    }
                }
                _ => {}
            }
        }
        for inst in 0..view.len() {
            match view.op(inst) {
                Op::CallIndirect => {
                    any_indirect_call = true;
                }
                Op::FuncAddr => {
                    if let Some(&rw) = view.data.get(inst) {
                        let ref_id = RefId(rw);
                        let ref_kind = view.refs.get(ref_id.index()).map_or(0, |r| r.kind);
                        if let Some(Target::Func(cid)) = external.target(mb.id, ref_id)
                            && let Some(&cidx) = id_to_index.get(&cid)
                            && let Some(Some(fp)) = body_sig_fps.get(cidx).copied()
                        {
                            if let Some(slot) = internally_reached.get_mut(cidx) {
                                *slot = true;
                            }
                            impls.push(ChaImplEntry {
                                sig_fp: fp,
                                callee_id: cid,
                                source_body: mb.id,
                                source_ref: ref_id,
                                ref_kind,
                            });
                        } else {
                            module_is_closed = false;
                        }
                    }
                }
                Op::FromExposed | Op::Asm | Op::AsmBr => {
                    module_is_closed = false;
                }
                Op::Call | Op::Invoke | Op::TailCall => {
                    if let Some(es) = view.data.get(inst).and_then(|&d| usize::try_from(d).ok())
                        && let Some(&rw) = view.extra.get(es)
                    {
                        if let Some(Target::Func(cid)) = external.target(mb.id, RefId(rw))
                            && let Some(&cidx) = id_to_index.get(&cid)
                        {
                            if let Some(slot) = internally_reached.get_mut(cidx) {
                                *slot = true;
                            }
                        } else {
                            module_is_closed = false;
                        }
                    }
                }
                _ => {}
            }
        }
        for reloc in view.data_relocs {
            let ref_id = RefId(reloc.target);
            if let Some(r) = view.refs.get(ref_id.index())
                && RefKind::from_word(r.kind) == Some(RefKind::Func)
            {
                if let Some(Target::Func(cid)) = external.target(mb.id, ref_id)
                    && let Some(&cidx) = id_to_index.get(&cid)
                    && let Some(Some(fp)) = body_sig_fps.get(cidx).copied()
                {
                    if let Some(slot) = internally_reached.get_mut(cidx) {
                        *slot = true;
                    }
                    impls.push(ChaImplEntry {
                        sig_fp: fp,
                        callee_id: cid,
                        source_body: mb.id,
                        source_ref: ref_id,
                        ref_kind: r.kind,
                    });
                } else {
                    module_is_closed = false;
                }
            }
        }
    }

    if !any_indirect_call {
        return Ok(cha_imports);
    }

    // Deduplicate implementers deterministically by `(sig_fp, callee_id)`, preferring concrete
    // `source_ref != DIRECT_BODY_REF` entries first so existing caller refs are reused when available.
    impls.sort_unstable_by(|a, b| {
        a.sig_fp
            .cmp(&b.sig_fp)
            .then_with(|| a.callee_id.cmp(&b.callee_id))
            .then_with(|| (a.source_ref == ImportedRef::DIRECT_BODY_REF).cmp(&(b.source_ref == ImportedRef::DIRECT_BODY_REF)))
            .then_with(|| a.source_body.cmp(&b.source_body))
            .then_with(|| a.source_ref.0.cmp(&b.source_ref.0))
    });
    let mut iw = 0usize;
    for ir in 0..impls.len() {
        let Some(&cur) = impls.get(ir) else {
            break;
        };
        let dup = iw
            .checked_sub(1)
            .and_then(|p| impls.get(p))
            .is_some_and(|prev| prev.sig_fp == cur.sig_fp && prev.callee_id == cur.callee_id);
        if !dup {
            if let Some(slot) = impls.get_mut(iw) {
                *slot = cur;
            }
            iw += 1;
        }
    }
    impls.truncate(iw);

    // Deduplicate vtable slot entries deterministically by `(slot_offset, sig_fp, callee_id, vtable_id)`.
    vtable_slots.sort_unstable_by(|a, b| {
        a.slot_offset
            .cmp(&b.slot_offset)
            .then_with(|| a.sig_fp.cmp(&b.sig_fp))
            .then_with(|| a.callee_id.cmp(&b.callee_id))
            .then_with(|| a.vtable_id.cmp(&b.vtable_id))
    });
    let mut vw = 0usize;
    for vr in 0..vtable_slots.len() {
        let Some(&cur) = vtable_slots.get(vr) else {
            break;
        };
        let dup = vw.checked_sub(1).and_then(|p| vtable_slots.get(p)).is_some_and(|prev| {
            prev.slot_offset == cur.slot_offset
                && prev.sig_fp == cur.sig_fp
                && prev.callee_id == cur.callee_id
                && prev.vtable_id == cur.vtable_id
        });
        if !dup {
            if let Some(slot) = vtable_slots.get_mut(vw) {
                *slot = cur;
            }
            vw += 1;
        }
    }
    vtable_slots.truncate(vw);

    // Any genuine root function (not reached via any internal call, vtable, static, or FuncAddr)
    // that takes a `Ty::PTR` entry parameter could receive an external vtable or function pointer
    // from outside the module, opening the world.
    if module_is_closed {
        for (idx, mb) in module.iter().enumerate() {
            if !internally_reached.get(idx).copied().unwrap_or(false) {
                let view = mb.func.view();
                let entry_params = view.params(crate::Block(0));
                for p in entry_params {
                    if view.tys.get(p).is_some_and(|&t| Ty(t) == Ty::PTR) {
                        module_is_closed = false;
                        break;
                    }
                }
                if !module_is_closed {
                    break;
                }
            }
        }
    }

    // 2. Apply direct devirt (exact FuncAddr, exact known vtable slot, and closed-world CHA
    //    single-implementer), then PGO `BPG1` PIC `speculative_devirt`, then open-world guarded CHA.
    for idx in 0..n {
        let Some(mb) = module.get_mut(idx) else {
            break;
        };
        let Some(imps) = cha_imports.get_mut(idx) else {
            break;
        };

        // Step 2a: Direct unguarded devirt (FuncAddr, exact known vtable, closed-world CHA).
        let mut direct_targets: OwnVec<DirectTarget, A> = OwnVec::new_in(alloc);
        let mut pending_cha_direct: OwnVec<(u32, SigId, ChaImplEntry), A> = OwnVec::new_in(alloc);
        {
            let view = mb.func.view();
            for inst in 0..view.len() {
                if view.op(inst) != Op::CallIndirect {
                    continue;
                }
                let Ok(inst_u32) = u32::try_from(inst) else {
                    continue;
                };
                if let Some((callee_ref, sig_id)) = find_direct_func_addr_site(view, inst) {
                    direct_targets.push(DirectTarget::new(inst_u32, callee_ref, sig_id));
                    continue;
                }
                if let Some((_, known_vt_ref, byte_off, sig_id)) = find_vtable_load_base(view, inst)
                    && let Some(fp) = sig_fingerprint(view, sig_id)
                {
                    if let Some(vt_ref) = known_vt_ref {
                        // Exact known concrete vtable: unconditionally devirtualizable even open-world!
                        if let Some(Target::Datum(vtable_id)) = external.target(mb.id, vt_ref) {
                            let mut sole_callee: Option<BodyId> = None;
                            let mut ambiguous = false;
                            for &ve in vtable_slots.iter() {
                                if ve.vtable_id == vtable_id
                                    && ve.slot_offset == byte_off
                                    && ve.sig_fp == fp
                                {
                                    match sole_callee {
                                        None => sole_callee = Some(ve.callee_id),
                                        Some(prev) if prev != ve.callee_id => {
                                            ambiguous = true;
                                            break;
                                        }
                                        _ => {}
                                    }
                                }
                            }
                            if !ambiguous
                                && let Some(cid) = sole_callee
                                && let Some(entry) =
                                    cha_entry_for_callee(&impls, id_to_index, &body_sig_fps, cid, fp)
                            {
                                pending_cha_direct.push((inst_u32, sig_id, entry));
                                continue;
                            }
                        }
                    } else if module_is_closed {
                        // Closed-World CHA for `&dyn Trait` / `using` dynamic vtable calls:
                        // exactly 1 concrete impl reachable across all vtables at `(byte_off, fp)`.
                        let mut sole_callee: Option<BodyId> = None;
                        let mut ambiguous = false;
                        for &ve in vtable_slots.iter() {
                            if ve.slot_offset == byte_off && ve.sig_fp == fp {
                                match sole_callee {
                                    None => sole_callee = Some(ve.callee_id),
                                    Some(prev) if prev != ve.callee_id => {
                                        ambiguous = true;
                                        break;
                                    }
                                    _ => {}
                                }
                            }
                        }
                        if !ambiguous
                            && let Some(cid) = sole_callee
                            && let Some(entry) =
                                cha_entry_for_callee(&impls, id_to_index, &body_sig_fps, cid, fp)
                        {
                            pending_cha_direct.push((inst_u32, sig_id, entry));
                            continue;
                        }
                    }
                    continue;
                }
                if module_is_closed
                    && let Some(es) = view.data.get(inst).and_then(|&d| usize::try_from(d).ok())
                    && let Some(&sig_word) = view.extra.get(es.saturating_add(1))
                {
                    let sig_id = SigId(sig_word);
                    if let Some(fp) = sig_fingerprint(view, sig_id) {
                        let start = impls.partition_point(|e| e.sig_fp < fp);
                        let mut end = start;
                        while impls.get(end).is_some_and(|e| e.sig_fp == fp) {
                            end += 1;
                        }
                        if end.saturating_sub(start) == 1
                            && let Some(&sole) = impls.get(start)
                        {
                            pending_cha_direct.push((inst_u32, sig_id, sole));
                        }
                    }
                }
            }
        }
        for &(inst_u32, sig_id, entry) in pending_cha_direct.iter() {
            if let Some(callee_ref) = ensure_cha_callee_ref(mb.id, &mut mb.func, entry, external, imps) {
                direct_targets.push(DirectTarget::new(inst_u32, callee_ref, sig_id));
            }
        }
        if !direct_targets.is_empty() {
            let dev = direct_devirt(mb.func.view(), direct_targets.as_slice(), alloc)?;
            if dev.stats.sites_devirtualized > 0 {
                mb.func = dev.func;
            }
        }

        // Step 2b-i: Pre-resolved explicit PGO `speculative_devirt` (takes priority over guesses).
        // Direct devirt edits in place. Defunctionalization and guarded
        // rewrites split blocks, invalidating input instruction offsets.
        if let Some(pgo_targets) = (!renumbered.contains(&mb.id)).then(|| indirect.targets(mb.id))
            && !pgo_targets.is_empty()
        {
            let dev = speculative_devirt(mb.func.view(), pgo_targets, min_hit_percent, alloc)?;
            if dev.stats.sites_devirtualized > 0 {
                renumbered.insert(mb.id);
                mb.func = dev.func;
            }
        }

        // Step 2b-ii: Persisted `BPG1` `IndirectSiteEntry` Profile-Guided PIC!
        // Emits `if vtable == EXPECTED_VTABLE { direct_call(); } else { indirect_call(); }` when
        // a target maps to a unique vtable at that slot (monomorphic when `>= 90%`, or top-2
        // bimorphic when combined hits `>= min_hit_percent`).
        if let Some(bpg_sites) = (!renumbered.contains(&mb.id)).then(|| indirect.indirect_sites(mb.id))
            && !bpg_sites.is_empty()
        {
            struct PendingPic {
                inst_u32: u32,
                sig_id: SigId,
                e1: ChaImplEntry,
                hit1: u8,
                vt1: Option<VtableSlotEntry>,
                second: Option<(ChaImplEntry, u8, Option<VtableSlotEntry>)>,
            }
            let mut pending_pic: OwnVec<PendingPic, A> = OwnVec::with_capacity_in(bpg_sites.len(), alloc);
            {
                let view = mb.func.view();
                for site in bpg_sites.iter() {
                    if site.total_count == 0 {
                        continue;
                    }
                    let Ok(inst) = usize::try_from(site.site_inst) else {
                        continue;
                    };
                    if inst >= view.len()
                        || view.op(inst) != Op::CallIndirect
                        || Flags(view.flags.get(inst).copied().unwrap_or(0)).contains(Flags::COLD)
                    {
                        continue;
                    }
                    let Some(es) = view.data.get(inst).and_then(|&d| usize::try_from(d).ok()) else {
                        continue;
                    };
                    let Some(&sig_word) = view.extra.get(es.saturating_add(1)) else {
                        continue;
                    };
                    let sig_id = SigId(sig_word);
                    let Some(fp) = sig_fingerprint(view, sig_id) else {
                        continue;
                    };
                    let t0 = site.top_targets[0];
                    let hit0 = site.hit_percent(0);
                    if t0.count == 0 {
                        continue;
                    }
                    let Some(e1) = cha_entry_for_callee(&impls, id_to_index, &body_sig_fps, t0.target, fp)
                    else {
                        continue;
                    };
                    let dyn_vt_off = find_vtable_load_base(view, inst)
                        .and_then(|(_, known, off, _)| known.is_none().then_some(off));
                    let vt1 = dyn_vt_off.and_then(|off| {
                        unique_vtable_for_callee(&vtable_slots, off, fp, t0.target)
                    });

                    let second = if hit0 < PIC_DOMINANT_PERCENT {
                        let t1 = site.top_targets[1];
                        let hit1 = site.hit_percent(1);
                        if t1.count > 0
                            && hit1 > 0
                            && t1.target != t0.target
                            && hit0.saturating_add(hit1) >= min_hit_percent
                        {
                            cha_entry_for_callee(&impls, id_to_index, &body_sig_fps, t1.target, fp).map(
                                |e2| {
                                    let vt2 = dyn_vt_off.and_then(|off| {
                                        unique_vtable_for_callee(&vtable_slots, off, fp, t1.target)
                                    });
                                    (e2, hit1, vt2)
                                },
                            )
                        } else {
                            None
                        }
                    } else {
                        None
                    };

                    let total_hit = match second {
                        Some((_, h2, _)) => hit0.saturating_add(h2),
                        None => hit0,
                    };
                    if total_hit >= min_hit_percent {
                        pending_pic.push(PendingPic {
                            inst_u32: site.site_inst,
                            sig_id,
                            e1,
                            hit1: hit0,
                            vt1,
                            second,
                        });
                    }
                }
            }
            if !pending_pic.is_empty() {
                let mut pic_targets: OwnVec<IndirectTarget, A> =
                    OwnVec::with_capacity_in(pending_pic.len(), alloc);
                for p in pending_pic.iter() {
                    let Some(r1) = ensure_cha_callee_ref(mb.id, &mut mb.func, p.e1, external, imps)
                    else {
                        continue;
                    };
                    let mut target = if let Some((e2, h2, vt2)) = p.second
                        && let Some(r2) = ensure_cha_callee_ref(mb.id, &mut mb.func, e2, external, imps)
                    {
                        let mut t = IndirectTarget::bimorphic(p.inst_u32, r1, p.hit1, r2, h2, p.sig_id);
                        if let Some(vt) = vt2
                            && let Some(vref2) =
                                ensure_cha_vtable_ref(mb.id, &mut mb.func, vt, external, imps)
                        {
                            t = t.with_secondary_vtable(vref2);
                        }
                        t
                    } else {
                        IndirectTarget::monomorphic(p.inst_u32, r1, p.sig_id, p.hit1)
                    };
                    if let Some(vt) = p.vt1
                        && let Some(vref1) =
                            ensure_cha_vtable_ref(mb.id, &mut mb.func, vt, external, imps)
                    {
                        target = target.with_vtable(vref1);
                    }
                    pic_targets.push(target);
                }
                if !pic_targets.is_empty() {
                    let dev = speculative_devirt(mb.func.view(), pic_targets.as_slice(), min_hit_percent, alloc)?;
                    if dev.stats.sites_devirtualized > 0 {
                        renumbered.insert(mb.id);
                        mb.func = dev.func;
                    }
                }
            }
        }

        // Step 2c: Open-world guarded CHA (1 or 2 reachable implementers matching vtable slot or sig).
        struct PendingGuarded {
            inst_u32: u32,
            sig_id: SigId,
            e1: ChaImplEntry,
            vt1: Option<VtableSlotEntry>,
            e2: Option<(ChaImplEntry, Option<VtableSlotEntry>)>,
        }
        let mut pending_guarded: OwnVec<PendingGuarded, A> = OwnVec::new_in(alloc);
        {
            let view = mb.func.view();
            for inst in 0..view.len() {
                if view.op(inst) != Op::CallIndirect
                    || Flags(view.flags.get(inst).copied().unwrap_or(0)).contains(Flags::COLD)
                {
                    continue;
                }
                let Ok(inst_u32) = u32::try_from(inst) else {
                    continue;
                };
                let Some(es) = view.data.get(inst).and_then(|&d| usize::try_from(d).ok()) else {
                    continue;
                };
                let Some(&sig_word) = view.extra.get(es.saturating_add(1)) else {
                    continue;
                };
                let sig_id = SigId(sig_word);
                let Some(fp) = sig_fingerprint(view, sig_id) else {
                    continue;
                };

                // Prefer vtable-slot-filtered candidates when this is a dynamic vtable call.
                if let Some((_, None, byte_off, _)) = find_vtable_load_base(view, inst) {
                    let mut cands: [Option<BodyId>; 3] = [None; 3];
                    let mut ccount = 0usize;
                    for &ve in vtable_slots.iter() {
                        if ve.slot_offset == byte_off && ve.sig_fp == fp {
                            if !cands[..ccount].contains(&Some(ve.callee_id)) {
                                if ccount < 3 {
                                    cands[ccount] = Some(ve.callee_id);
                                }
                                ccount += 1;
                                if ccount > 2 {
                                    break;
                                }
                            }
                        }
                    }
                    if ccount == 1
                        && let Some(c1) = cands[0]
                        && let Some(e1) = cha_entry_for_callee(&impls, id_to_index, &body_sig_fps, c1, fp)
                    {
                        let vt1 = unique_vtable_for_callee(&vtable_slots, byte_off, fp, c1);
                        pending_guarded.push(PendingGuarded { inst_u32, sig_id, e1, vt1, e2: None });
                        continue;
                    } else if ccount == 2
                        && let (Some(c1), Some(c2)) = (cands[0], cands[1])
                        && let Some(e1) = cha_entry_for_callee(&impls, id_to_index, &body_sig_fps, c1, fp)
                        && let Some(e2) = cha_entry_for_callee(&impls, id_to_index, &body_sig_fps, c2, fp)
                    {
                        let vt1 = unique_vtable_for_callee(&vtable_slots, byte_off, fp, c1);
                        let vt2 = unique_vtable_for_callee(&vtable_slots, byte_off, fp, c2);
                        pending_guarded.push(PendingGuarded {
                            inst_u32,
                            sig_id,
                            e1,
                            vt1,
                            e2: Some((e2, vt2)),
                        });
                        continue;
                    }
                    if ccount > 2 {
                        continue;
                    }
                }

                let start = impls.partition_point(|e| e.sig_fp < fp);
                let mut end = start;
                while impls.get(end).is_some_and(|e| e.sig_fp == fp) {
                    end += 1;
                }
                let count = end.saturating_sub(start);
                if count == 1
                    && let Some(&e1) = impls.get(start)
                {
                    pending_guarded.push(PendingGuarded { inst_u32, sig_id, e1, vt1: None, e2: None });
                } else if count == 2
                    && let Some(&e1) = impls.get(start)
                    && let Some(&e2) = impls.get(start + 1)
                {
                    pending_guarded.push(PendingGuarded {
                        inst_u32,
                        sig_id,
                        e1,
                        vt1: None,
                        e2: Some((e2, None)),
                    });
                }
            }
        }
        if !pending_guarded.is_empty() {
            let mut guarded_targets: OwnVec<IndirectTarget, A> =
                OwnVec::with_capacity_in(pending_guarded.len(), alloc);
            for p in pending_guarded.iter() {
                let Some(r1) = ensure_cha_callee_ref(mb.id, &mut mb.func, p.e1, external, imps) else {
                    continue;
                };
                let mut target = if let Some((e2, vt2)) = p.e2
                    && let Some(r2) = ensure_cha_callee_ref(mb.id, &mut mb.func, e2, external, imps)
                {
                    let mut t = IndirectTarget::bimorphic(p.inst_u32, r1, 50, r2, 50, p.sig_id);
                    if let Some(vt) = vt2
                        && let Some(vref2) =
                            ensure_cha_vtable_ref(mb.id, &mut mb.func, vt, external, imps)
                    {
                        t = t.with_secondary_vtable(vref2);
                    }
                    t
                } else {
                    IndirectTarget::monomorphic(p.inst_u32, r1, p.sig_id, 100)
                };
                if let Some(vt) = p.vt1
                    && let Some(vref1) =
                        ensure_cha_vtable_ref(mb.id, &mut mb.func, vt, external, imps)
                {
                    target = target.with_vtable(vref1);
                }
                guarded_targets.push(target);
            }
            if !guarded_targets.is_empty() {
                let dev = speculative_devirt(mb.func.view(), guarded_targets.as_slice(), 80, alloc)?;
                if dev.stats.sites_devirtualized > 0 {
                    renumbered.insert(mb.id);
                    mb.func = dev.func;
                }
            }
        }

        // Step 2d: Whole-program closed-set defunctionalization (`defunc::defunctionalize`) for
        // remaining non-cold `Op::CallIndirect` sites whose dynamic vtable slot or address-taken
        // signature has `2..=16` reachable module-graph implementers. Always uses
        // `ClosedDefault::ColdIndirectFallback` so any external/FFI-supplied callee remains 100%
        // sound.
        const MAX_WHOLE_PROG_DEFUNC_TARGETS: usize = 16;
        struct PendingDefunc {
            inst_u32: u32,
            sig_id: SigId,
            cand_start: usize,
            cand_len: usize,
        }
        let mut pending_defunc: OwnVec<PendingDefunc, A> = OwnVec::new_in(alloc);
        let mut pending_entries: OwnVec<ChaImplEntry, A> = OwnVec::new_in(alloc);
        {
            let view = mb.func.view();
            for inst in 0..view.len() {
                if view.op(inst) != Op::CallIndirect
                    || Flags(view.flags.get(inst).copied().unwrap_or(0)).contains(Flags::COLD)
                {
                    continue;
                }
                let Ok(inst_u32) = u32::try_from(inst) else {
                    continue;
                };
                let Some(es) = view.data.get(inst).and_then(|&d| usize::try_from(d).ok()) else {
                    continue;
                };
                let Some(&sig_word) = view.extra.get(es.saturating_add(1)) else {
                    continue;
                };
                let sig_id = SigId(sig_word);
                let Some(fp) = sig_fingerprint(view, sig_id) else {
                    continue;
                };

                let cand_start = pending_entries.len();
                let mut overflowed = false;
                let mut handled_vtable = false;
                if let Some((_, None, byte_off, _)) = find_vtable_load_base(view, inst) {
                    handled_vtable = true;
                    let mut seen_ids: OwnVec<BodyId, A> = OwnVec::new_in(alloc);
                    for &ve in vtable_slots.iter() {
                        if ve.slot_offset == byte_off && ve.sig_fp == fp {
                            if !seen_ids.contains(&ve.callee_id) {
                                if seen_ids.len() >= MAX_WHOLE_PROG_DEFUNC_TARGETS {
                                    overflowed = true;
                                    break;
                                }
                                let Some(entry) = cha_entry_for_callee(
                                    &impls,
                                    id_to_index,
                                    &body_sig_fps,
                                    ve.callee_id,
                                    fp,
                                ) else {
                                    overflowed = true;
                                    break;
                                };
                                seen_ids.push(ve.callee_id);
                                pending_entries.push(entry);
                            }
                        }
                    }
                }
                if !handled_vtable {
                    let start = impls.partition_point(|e| e.sig_fp < fp);
                    let mut end = start;
                    while impls.get(end).is_some_and(|e| e.sig_fp == fp) {
                        end += 1;
                    }
                    let count = end.saturating_sub(start);
                    if (2..=MAX_WHOLE_PROG_DEFUNC_TARGETS).contains(&count) {
                        for &entry in &impls[start..end] {
                            pending_entries.push(entry);
                        }
                    }
                }
                let cand_len = pending_entries.len().saturating_sub(cand_start);
                if !overflowed && (2..=MAX_WHOLE_PROG_DEFUNC_TARGETS).contains(&cand_len) {
                    pending_defunc.push(PendingDefunc { inst_u32, sig_id, cand_start, cand_len });
                } else {
                    pending_entries.truncate(cand_start);
                }
            }
        }
        if !pending_defunc.is_empty() {
            let mut resolved_refs: OwnVec<RefId, A> =
                OwnVec::with_capacity_in(pending_entries.len(), alloc);
            let mut site_ranges: OwnVec<(u32, SigId, usize, usize), A> =
                OwnVec::with_capacity_in(pending_defunc.len(), alloc);
            for p in pending_defunc.iter() {
                let ref_start = resolved_refs.len();
                let mut all_ok = true;
                for &entry in &pending_entries[p.cand_start..p.cand_start + p.cand_len] {
                    if let Some(r) = ensure_cha_callee_ref(mb.id, &mut mb.func, entry, external, imps)
                    {
                        if !resolved_refs[ref_start..].contains(&r) {
                            resolved_refs.push(r);
                        }
                    } else {
                        all_ok = false;
                        break;
                    }
                }
                let ref_len = resolved_refs.len().saturating_sub(ref_start);
                if all_ok && ref_len >= 2 {
                    site_ranges.push((p.inst_u32, p.sig_id, ref_start, ref_len));
                } else {
                    resolved_refs.truncate(ref_start);
                }
            }
            if !site_ranges.is_empty() {
                let mut sites: OwnVec<DefuncSite<'_>, A> =
                    OwnVec::with_capacity_in(site_ranges.len(), alloc);
                for &(inst_u32, sig_id, start, len) in site_ranges.iter() {
                    sites.push(
                        DefuncSite::from_callee_set(
                            inst_u32,
                            sig_id,
                            &resolved_refs[start..start + len],
                        )
                        .with_default_policy(ClosedDefault::ColdIndirectFallback),
                    );
                }
                let (def_func, def_stats) =
                    defunctionalize(mb.func.view(), sites.as_slice(), alloc)?;
                if def_stats.sites_defunctionalized > 0 || def_stats.sites_devirt_direct > 0 {
                    renumbered.insert(mb.id);
                    mb.func = def_func;
                }
            }
        }
    }

    Ok(cha_imports)
}

/// Full Optimizer Cross-Function Bottom-Up ThinLTO:
///
/// 1. Runs whole-program CHA (direct unguarded single-implementer when closed-world proven,
///    guarded mono/bimorphic otherwise) and PGO `dyn Trait` / fn-pointer [`speculative_devirt`]
///    across the module BEFORE Tarjan SCC condensation, exposing newly direct
///    `caller -> hot_dyn_impl` edges to the bottom-up call graph.
/// 2. Condenses the enriched call graph with iterative Tarjan SCCs (callees before callers).
/// 3. For each SCC bottom-up: simplifies callees, runs PGO-guided multi-function inlining
///    (`inline_guided_with_cache`, splicing chains `a -> b -> c` and devirtualized `dyn` methods),
///    eliminates direct self-tail-calls into loops ([`eliminate_self_tail_calls`]), and runs the
///    full cross-function optimizer pipeline (`SROA -> aegraph -> BCE -> Loop Unswitching -> Memory
///    LICM/DSE -> 4x SIMD Auto-Vectorization -> 4x Scalar Unrolling -> Superopt`) over the merged
///    multi-function body!
pub fn lto_optimize_module_opt<A: Allocator + Copy>(
    module: OwnVec<ModuleBody<A>, A>,
    external: &dyn Bodies,
    weights: &dyn SiteWeights,
    indirect: &dyn IndirectProfiles,
    policy: InlinePolicy,
    opts: OptLtoOpts,
    alloc: A,
) -> Result<ModuleLto<A>, SimplifyError> {
    lto_optimize_module_opt_with_alloc_classifier(
        module,
        external,
        weights,
        indirect,
        policy,
        opts,
        |_, _| None,
        alloc,
    )
}

/// Same as [`lto_optimize_module_opt`], additionally accepting an allocator/deallocator reference
/// classifier (`classify_alloc(body_id, ref_id)`) so fixed-size heap allocations passed to
/// bottom-up-proven non-escaping internal callees are promoted to stack slots
/// ([`promote_body_heap_to_stack_with_escape`]) before SROA and the cross-function optimizer.
#[expect(clippy::too_many_arguments, reason = "full-optimizer LTO entry point with allocator classifier for interprocedural escape promotion")]
pub fn lto_optimize_module_opt_with_alloc_classifier<A: Allocator + Copy>(
    mut module: OwnVec<ModuleBody<A>, A>,
    external: &dyn Bodies,
    weights: &dyn SiteWeights,
    indirect: &dyn IndirectProfiles,
    policy: InlinePolicy,
    opts: OptLtoOpts,
    classify_alloc: impl Fn(BodyId, RefId) -> Option<AllocRole>,
    alloc: A,
) -> Result<ModuleLto<A>, SimplifyError> {
    // Phase 0a: Whole-program automatic defunctionalization (`defunctionalize_auto`) BEFORE
    // CHA / call-graph construction so closed `CallIndirect` closures / `dyn Fn` combinators
    // collapse into direct `Op::Call`s, enter Tarjan SCC order, and get inlined bottom-up!
    // Open `CallIndirect` sites (unknown callee set) are left completely untouched.
    let mut renumbered = Set::new(SetOpts { hasher: FixedState, alloc, capacity: None });
    for mb in module.iter_mut() {
        let has_indirect = (0..mb.func.view().len()).any(|i| mb.func.view().op(i) == Op::CallIndirect);
        if has_indirect {
            let (def_func, def_stats) = defunctionalize_auto(
                mb.func.view(),
                DEFAULT_MAX_AUTO_TARGETS,
                ClosedDefault::LastCandidate,
                alloc,
            )?;
            if def_stats.indirect_calls_eliminated > 0 {
                renumbered.insert(mb.id);
                mb.func = def_func;
            }
        }
    }

    // Phase 0b: Whole-program CHA + PGO devirtualization BEFORE call-graph construction so newly
    // direct calls enter Tarjan SCC order and get inlined bottom-up!
    let mut pre_id_to_index: Map<BodyId, usize, FixedState, A> = Map::new(MapOpts {
        hasher: FixedState,
        alloc,
        capacity: Some(module.len()),
    });
    for (idx, mb) in module.iter().enumerate() {
        pre_id_to_index.insert(mb.id, idx);
    }
    let cha_imports = devirt_module_cha_and_pgo(
        module.as_mut_slice(),
        &mut renumbered,
        &pre_id_to_index,
        external,
        indirect,
        opts.min_devirt_hit_percent,
        alloc,
    )?;
    let cha_overlay = ChaBodiesOverlay {
        id_to_index: &pre_id_to_index,
        cha_imports: cha_imports.as_slice(),
        external,
    };

    // Phase 1: Bottom-up Tarjan SCC multi-function PGO inlining with reg-pressure headroom and
    // bottom-up SCC escape summaries.
    let profile = InputSiteWeights {
        input: weights,
        valid: |caller: BodyId| !renumbered.contains(&caller),
    };
    let mut lto =
        lto_optimize_module_with_budget(module, &cha_overlay, &profile, policy, opts.reg_budget, alloc)?;

    // Merge any CHA-synthesized `ImportedRef` entries into each `OptimizedBody::imported_refs`
    // so downstream callers resolving `RefId`s see them identically to inline-imported refs.
    for (idx, imps) in cha_imports.iter().enumerate() {
        if !imps.is_empty()
            && let Some(ob) = lto.bodies.get_mut(idx)
        {
            let existing_len = ob.imported_refs.len();
            ob.imported_refs.reserve(imps.len());
            for &imp in imps.iter() {
                if ob.imported_refs
                    .get(..existing_len)
                    .unwrap_or(&[])
                    .binary_search_by_key(&imp.caller_ref.0, |r| r.caller_ref.0)
                    .is_err()
                {
                    ob.imported_refs.push(imp);
                }
            }
            if ob.imported_refs.len() > existing_len {
                ob.imported_refs.sort_unstable_by_key(|r| r.caller_ref.0);
                ob.imported_refs.dedup_by_key(|r| r.caller_ref.0);
            }
        }
    }

    let mut id_to_index: Map<BodyId, usize, FixedState, A> = Map::new(MapOpts {
        hasher: FixedState,
        alloc,
        capacity: Some(lto.bodies.len()),
    });
    for (idx, ob) in lto.bodies.iter().enumerate() {
        id_to_index.insert(ob.id, idx);
    }

    // Phase 1.5: Post-inline defunctionalization & follow-up inlining for higher-order combinators
    // (when inlining `apply(f, x)` exposed a closed `CallIndirect` inside its caller), followed by
    // propagating `FnAttrs::PURE` -> `Flags::PURE` onto direct call sites!
    let mut post_summaries: Map<BodyId, FnSummary, FixedState, A> = Map::new(MapOpts {
        hasher: FixedState,
        alloc,
        capacity: Some(lto.bodies.len()),
    });
    for ob in lto.bodies.iter() {
        post_summaries.insert(ob.id, ob.summary);
    }
    for idx in 0..lto.bodies.len() {
        let Some(body_id) = lto.bodies.get(idx).map(|b| b.id) else {
            continue;
        };
        let has_indirect = lto
            .bodies
            .get(idx)
            .is_some_and(|b| (0..b.func.view().len()).any(|i| b.func.view().op(i) == Op::CallIndirect));
        if has_indirect {
            let def = if let Some(ob) = lto.bodies.get(idx) {
                defunctionalize_auto(
                    ob.func.view(),
                    DEFAULT_MAX_AUTO_TARGETS,
                    ClosedDefault::LastCandidate,
                    alloc,
                )?
            } else {
                continue;
            };
            if def.1.indirect_calls_eliminated > 0 {
                if let Some(ob) = lto.bodies.get_mut(idx) {
                    ob.func = def.0;
                }
                let inlined = {
                    let overlay = OptimizedBodies {
                        bodies: &lto.bodies,
                        id_to_index: &id_to_index,
                        external,
                    };
                    inline_guided_with_cache(
                        lto.bodies[idx].func.view(),
                        body_id,
                        &overlay,
                        // Both inlining and defunctionalization changed the site numbering.
                        &crate::inline::NoWeights,
                        policy,
                        &mut post_summaries,
                        alloc,
                    )
                    .map_err(from_inline)?
                };
                let extra_spliced = inlined.read.len();
                lto.total_inlined_bodies = lto.total_inlined_bodies.saturating_add(extra_spliced);
                if let Some(ob) = lto.bodies.get_mut(idx) {
                    ob.func = if extra_spliced > 0 {
                        simplify_body(inlined.func.view(), alloc)?
                    } else {
                        inlined.func
                    };
                    ob.read.reserve(inlined.read.len());
                    for r in inlined.read {
                        ob.read.push(r);
                    }
                    ob.read.sort_unstable();
                    ob.read.dedup();
                    let existing_len = ob.imported_refs.len();
                    ob.imported_refs.reserve(inlined.imported_refs.len());
                    for imp in inlined.imported_refs {
                        if ob.imported_refs
                            .get(..existing_len)
                            .unwrap_or(&[])
                            .binary_search_by_key(&imp.caller_ref.0, |r| r.caller_ref.0)
                            .is_err()
                        {
                            ob.imported_refs.push(imp);
                        }
                    }
                    if ob.imported_refs.len() > existing_len {
                        ob.imported_refs.sort_unstable_by_key(|r| r.caller_ref.0);
                        ob.imported_refs.dedup_by_key(|r| r.caller_ref.0);
                    }
                    ob.summary = FnSummary::compute(ob.func.view(), &alloc);
                    post_summaries.insert(body_id, ob.summary);
                }
            }
        }
    }

    // Propagate verified `FnAttrs::PURE` from callees -> `Flags::PURE` on direct `Op::Call` sites!
    for idx in 0..lto.bodies.len() {
        let Some(body_id) = lto.bodies.get(idx).map(|b| b.id) else {
            continue;
        };
        let mut cloned = lto.bodies[idx].func.view().to_func_in(alloc);
        let stamped = {
            let overlay = OptimizedBodies {
                bodies: &lto.bodies,
                id_to_index: &id_to_index,
                external,
            };
            stamp_pure_call_flags(&mut cloned, body_id, &overlay)
        };
        if stamped > 0
            && let Some(ob) = lto.bodies.get_mut(idx)
        {
            ob.func = cloned;
        }
    }

    // Phase 2: Interprocedural escape-guided heap-to-stack promotion + self-tail-call elimination
    // (TCE) + full cross-function optimizer over every merged body so newly promoted slots and
    // newly formed loops get full SROA/aegraph/BCE/unswitch/memory-LICM/SIMD/unroll/superopt!
    for idx in 0..lto.bodies.len() {
        let promoted = if let Some(ob) = lto.bodies.get(idx) {
            let body_id = ob.id;
            let overlay = OptimizedBodies {
                bodies: &lto.bodies,
                id_to_index: &id_to_index,
                external,
            };
            promote_body_heap_to_stack_with_escape(
                ob.func.view(),
                |ref_id| classify_alloc(body_id, ref_id),
                |ref_id, arity| match classify_alloc(body_id, ref_id) {
                    Some(AllocRole::Alloc { size_arg, align_arg }) if arity == 1 + usize::from(align_arg.is_some()) => {
                        HeapFwdCallRole::Alloc { size_arg }
                    }
                    Some(AllocRole::Dealloc { ptr_arg }) if arity == 1 || arity == 3 => {
                        HeapFwdCallRole::Dealloc { ptr_arg }
                    }
                    _ => HeapFwdCallRole::ClobberingCall,
                },
                |ref_id| {
                    let (callee_id, _) = overlay.callee(body_id, ref_id)?;
                    let &c_idx = id_to_index.get(&callee_id)?;
                    if c_idx == idx {
                        return None;
                    }
                    lto.bodies.get(c_idx).map(|b| b.summary.escape_mask)
                },
                alloc,
            )?
        } else {
            None
        };
        if let Some((prom_func, _)) = promoted
            && let Some(ob) = lto.bodies.get_mut(idx)
        {
            ob.func = prom_func;
        }

        let pre_tce = if let Some(ob) = lto.bodies.get(idx) {
            let overlay = OptimizedBodies {
                bodies: &lto.bodies,
                id_to_index: &id_to_index,
                external,
            };
            eliminate_self_tail_calls_if_any(ob.func.view(), ob.id, &overlay, alloc)?
        } else {
            None
        };
        if let Some(ob) = lto.bodies.get_mut(idx) {
            if let Some((tce_func, _)) = pre_tce {
                ob.func = tce_func;
            }
            ob.func = opt_optimize_body(ob.func.view(), opts, alloc)?;
        }

        let post_tce = if let Some(ob) = lto.bodies.get(idx) {
            let overlay = OptimizedBodies {
                bodies: &lto.bodies,
                id_to_index: &id_to_index,
                external,
            };
            eliminate_self_tail_calls_if_any(ob.func.view(), ob.id, &overlay, alloc)?
        } else {
            None
        };
        if let Some(ob) = lto.bodies.get_mut(idx) {
            if let Some((tce_func, _)) = post_tce {
                ob.func = opt_optimize_body(tce_func.view(), opts, alloc)?;
            }
            let prev_refined_escape = ob.summary.escape_mask;
            let mut sum = FnSummary::compute(ob.func.view(), &alloc);
            if sum.escape_mask != 0 && (prev_refined_escape & !sum.escape_mask) == 0 && prev_refined_escape < sum.escape_mask {
                sum = sum.with_escape_mask(prev_refined_escape);
            }
            ob.summary = sum;
            ob.summary_changed = ob.summary.summary_hash != ob.prev_summary.summary_hash;
        }
    }

    // Split last so neither the inliner nor the optimizer revisits synthesized bodies.
    if opts.split_fastpaths {
        // The FMA feature can vary without changing argument registers.
        let fastpath = if opts.reg_budget.gprs == RegBudget::X86_64.gprs
            && opts.reg_budget.fprs == RegBudget::X86_64.fprs
        {
            FastpathOpts::x86_64_sysv()
        } else {
            FastpathOpts::aarch64()
        };
        lto.fastpath_splits = split_leaf_fastpaths(&mut lto.bodies, fastpath, alloc)?.splits;
    }
    Ok(lto)
}

/// The reference evaluator rejects tail calls. For single-result tests, keep the
/// exact callee, signature and argument words and spell the tail as call + return.
#[cfg(test)]
pub(crate) fn for_eval<A: Allocator + Copy>(view: View<'_>, alloc: A) -> Func<A> {
    use crate::simplify::dce::copy_remapped_checked;

    let rets = view.sig(SigId(view.head.sig)).rets;
    assert_eq!(rets.len(), 1);
    let mut values = OwnVec::with_capacity_in(view.len(), alloc);
    let mut inserted = 0;
    for i in 0..view.len() {
        values.push(u32_of(i + inserted));
        inserted += usize::from(view.op(i) == Op::TailCall);
    }
    let mut out = view.to_func_in(alloc);
    out.ops.clear();
    out.flags.clear();
    out.tys.clear();
    out.data.clear();
    out.attrs.clear();
    out.locs.clear();
    out.extra.clear();
    for start in out.block_starts.iter_mut() {
        *start = values[to_idx(*start)];
    }
    for i in 0..view.len() {
        let call = copy_remapped_checked(&view, i, &values, None, &mut out).unwrap();
        if view.op(i) == Op::TailCall {
            out.ops[to_idx(call)] = Op::Call.to_byte();
            out.tys[to_idx(call)] = rets[0].ty;
            out.ops.push(Op::Return.to_byte());
            out.flags.push(Flags::NONE.0);
            out.tys.push(Ty::NONE.0);
            out.attrs.push(0);
            out.locs.push(0);
            out.data.push(u32_of(out.extra.len()));
            out.extra.extend_from_slice(&[1, call]);
        }
    }
    crate::verify(out.view()).unwrap();
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        BlockKind, Flags, IntCond, Ty,
        builder::{Builder, Full, MemAttrs, Param, Variadic},
        eval::{self, Outcome, Val},
        func::{Conv, RefKind, SlotKind},
        inline::NoWeights,
        verify,
    };

    #[test]
    fn heapfwd_external_symbols_and_arities() {
        use HeapSymbol::{Compare, Free, Malloc, RustAlloc, RustDealloc, Shim};
        for (name, symbol, arity) in [
            ("__rust_alloc", RustAlloc, 2),
            ("___rust_dealloc", RustDealloc, 3),
            ("_RNvCs123_7___rustc12___rust_alloc", RustAlloc, 2),
            ("__RNvCs123_7___rustc14___rust_dealloc", RustDealloc, 3),
            ("_RNvCs123_7___rustc35___rust_no_alloc_shim_is_unstable_v2", Shim, 0),
            ("__rust_no_alloc_shim_is_unstable_v2", Shim, 0),
            ("free", Free, 1),
            ("memcmp", Compare, 3),
            ("_bcmp", Compare, 3),
        ] {
            assert_eq!(HeapSymbol::resolve(name), Some(symbol));
            assert_ne!(symbol.forwarding(arity), HeapFwdCallRole::ClobberingCall);
            assert_eq!(symbol.forwarding(arity + 1), HeapFwdCallRole::ClobberingCall);
        }
        for name in ["malloc", "_malloc"] {
            assert_eq!(HeapSymbol::resolve(name), Some(Malloc));
            assert_eq!(Malloc.allocation(), None);
            assert_eq!(Malloc.forwarding(1), HeapFwdCallRole::ClobberingCall);
            assert_eq!(Malloc.forwarding(2), HeapFwdCallRole::ClobberingCall);
        }
        for name in ["__rust_alloc_zeroed", "_Rfoo6memcmp", "_Rfoo7___rustc112___rust_alloc"] {
            assert_eq!(HeapSymbol::resolve(name), None);
        }
    }

    struct SingleSelfBodies<'a> {
        id: BodyId,
        ref_id: RefId,
        view: View<'a>,
    }

    impl Bodies for SingleSelfBodies<'_> {
        fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
            (from == self.id && reference == self.ref_id).then_some((self.id, self.view))
        }

        fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
            (from == self.id && reference == self.ref_id).then_some(Target::Func(self.id))
        }
    }

    struct TwoBodyBank<'a> {
        driver_id: BodyId,
        driver_to_dc: RefId,
        dc_id: BodyId,
        dc_self_ref: RefId,
        dc_view: View<'a>,
    }

    impl Bodies for TwoBodyBank<'_> {
        fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
            if (from == self.driver_id && reference == self.driver_to_dc)
                || (from == self.dc_id && reference == self.dc_self_ref)
            {
                return Some((self.dc_id, self.dc_view));
            }
            None
        }

        fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
            if (from == self.driver_id && reference == self.driver_to_dc)
                || (from == self.dc_id && reference == self.dc_self_ref)
            {
                return Some(Target::Func(self.dc_id));
            }
            None
        }
    }

    #[test]
    fn noinline_return_only_calls_fold_with_their_body_dependencies() {
        use crate::{builder::Facts, func::{Inline, ParamKind}};

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let caller = BodyId([1; 32]);
        let callee = BodyId([2; 32]);
        let wide = 0x1234_5678_9abc_def0u128;
        let result = [Param::of(Ty::I64)];
        for (returns_value, store, kind, resolved) in [
            (false, false, ParamKind::Value, true),
            (true, false, ParamKind::Value, true),
            (false, true, ParamKind::Value, true),
            (false, false, ParamKind::Sret, true),
            (false, false, ParamKind::Byval, true),
            (true, false, ParamKind::Value, false),
        ] {
            let rets: &[Param] = if returns_value { &result } else { &[] };
            let params = [Param {
                kind,
                facts: if kind == ParamKind::Value {
                    Facts::default()
                } else {
                    Facts { size: 8, align: 3, ..Facts::default() }
                },
                ..Param::of(Ty::PTR)
            }];
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &params, rets);
            b.set_signature(sig);
            b.set_attrs(FnAttrs::default().with_inline(Inline::Never));
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let ptr = b.param(Ty::PTR);
            if store {
                let v = b.iconst(Ty::I64, 9);
                b.store(Flags::NONE, v, ptr, 0, MemAttrs::aligned(3));
            }
            let constant = returns_value.then(|| b.iconst(Ty::I64, wide));
            b.ret(constant.as_ref().map_or(&[][..], core::slice::from_ref));
            let leaf = b.finish_checked().unwrap();

            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &result);
            b.set_signature(sig);
            let call_sig = b.sig(Conv::C, Variadic::No, &params, rets);
            let target = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let slot = b.slot(8, 3, SlotKind::Temp);
            let addr = b.slot_addr(slot);
            let call = b.call(Flags::NONE, target, call_sig, &[addr]);
            let answer = if returns_value { call } else { b.iconst(Ty::I64, 7) };
            b.ret(&[answer]);
            let driver = b.finish_checked().unwrap();
            let bank = TwoBodyBank {
                driver_id: caller,
                driver_to_dc: if resolved { target } else { RefId(crate::func::NONE) },
                dc_id: callee,
                dc_self_ref: RefId(crate::func::NONE),
                dc_view: leaf.view(),
            };
            let folded = resolved && !store && kind == ParamKind::Value;
            let fast = crate::inline::inline_trivial(
                driver.view(), caller, &bank, crate::inline::TRIVIAL, alloc,
            )
            .unwrap();
            assert_eq!(fast.func.ops.contains(&(Op::Call as u8)), !folded);
            assert_eq!(fast.read.contains(&callee), folded);
            let mut module = OwnVec::new_in(alloc);
            module.push(ModuleBody { id: caller, func: driver });
            module.push(ModuleBody { id: callee, func: leaf.view().to_func_in(alloc) });
            let out = lto_optimize_module(module, &bank, &NoWeights, InlinePolicy::default(), alloc)
                .unwrap();
            let optimized = &out.bodies[0];
            let view = optimized.func.view();
            verify(view).unwrap();
            assert_eq!(view.ops.contains(&(Op::Call as u8)), !folded);
            assert_eq!(optimized.read.contains(&callee), folded);
            if folded {
                let expected = if returns_value { wide } else { 7 };
                let Outcome::Returned(values) = eval::run_in(view, &[], 10_000, alloc).unwrap()
                else {
                    panic!("empty call did not return");
                };
                assert_eq!(values.as_slice(), &[Val::Int(expected)]);
            }
        }
    }

    #[test]
    fn default_opt_lto_outlines_a_slow_call_and_resolves_both_edges() {
        let alloc = blaze_own::testing::heap().alloc();
        let scalar = [Param::of(Ty::I64)];
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &scalar, &scalar);
        b.set_signature(sig);
        b.set_attrs(FnAttrs::default().with_inline(crate::func::Inline::Never));
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let doubled = b.binary(Op::Add, Flags::NONE, x, x);
        b.ret(&[doubled]);
        let helper = b.finish_checked().unwrap();

        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &scalar, &scalar);
        b.set_signature(sig);
        let reference = b.reference(RefKind::Func, 0);
        let [entry, hit, miss] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let x = b.param(Ty::I64);
        let limit = b.iconst(Ty::I64, 16);
        let in_bounds = b.icmp(IntCond::Ult, x, limit);
        b.br(Flags::NONE, in_bounds, (hit, &[]), (miss, &[]));
        b.begin(hit);
        let result = b.binary(Op::Add, Flags::NONE, x, limit);
        b.ret(&[result]);
        b.begin(miss);
        let result = b.call(Flags::NONE, reference, sig, &[x]);
        b.ret(&[result]);
        let original = b.finish_checked().unwrap();

        let id = BodyId([1; 32]);
        let bank = TwoBodyBank {
            driver_id: id,
            driver_to_dc: reference,
            dc_id: BodyId([2; 32]),
            dc_self_ref: RefId(crate::func::NONE),
            dc_view: helper.view(),
        };
        let mut module = OwnVec::new_in(alloc);
        module.push(ModuleBody { id, func: original.view().to_func_in(alloc) });
        let lto = lto_optimize_module_opt(
            module,
            &bank,
            &NoWeights,
            &NoIndirectProfiles,
            InlinePolicy::default(),
            OptLtoOpts::default(),
            alloc,
        )
        .unwrap();
        assert_eq!(lto.fastpath_splits.len(), 1);
        assert_eq!(lto.bodies.len(), 2);
        let edge = &lto.fastpath_splits[0];
        assert_eq!(edge.parent_id, id);
        assert_eq!(lto.bodies[0].id, id);
        assert_eq!(lto.bodies[1].id, edge.slow_id);
        let mut index = Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(2) });
        for (i, body) in lto.bodies.iter().enumerate() {
            verify(body.func.view()).unwrap();
            assert_eq!(body.summary.summary_hash, FnSummary::compute(body.func.view(), &alloc).summary_hash);
            index.insert(body.id, i);
        }
        let overlay = OptimizedBodies { bodies: &lto.bodies, id_to_index: &index, external: &bank };
        assert_eq!(overlay.target(id, edge.slow_ref), Some(Target::Func(edge.slow_id)));
        assert!(lto.bodies[0].summary_changed);
        let fast = lto.bodies[0].func.view();
        assert!((0..fast.len()).any(|i| fast.op(i) == Op::TailCall));
        let callable = for_eval(fast, alloc);
        for x in [0, 15, 16, 41] {
            let args = [Val::Int(x)];
            let before = eval::run_calls_in(original.view(), id, &args, 1000, &bank, alloc).unwrap();
            let view = if x < 16 { fast } else { callable.view() };
            let after = eval::run_calls_in(view, id, &args, 1000, &overlay, alloc).unwrap();
            assert_eq!(after, before, "input {x}");
        }
    }

    #[test]
    fn self_tce_turns_tail_recursive_sum_into_loop_and_matches_eval() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let self_ref = b.reference(RefKind::Func, 0);
        let [entry, done, recurse] = [(); 3].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let is_zero = b.icmp(IntCond::Eq, n, zero);
        b.br(Flags::NONE, is_zero, (done, &[]), (recurse, &[]));

        b.begin(done);
        b.ret(&[acc]);

        b.begin(recurse);
        let one = b.iconst(Ty::I64, 1);
        let next_n = b.binary(Op::Sub, Flags::NONE, n, one);
        let next_acc = b.binary(Op::Add, Flags::NONE, acc, n);
        let res = b.call(Flags::NONE, self_ref, sig, &[next_n, next_acc]);
        b.ret(&[res]);

        let func = b.finish_checked().unwrap();
        let self_id = BodyId([1u8; 32]);
        let bank = SingleSelfBodies { id: self_id, ref_id: self_ref, view: func.view() };

        let out = eliminate_self_tail_calls(func.view(), self_id, &bank, alloc).unwrap();
        assert_eq!(out.stats.tail_calls_eliminated, 1);
        verify(out.func.view()).unwrap();

        let call_count = (0..out.func.view().len())
            .filter(|&i| out.func.view().op(i) == Op::Call)
            .count();
        assert_eq!(call_count, 0, "expected direct self-tail-call eliminated into a loop");

        for &(nv, accv) in &[(0u64, 5u64), (1, 0), (10, 0), (25, 100)] {
            let args = [Val::Int(u128::from(nv)), Val::Int(u128::from(accv))];
            let before = eval::run_calls_in(func.view(), self_id, &args, 100_000, &bank, alloc).unwrap();
            let after = eval::run_in(out.func.view(), &args, 100_000, alloc).unwrap();
            assert_eq!(before, after, "tail-recursive sum mismatch on ({nv}, {accv})");
            let expected = accv + nv * (nv + 1) / 2;
            match after {
                Outcome::Returned(vals) => assert_eq!(vals.as_slice(), &[Val::Int(u128::from(expected))]),
                other => panic!("expected Returned, got {other:?}"),
            }
        }

        // Also verify `lto_optimize_module` itself eliminates the direct self-tail-call.
        let mut plain_module = OwnVec::with_capacity_in(1, alloc);
        plain_module.push(ModuleBody { id: self_id, func: func.view().to_func_in(alloc) });
        let plain_lto = lto_optimize_module(
            plain_module,
            &bank,
            &NoWeights,
            InlinePolicy::default(),
            alloc,
        )
        .unwrap();
        let plain_view = plain_lto.bodies.first().expect("one body").func.view();
        verify(plain_view).unwrap();
        let plain_calls = (0..plain_view.len()).filter(|&i| plain_view.op(i) == Op::Call).count();
        assert_eq!(plain_calls, 0, "expected lto_optimize_module to eliminate self-tail-call");
        let after_plain = eval::run_in(plain_view, &[Val::Int(25), Val::Int(100)], 100_000, alloc).unwrap();
        assert_eq!(
            after_plain,
            eval::run_calls_in(func.view(), self_id, &[Val::Int(25), Val::Int(100)], 100_000, &bank, alloc).unwrap()
        );

        // Also verify `lto_optimize_module_opt` eliminates the self-tail-call end-to-end.
        let mut module = OwnVec::with_capacity_in(1, alloc);
        module.push(ModuleBody { id: self_id, func: func.view().to_func_in(alloc) });
        let lto = lto_optimize_module_opt(
            module,
            &bank,
            &NoWeights,
            &NoIndirectProfiles,
            InlinePolicy::default(),
            OptLtoOpts::default(),
            alloc,
        )
        .unwrap();
        let lto_view = lto.bodies[0].func.view();
        verify(lto_view).unwrap();
        let lto_calls = (0..lto_view.len()).filter(|&i| lto_view.op(i) == Op::Call).count();
        assert_eq!(lto_calls, 0, "expected lto_optimize_module_opt to eliminate self-tail-call");
        let after_lto = eval::run_in(lto_view, &[Val::Int(25), Val::Int(100)], 100_000, alloc).unwrap();
        assert_eq!(
            after_lto,
            eval::run_calls_in(func.view(), self_id, &[Val::Int(25), Val::Int(100)], 100_000, &bank, alloc).unwrap()
        );
    }

    #[test]
    fn self_tce_divide_and_conquer_keeps_first_call_eliminates_tail_call_with_memmove_slot() {
        let alloc = blaze_own::testing::heap().alloc();

        // Build `dc(ptr: PTR, lo: I64, hi: I64) -> ()`:
        //   if lo >= hi { return; }
        //   swap(ptr[lo], ptr[hi]) using a local non-escaping 8-byte StackSlot + Op::Memmove;
        //   mid = (lo + hi) >> 1;
        //   dc(ptr, lo, mid);      // non-tail self-call (MUST remain Op::Call)
        //   dc(ptr, mid + 1, hi);  // tail self-call (MUST become loop back-edge)
        //   slot_dead(tmp);
        //   return;
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let dc_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[],
        );
        b.set_signature(dc_sig);
        let dc_self_ref = b.reference(RefKind::Func, 0);
        let tmp_slot = b.slot(8, 3, SlotKind::Temp);
        let [entry, done, work] = [(); 3].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let ptr = b.param(Ty::PTR);
        let lo = b.param(Ty::I64);
        let hi = b.param(Ty::I64);
        let base_case = b.icmp(IntCond::Uge, lo, hi);
        b.br(Flags::NONE, base_case, (done, &[]), (work, &[]));

        b.begin(done);
        b.ret(&[]);

        b.begin(work);
        let tmp_ptr = b.slot_addr(tmp_slot);
        let c8 = b.iconst(Ty::I64, 8);
        let lo_off = b.binary(Op::Mul, Flags::NONE, lo, c8);
        let hi_off = b.binary(Op::Mul, Flags::NONE, hi, c8);
        let p_lo = b.ptr_add(Flags::NONE, ptr, lo_off);
        let p_hi = b.ptr_add(Flags::NONE, ptr, hi_off);
        b.bulk(Op::Memmove, Flags::NONE, tmp_ptr, p_lo, c8, MemAttrs::aligned(3));
        b.bulk(Op::Memmove, Flags::NONE, p_lo, p_hi, c8, MemAttrs::aligned(3));
        b.bulk(Op::Memmove, Flags::NONE, p_hi, tmp_ptr, c8, MemAttrs::aligned(3));
        let sum = b.binary(Op::Add, Flags::NONE, lo, hi);
        let one = b.iconst(Ty::I64, 1);
        let mid = b.binary(Op::Lshr, Flags::NONE, sum, one);
        let mid_plus_1 = b.binary(Op::Add, Flags::NONE, mid, one);
        // Non-tail first recursive call:
        b.call(Flags::NONE, dc_self_ref, dc_sig, &[ptr, lo, mid]);
        // Tail second recursive call:
        b.call(Flags::NONE, dc_self_ref, dc_sig, &[ptr, mid_plus_1, hi]);
        b.slot_dead(tmp_slot);
        b.ret(&[]);

        let dc_func = b.finish_checked().unwrap();
        let dc_id = BodyId([2u8; 32]);
        let self_bank = SingleSelfBodies { id: dc_id, ref_id: dc_self_ref, view: dc_func.view() };

        let out = eliminate_self_tail_calls(dc_func.view(), dc_id, &self_bank, alloc).unwrap();
        assert_eq!(out.stats.tail_calls_eliminated, 1);
        verify(out.func.view()).unwrap();

        let calls_after = (0..out.func.view().len())
            .filter(|&i| out.func.view().op(i) == Op::Call)
            .count();
        assert_eq!(
            calls_after, 1,
            "expected ONLY the second (tail) self-call eliminated while keeping the first non-tail self-call"
        );

        // Build driver `run_dc(n: i64) -> i64` that initializes an 8-element u64 array on stack,
        // invokes `dc(arr, 0, n - 1)`, and returns a position-weighted checksum.
        let mut d = Builder::<_, Full>::new_in(64, alloc);
        let driver_sig = d.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        d.set_signature(driver_sig);
        let d_dc_sig = d.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[],
        );
        let d_dc_ref = d.reference(RefKind::Func, 1);
        let arr_slot = d.slot(64, 3, SlotKind::Named);
        let d_entry = d.create_block(BlockKind::Normal);
        d.begin(d_entry);
        let n = d.param(Ty::I64);
        let arr = d.slot_addr(arr_slot);
        for k in 0..8u64 {
            let v = d.iconst(Ty::I64, u128::from((k * 13 + 7) ^ 0x5a));
            d.store(Flags::NONE, v, arr, (k * 8) as i32, MemAttrs::aligned(3));
        }
        let zero = d.iconst(Ty::I64, 0);
        let one = d.iconst(Ty::I64, 1);
        let last = d.binary(Op::Sub, Flags::NONE, n, one);
        d.call(Flags::NONE, d_dc_ref, d_dc_sig, &[arr, zero, last]);
        let mut acc = d.iconst(Ty::I64, 0);
        for k in 0..8u64 {
            let elem = d.load(Ty::I64, Flags::NONE, arr, (k * 8) as i32, MemAttrs::aligned(3));
            let w = d.iconst(Ty::I64, u128::from(k + 1));
            let term = d.binary(Op::Mul, Flags::NONE, elem, w);
            acc = d.binary(Op::Add, Flags::NONE, acc, term);
        }
        d.ret(&[acc]);
        let driver_func = d.finish_checked().unwrap();

        let driver_id = BodyId([3u8; 32]);
        let bank_before = TwoBodyBank {
            driver_id,
            driver_to_dc: d_dc_ref,
            dc_id,
            dc_self_ref,
            dc_view: dc_func.view(),
        };
        let bank_after = TwoBodyBank {
            driver_id,
            driver_to_dc: d_dc_ref,
            dc_id,
            dc_self_ref,
            dc_view: out.func.view(),
        };

        for nv in [1u64, 2, 4, 6, 8] {
            let args = [Val::Int(u128::from(nv))];
            let before = eval::run_calls_in(driver_func.view(), driver_id, &args, 100_000, &bank_before, alloc).unwrap();
            let after = eval::run_calls_in(driver_func.view(), driver_id, &args, 100_000, &bank_after, alloc).unwrap();
            assert_eq!(before, after, "divide-and-conquer TCE mismatch for n={nv}");
        }
    }

    #[test]
    fn self_tce_skips_when_slot_addr_escapes_into_tail_call_argument() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let self_ref = b.reference(RefKind::Func, 0);
        let local_slot = b.slot(8, 3, SlotKind::Named);
        let [entry, done, recurse] = [(); 3].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let p = b.param(Ty::PTR);
        let n = b.param(Ty::I64);
        let sp = b.slot_addr(local_slot);
        b.store(Flags::NONE, n, sp, 0, MemAttrs::aligned(3));
        let zero = b.iconst(Ty::I64, 0);
        let is_zero = b.icmp(IntCond::Eq, n, zero);
        b.br(Flags::NONE, is_zero, (done, &[]), (recurse, &[]));

        b.begin(done);
        let loaded = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
        b.ret(&[loaded]);

        b.begin(recurse);
        let one = b.iconst(Ty::I64, 1);
        let next_n = b.binary(Op::Sub, Flags::NONE, n, one);
        // Passes local `SlotAddr` as an argument to the self-tail-call -> MUST NOT fire TCE!
        let res = b.call(Flags::NONE, self_ref, sig, &[sp, next_n]);
        b.ret(&[res]);

        let func = b.finish_checked().unwrap();
        let self_id = BodyId([4u8; 32]);
        let bank = SingleSelfBodies { id: self_id, ref_id: self_ref, view: func.view() };

        let out = eliminate_self_tail_calls(func.view(), self_id, &bank, alloc).unwrap();
        assert_eq!(
            out.stats.tail_calls_eliminated, 0,
            "TCE must NOT fire when a local StackSlot address escapes into a self-tail-call argument"
        );
        let call_count = (0..out.func.view().len())
            .filter(|&i| out.func.view().op(i) == Op::Call)
            .count();
        assert_eq!(call_count, 1);
    }

    #[test]
    fn lto_optimize_module_par_matches_sequential() {
        let shared = blaze_own::testing::heap().shared();
        let alloc = Alloc::from(shared);

        // Build a 4-body multi-level DAG:
        //   leaf(x)   = x + 7
        //   mid(x)    = leaf(x) * 3
        //   root_a(x) = mid(x) + leaf(x)
        //   root_b(x) = leaf(x) ^ 1
        let leaf_id = BodyId([11u8; 32]);
        let mid_id = BodyId([12u8; 32]);
        let root_a_id = BodyId([13u8; 32]);
        let root_b_id = BodyId([14u8; 32]);

        let build_unary_leaf = || {
            let mut b = Builder::<_, Full>::new_in(32, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let c7 = b.iconst(Ty::I64, 7);
            let sum = b.binary(Op::Add, Flags::NONE, x, c7);
            b.ret(&[sum]);
            b.finish_checked().unwrap()
        };

        let leaf_func = build_unary_leaf();

        let (mid_func, mid_to_leaf) = {
            let mut b = Builder::<_, Full>::new_in(32, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let leaf_ref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let r = b.call(Flags::NONE, leaf_ref, sig, &[x]);
            let c3 = b.iconst(Ty::I64, 3);
            let prod = b.binary(Op::Mul, Flags::NONE, r, c3);
            b.ret(&[prod]);
            (b.finish_checked().unwrap(), leaf_ref)
        };

        let (root_a_func, ra_to_mid, ra_to_leaf) = {
            let mut b = Builder::<_, Full>::new_in(32, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let mid_ref = b.reference(RefKind::Func, 0);
            let leaf_ref = b.reference(RefKind::Func, 1);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let m = b.call(Flags::NONE, mid_ref, sig, &[x]);
            let l = b.call(Flags::NONE, leaf_ref, sig, &[x]);
            let sum = b.binary(Op::Add, Flags::NONE, m, l);
            b.ret(&[sum]);
            (b.finish_checked().unwrap(), mid_ref, leaf_ref)
        };

        let (root_b_func, rb_to_leaf) = {
            let mut b = Builder::<_, Full>::new_in(32, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let leaf_ref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let l = b.call(Flags::NONE, leaf_ref, sig, &[x]);
            let c1 = b.iconst(Ty::I64, 1);
            let xored = b.binary(Op::Xor, Flags::NONE, l, c1);
            b.ret(&[xored]);
            (b.finish_checked().unwrap(), leaf_ref)
        };

        struct DagBodies<'a> {
            leaf_id: BodyId,
            mid_id: BodyId,
            root_a_id: BodyId,
            root_b_id: BodyId,
            mid_to_leaf: RefId,
            ra_to_mid: RefId,
            ra_to_leaf: RefId,
            rb_to_leaf: RefId,
            leaf_view: View<'a>,
            mid_view: View<'a>,
        }

        impl Bodies for DagBodies<'_> {
            fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
                if (from == self.mid_id && reference == self.mid_to_leaf)
                    || (from == self.root_a_id && reference == self.ra_to_leaf)
                    || (from == self.root_b_id && reference == self.rb_to_leaf)
                {
                    return Some((self.leaf_id, self.leaf_view));
                }
                if from == self.root_a_id && reference == self.ra_to_mid {
                    return Some((self.mid_id, self.mid_view));
                }
                None
            }

            fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
                self.callee(from, reference).map(|(id, _)| Target::Func(id))
            }
        }

        let bank = DagBodies {
            leaf_id,
            mid_id,
            root_a_id,
            root_b_id,
            mid_to_leaf,
            ra_to_mid,
            ra_to_leaf,
            rb_to_leaf,
            leaf_view: leaf_func.view(),
            mid_view: mid_func.view(),
        };

        let mut seq_mod = OwnVec::with_capacity_in(4, alloc);
        seq_mod.push(ModuleBody { id: root_a_id, func: root_a_func.view().to_func_in(alloc) });
        seq_mod.push(ModuleBody { id: root_b_id, func: root_b_func.view().to_func_in(alloc) });
        seq_mod.push(ModuleBody { id: mid_id, func: mid_func.view().to_func_in(alloc) });
        seq_mod.push(ModuleBody { id: leaf_id, func: leaf_func.view().to_func_in(alloc) });

        let mut par_mod = OwnVec::with_capacity_in(4, shared);
        par_mod.push(ModuleBody { id: root_a_id, func: root_a_func.view().to_func_in(shared) });
        par_mod.push(ModuleBody { id: root_b_id, func: root_b_func.view().to_func_in(shared) });
        par_mod.push(ModuleBody { id: mid_id, func: mid_func.view().to_func_in(shared) });
        par_mod.push(ModuleBody { id: leaf_id, func: leaf_func.view().to_func_in(shared) });

        let policy = InlinePolicy::default();
        let seq = lto_optimize_module(seq_mod, &bank, &NoWeights, policy, alloc).unwrap();
        let par = lto_optimize_module_par(par_mod, &bank, &NoWeights, policy, shared, &SequentialLtoRunner).unwrap();

        assert_eq!(par.total_inlined_bodies, seq.total_inlined_bodies);
        assert!(par.total_inlined_bodies >= 3, "expected transitive bottom-up inlining");
        assert_eq!(par.bodies.len(), seq.bodies.len());
        for (p, s) in par.bodies.iter().zip(seq.bodies.iter()) {
            assert_eq!(p.id, s.id);
            assert_eq!(p.summary.summary_hash, s.summary.summary_hash);
            assert_eq!(p.prev_summary.summary_hash, s.prev_summary.summary_hash);
            assert_eq!(p.read.as_slice(), s.read.as_slice());
            assert_eq!(p.imported_refs.as_slice(), s.imported_refs.as_slice());
            assert_eq!(p.func.view().ops, s.func.view().ops);
            assert_eq!(p.func.view().data, s.func.view().data);
            assert_eq!(p.func.view().extra, s.func.view().extra);
            verify(p.func.view()).unwrap();
        }
    }

    #[test]
    fn lto_optimize_module_par_matches_sequential_with_transitive_external_callback() {
        let shared = blaze_own::testing::heap().shared();
        let alloc = Alloc::from(shared);

        // Module contains `[A, B, C]` in that order (`A` at index 0, `B` at index 1, `C` at index 2).
        // `A(x)` calls external `E(x)` (not in module, provided by `Bodies::callee`), which calls
        // back into module body `B(x)`, which has a local stack-slot store/load simplified by
        // `simplify_body` AND calls module body `C(x)`.
        //
        // Without transitive external callback edges `A -> E -> B`, `A` would have no edge to `B`
        // and parallel wavefronts could run `A` before `B`'s pre-simplification/inlining finished.
        let a_id = BodyId([21u8; 32]);
        let b_id = BodyId([22u8; 32]);
        let c_id = BodyId([23u8; 32]);
        let ext_id = BodyId([24u8; 32]);

        let c_func = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let c5 = b.iconst(Ty::I64, 5);
            let y = b.binary(Op::Add, Flags::NONE, x, c5);
            b.ret(&[y]);
            b.finish_checked().unwrap()
        };

        let (b_func, b_to_c) = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let c_ref = b.reference(RefKind::Func, 0);
            let slot = b.slot(8, 3, SlotKind::Named);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            // Stack-slot store + reload transformed by `simplify_body` (SROA).
            let sp = b.slot_addr(slot);
            b.store(Flags::NONE, x, sp, 0, MemAttrs::aligned(3));
            let reloaded = b.load(Ty::I64, Flags::NONE, sp, 0, MemAttrs::aligned(3));
            let from_c = b.call(Flags::NONE, c_ref, sig, &[reloaded]);
            let c2 = b.iconst(Ty::I64, 2);
            let res = b.binary(Op::Mul, Flags::NONE, from_c, c2);
            b.ret(&[res]);
            (b.finish_checked().unwrap(), c_ref)
        };

        let (ext_func, ext_to_b) = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let b_ref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let r = b.call(Flags::NONE, b_ref, sig, &[x]);
            b.ret(&[r]);
            (b.finish_checked().unwrap(), b_ref)
        };

        let (a_func, a_to_ext) = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let ext_ref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let r = b.call(Flags::NONE, ext_ref, sig, &[x]);
            let c1 = b.iconst(Ty::I64, 1);
            let out = b.binary(Op::Add, Flags::NONE, r, c1);
            b.ret(&[out]);
            (b.finish_checked().unwrap(), ext_ref)
        };

        struct ExtCallbackBodies<'a> {
            a_id: BodyId,
            b_id: BodyId,
            c_id: BodyId,
            ext_id: BodyId,
            a_to_ext: RefId,
            ext_to_b: RefId,
            b_to_c: RefId,
            b_view: View<'a>,
            c_view: View<'a>,
            ext_view: View<'a>,
        }

        impl Bodies for ExtCallbackBodies<'_> {
            fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
                if from == self.a_id && reference == self.a_to_ext {
                    return Some((self.ext_id, self.ext_view));
                }
                if from == self.ext_id && reference == self.ext_to_b {
                    return Some((self.b_id, self.b_view));
                }
                if from == self.b_id && reference == self.b_to_c {
                    return Some((self.c_id, self.c_view));
                }
                None
            }

            fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
                self.callee(from, reference).map(|(id, _)| Target::Func(id))
            }
        }

        let bank = ExtCallbackBodies {
            a_id,
            b_id,
            c_id,
            ext_id,
            a_to_ext,
            ext_to_b,
            b_to_c,
            b_view: b_func.view(),
            c_view: c_func.view(),
            ext_view: ext_func.view(),
        };

        let mut seq_mod = OwnVec::with_capacity_in(3, alloc);
        seq_mod.push(ModuleBody { id: a_id, func: a_func.view().to_func_in(alloc) });
        seq_mod.push(ModuleBody { id: b_id, func: b_func.view().to_func_in(alloc) });
        seq_mod.push(ModuleBody { id: c_id, func: c_func.view().to_func_in(alloc) });

        let mut par_mod = OwnVec::with_capacity_in(3, shared);
        par_mod.push(ModuleBody { id: a_id, func: a_func.view().to_func_in(shared) });
        par_mod.push(ModuleBody { id: b_id, func: b_func.view().to_func_in(shared) });
        par_mod.push(ModuleBody { id: c_id, func: c_func.view().to_func_in(shared) });

        // Removing B's stack accesses moves its call to C. A profile indexed by
        // input instructions must never be queried with that new call offset.
        struct CheckedSites<'a> {
            b_id: BodyId,
            original_b: View<'a>,
        }
        impl SiteWeights for CheckedSites<'_> {
            fn weight(&self, caller: BodyId, site_inst: u32) -> u64 {
                if caller == self.b_id {
                    assert_eq!(self.original_b.op(to_idx(site_inst)), Op::Call);
                }
                1
            }
        }
        let sites = CheckedSites { b_id, original_b: b_func.view() };
        let policy = InlinePolicy::default();
        let seq = lto_optimize_module(seq_mod, &bank, &sites, policy, alloc).unwrap();
        let par = lto_optimize_module_par(par_mod, &bank, &sites, policy, shared, &SequentialLtoRunner).unwrap();

        assert_eq!(par.scc_count, seq.scc_count);
        assert_eq!(par.total_inlined_bodies, seq.total_inlined_bodies);
        assert_eq!(par.bodies.len(), seq.bodies.len());
        for (p, s) in par.bodies.iter().zip(seq.bodies.iter()) {
            assert_eq!(p.id, s.id);
            assert_eq!(p.summary.summary_hash, s.summary.summary_hash);
            assert_eq!(p.prev_summary.summary_hash, s.prev_summary.summary_hash);
            assert_eq!(p.read.as_slice(), s.read.as_slice());
            assert_eq!(p.imported_refs.as_slice(), s.imported_refs.as_slice());
            assert_eq!(p.func.view().ops, s.func.view().ops);
            assert_eq!(p.func.view().data, s.func.view().data);
            assert_eq!(p.func.view().extra, s.func.view().extra);
            verify(p.func.view()).unwrap();
        }
        // `A` should have inlined `E -> B -> C` completely, evaluating `(x + 5) * 2 + 1`.
        let a_par = &par.bodies[0].func;
        let eval_res = eval::run_in(a_par.view(), &[Val::Int(10)], 10_000, alloc).unwrap();
        assert_eq!(eval_res, Outcome::Returned(vals![Val::Int(31)]));
    }

    #[test]
    fn closed_world_cha_devirtualizes_single_impl_dyn_trait_vtable_and_inlines() {
        use crate::body::{Datum, DatumId, DatumReloc};

        let alloc = blaze_own::testing::heap().alloc();

        // Closed-world `&dyn Trait` / `using` capability program with 1 concrete impl:
        //   impl_a(self_ptr: PTR, x: I64) -> I64 { *self_ptr + x * 3 + 5 }
        //   dispatch(self_ptr: PTR, vt: PTR, x: I64) -> I64 { (load vt+24)(self_ptr, x) }
        //   root(x: I64) -> I64 { let state = 100; dispatch(&state, &VTABLE_A, x) }
        let root_id = BodyId([31u8; 32]);
        let dispatch_id = BodyId([32u8; 32]);
        let impl_a_id = BodyId([33u8; 32]);
        let vtable_a_id = DatumId([41u8; 32]);

        let impl_a_func = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let self_ptr = b.param(Ty::PTR);
            let x = b.param(Ty::I64);
            let st = b.load(Ty::I64, Flags::NONE, self_ptr, 0, MemAttrs::aligned(3));
            let c3 = b.iconst(Ty::I64, 3);
            let prod = b.binary(Op::Mul, Flags::NONE, x, c3);
            let c5 = b.iconst(Ty::I64, 5);
            let t = b.binary(Op::Add, Flags::NONE, prod, c5);
            let sum = b.binary(Op::Add, Flags::NONE, st, t);
            b.ret(&[sum]);
            b.finish_checked().unwrap()
        };

        let dispatch_func = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            let method_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let self_ptr = b.param(Ty::PTR);
            let vt = b.param(Ty::PTR);
            let x = b.param(Ty::I64);
            // Load method pointer from vtable slot offset 24 (past 3-word header).
            let fp = b.load(Ty::PTR, Flags::NONE, vt, 24, MemAttrs::aligned(3));
            let res = b.call_indirect(Flags::NONE, fp, method_sig, &[self_ptr, x]);
            b.ret(&[res]);
            b.finish_checked().unwrap()
        };

        let (root_func, root_to_dispatch, root_to_vt_a) = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            let disp_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let disp_ref = b.reference(RefKind::Func, 0);
            let vt_ref = b.reference(RefKind::Vtable, 0);
            let slot = b.slot(8, 3, SlotKind::Named);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let sp = b.slot_addr(slot);
            let c100 = b.iconst(Ty::I64, 100);
            b.store(Flags::NONE, c100, sp, 0, MemAttrs::aligned(3));
            let vt_ptr = b.data_addr(vt_ref);
            let res = b.call(Flags::NONE, disp_ref, disp_sig, &[sp, vt_ptr, x]);
            b.ret(&[res]);
            (b.finish_checked().unwrap(), disp_ref, vt_ref)
        };

        let vt_a_bytes = [0u8; 32];
        let vt_a_relocs = [DatumReloc { offset: 24, target: Target::Func(impl_a_id), addend: 0 }];

        struct SingleDynBank<'a> {
            root_id: BodyId,
            dispatch_id: BodyId,
            impl_a_id: BodyId,
            vtable_a_id: DatumId,
            root_to_dispatch: RefId,
            root_to_vt_a: RefId,
            dispatch_view: View<'a>,
            impl_a_view: View<'a>,
            vt_a_bytes: &'a [u8],
            vt_a_relocs: &'a [DatumReloc],
        }

        impl Bodies for SingleDynBank<'_> {
            fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
                if from == self.root_id && reference == self.root_to_dispatch {
                    return Some((self.dispatch_id, self.dispatch_view));
                }
                None
            }

            fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
                if from == self.root_id && reference == self.root_to_dispatch {
                    return Some(Target::Func(self.dispatch_id));
                }
                if from == self.root_id && reference == self.root_to_vt_a {
                    return Some(Target::Datum(self.vtable_a_id));
                }
                None
            }

            fn datum(&self, id: DatumId) -> Option<Datum<'_>> {
                (id == self.vtable_a_id).then_some(Datum {
                    bytes: self.vt_a_bytes,
                    align: 3,
                    relocs: self.vt_a_relocs,
                    writable: false,
                })
            }

            fn body(&self, id: BodyId) -> Option<View<'_>> {
                if id == self.dispatch_id {
                    Some(self.dispatch_view)
                } else if id == self.impl_a_id {
                    Some(self.impl_a_view)
                } else {
                    None
                }
            }
        }

        let bank = SingleDynBank {
            root_id,
            dispatch_id,
            impl_a_id,
            vtable_a_id,
            root_to_dispatch,
            root_to_vt_a,
            dispatch_view: dispatch_func.view(),
            impl_a_view: impl_a_func.view(),
            vt_a_bytes: &vt_a_bytes,
            vt_a_relocs: &vt_a_relocs,
        };

        let mut module = OwnVec::with_capacity_in(3, alloc);
        module.push(ModuleBody { id: root_id, func: root_func.view().to_func_in(alloc) });
        module.push(ModuleBody { id: dispatch_id, func: dispatch_func.view().to_func_in(alloc) });
        module.push(ModuleBody { id: impl_a_id, func: impl_a_func.view().to_func_in(alloc) });

        let lto = lto_optimize_module_opt(
            module,
            &bank,
            &NoWeights,
            &NoIndirectProfiles,
            InlinePolicy::default(),
            OptLtoOpts {
                auto_vectorize: false,
                scalar_unroll: false,
                superopt: None,
                ..OptLtoOpts::default()
            },
            alloc,
        )
        .expect("closed-world CHA lto_optimize_module_opt succeeds");

        let opt_root = &lto.bodies[0].func;
        let opt_dispatch = &lto.bodies[1].func;
        verify(opt_root.view()).unwrap();
        verify(opt_dispatch.view()).unwrap();

        let count_op = |v: View<'_>, op: Op| (0..v.len()).filter(|&i| v.op(i) == op).count();
        assert_eq!(
            count_op(opt_dispatch.view(), Op::CallIndirect),
            0,
            "closed-world CHA must unconditionally eliminate CallIndirect in dispatch"
        );
        assert_eq!(
            count_op(opt_dispatch.view(), Op::Call),
            0,
            "devirtualized single-impl dyn method must inline completely into dispatch"
        );
        assert_eq!(
            count_op(opt_dispatch.view(), Op::Br),
            0,
            "closed-world single-impl CHA must emit zero guard branches"
        );
        assert_eq!(count_op(opt_root.view(), Op::CallIndirect), 0);
        assert_eq!(count_op(opt_root.view(), Op::Call), 0);

        for x in [0u64, 1, 7, 42, 1000] {
            let args = [Val::Int(u128::from(x))];
            let before = eval::run_calls_in(root_func.view(), root_id, &args, 100_000, &bank, alloc).unwrap();
            let after = eval::run_calls_in(opt_root.view(), root_id, &args, 100_000, &bank, alloc).unwrap();
            assert_eq!(before, after, "closed-world CHA mismatch for x={x}");
            assert_eq!(after, Outcome::Returned(vals![Val::Int(u128::from(100 + x * 3 + 5))]));
        }
    }

    #[test]
    fn bpg1_pic_emits_guarded_vtable_direct_call_and_inlines_dominant_impl_a() {
        use crate::body::{Datum, DatumId, DatumReloc};
        use crate::inline::WithImported;

        let alloc = blaze_own::testing::heap().alloc();

        // Two-impl `&dyn Trait` / `using` program:
        //   impl_a(self_ptr: PTR, x: I64) -> I64 { *self_ptr + x * 3 + 5 }   (95% hot in BPG1!)
        //   impl_b(self_ptr: PTR, x: I64) -> I64 { *self_ptr + x * 7 + 11 }  (5% cold)
        //   dispatch(self_ptr: PTR, vt: PTR, x: I64) -> I64 { (load vt+24)(self_ptr, x) }
        //   harness(which: I64, x: I64) -> I64 { dispatch(&state, which == 0 ? &VT_A : &VT_B, x) }
        let harness_id = BodyId([51u8; 32]);
        let dispatch_id = BodyId([52u8; 32]);
        let impl_a_id = BodyId([53u8; 32]);
        let impl_b_id = BodyId([54u8; 32]);
        let vt_a_id = DatumId([61u8; 32]);
        let vt_b_id = DatumId([62u8; 32]);

        let build_impl = |mul_k: u64, add_k: u64| {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let self_ptr = b.param(Ty::PTR);
            let x = b.param(Ty::I64);
            let st = b.load(Ty::I64, Flags::NONE, self_ptr, 0, MemAttrs::aligned(3));
            let cm = b.iconst(Ty::I64, u128::from(mul_k));
            let prod = b.binary(Op::Mul, Flags::NONE, x, cm);
            let ca = b.iconst(Ty::I64, u128::from(add_k));
            let t = b.binary(Op::Add, Flags::NONE, prod, ca);
            let sum = b.binary(Op::Add, Flags::NONE, st, t);
            b.ret(&[sum]);
            b.finish_checked().unwrap()
        };

        let impl_a_func = build_impl(3, 5);
        let impl_b_func = build_impl(7, 11);

        // Mark `dispatch` `#[inline(never)]` so we can inspect its emitted PIC directly as well
        // as run `harness` across both vtables!
        let dispatch_func = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            let method_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            b.set_attrs(crate::func::FnAttrs::default().with_inline(crate::func::Inline::Never));
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let self_ptr = b.param(Ty::PTR);
            let vt = b.param(Ty::PTR);
            let x = b.param(Ty::I64);
            let fp = b.load(Ty::PTR, Flags::NONE, vt, 24, MemAttrs::aligned(3));
            let res = b.call_indirect(Flags::NONE, fp, method_sig, &[self_ptr, x]);
            b.ret(&[res]);
            b.finish_checked().unwrap()
        };

        let dispatch_call_inst = (0..dispatch_func.view().len())
            .find(|&i| dispatch_func.view().op(i) == Op::CallIndirect)
            .unwrap() as u32;

        let (harness_func, h_to_disp, h_to_vt_a, h_to_vt_b) = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            let disp_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let disp_ref = b.reference(RefKind::Func, 0);
            let vt_a_ref = b.reference(RefKind::Vtable, 0);
            let vt_b_ref = b.reference(RefKind::Vtable, 1);
            let slot = b.slot(8, 3, SlotKind::Named);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let which = b.param(Ty::I64);
            let x = b.param(Ty::I64);
            let sp = b.slot_addr(slot);
            let c100 = b.iconst(Ty::I64, 100);
            b.store(Flags::NONE, c100, sp, 0, MemAttrs::aligned(3));
            let zero = b.iconst(Ty::I64, 0);
            let use_a = b.icmp(IntCond::Eq, which, zero);
            let va = b.data_addr(vt_a_ref);
            let vb = b.data_addr(vt_b_ref);
            let vt = b.select(Flags::NONE, use_a, va, vb);
            let res = b.call(Flags::NONE, disp_ref, disp_sig, &[sp, vt, x]);
            b.ret(&[res]);
            (b.finish_checked().unwrap(), disp_ref, vt_a_ref, vt_b_ref)
        };

        let vt_bytes = [0u8; 32];
        let vt_a_relocs = [DatumReloc { offset: 24, target: Target::Func(impl_a_id), addend: 0 }];
        let vt_b_relocs = [DatumReloc { offset: 24, target: Target::Func(impl_b_id), addend: 0 }];

        struct TwoDynBank<'a> {
            harness_id: BodyId,
            dispatch_id: BodyId,
            impl_a_id: BodyId,
            impl_b_id: BodyId,
            vt_a_id: DatumId,
            vt_b_id: DatumId,
            h_to_disp: RefId,
            h_to_vt_a: RefId,
            h_to_vt_b: RefId,
            dispatch_view: View<'a>,
            impl_a_view: View<'a>,
            impl_b_view: View<'a>,
            vt_bytes: &'a [u8],
            vt_a_relocs: &'a [DatumReloc],
            vt_b_relocs: &'a [DatumReloc],
        }

        impl Bodies for TwoDynBank<'_> {
            fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
                if from == self.harness_id && reference == self.h_to_disp {
                    return Some((self.dispatch_id, self.dispatch_view));
                }
                None
            }

            fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
                if from == self.harness_id && reference == self.h_to_disp {
                    return Some(Target::Func(self.dispatch_id));
                }
                if from == self.harness_id && reference == self.h_to_vt_a {
                    return Some(Target::Datum(self.vt_a_id));
                }
                if from == self.harness_id && reference == self.h_to_vt_b {
                    return Some(Target::Datum(self.vt_b_id));
                }
                None
            }

            fn datum(&self, id: DatumId) -> Option<Datum<'_>> {
                if id == self.vt_a_id {
                    Some(Datum { bytes: self.vt_bytes, align: 3, relocs: self.vt_a_relocs, writable: false })
                } else if id == self.vt_b_id {
                    Some(Datum { bytes: self.vt_bytes, align: 3, relocs: self.vt_b_relocs, writable: false })
                } else {
                    None
                }
            }

            fn body(&self, id: BodyId) -> Option<View<'_>> {
                if id == self.dispatch_id {
                    Some(self.dispatch_view)
                } else if id == self.impl_a_id {
                    Some(self.impl_a_view)
                } else if id == self.impl_b_id {
                    Some(self.impl_b_view)
                } else {
                    None
                }
            }
        }

        let bank = TwoDynBank {
            harness_id,
            dispatch_id,
            impl_a_id,
            impl_b_id,
            vt_a_id,
            vt_b_id,
            h_to_disp,
            h_to_vt_a,
            h_to_vt_b,
            dispatch_view: dispatch_func.view(),
            impl_a_view: impl_a_func.view(),
            impl_b_view: impl_b_func.view(),
            vt_bytes: &vt_bytes,
            vt_a_relocs: &vt_a_relocs,
            vt_b_relocs: &vt_b_relocs,
        };

        // Round-trip `BPG1` v2 profile reporting 95% hits on `impl_a` and 5% on `impl_b`.
        let pgo_raw = PgoSiteTable::new_with_indirect_in(
            &[],
            &[],
            &[IndirectSiteEntry::bimorphic(dispatch_id, dispatch_call_inst, impl_a_id, 95, impl_b_id, 5, 100)],
            1,
            alloc,
        );
        let bpg1_bytes = pgo_raw.encode(alloc);
        let pgo = PgoSiteTable::decode(&bpg1_bytes, alloc).expect("BPG1 v2 decode");

        let mut module = OwnVec::with_capacity_in(4, alloc);
        module.push(ModuleBody { id: harness_id, func: harness_func.view().to_func_in(alloc) });
        module.push(ModuleBody { id: dispatch_id, func: dispatch_func.view().to_func_in(alloc) });
        module.push(ModuleBody { id: impl_a_id, func: impl_a_func.view().to_func_in(alloc) });
        module.push(ModuleBody { id: impl_b_id, func: impl_b_func.view().to_func_in(alloc) });

        let lto = lto_optimize_module_opt(
            module,
            &bank,
            &pgo,
            &pgo,
            InlinePolicy::default(),
            OptLtoOpts {
                split_fastpaths: false,
                auto_vectorize: false,
                scalar_unroll: false,
                superopt: None,
                ..OptLtoOpts::default()
            },
            alloc,
        )
        .expect("BPG1 PIC lto_optimize_module_opt succeeds");

        let opt_dispatch = &lto.bodies[1];
        let dv = opt_dispatch.func.view();
        verify(dv).unwrap();

        // Must emit a vtable guard (`Op::DataAddr` against `VTABLE_A`), inline `impl_a` directly
        // on the hot path (0 remaining `Op::Call`!), and keep a cold `Op::CallIndirect [COLD]`
        // fallback for `impl_b` (no second hot guard because `impl_a` is >= 90% dominant).
        let has_vtable_guard = (0..dv.len()).any(|i| {
            dv.op(i) == Op::DataAddr
                && dv.refs.get(RefId(dv.data[i]).index()).is_some_and(|r| RefKind::from_word(r.kind) == Some(RefKind::Vtable))
        });
        assert!(has_vtable_guard, "expected BPG1 PIC to guard against EXPECTED_VTABLE via Op::DataAddr");
        let direct_calls_left = (0..dv.len()).filter(|&i| dv.op(i) == Op::Call).count();
        assert_eq!(direct_calls_left, 0, "guarded direct Call to dominant impl_a must be inlined completely");
        let cold_indirects = (0..dv.len())
            .filter(|&i| dv.op(i) == Op::CallIndirect && Flags(dv.flags[i]).contains(Flags::COLD))
            .count();
        assert_eq!(cold_indirects, 1, "expected 1 cold CallIndirect fallback for non-dominant impl_b");

        // Evaluate `harness` through optimized `dispatch` for BOTH impl_a (fast path) and impl_b (cold path)!
        let opt_bank = TwoDynBank {
            dispatch_view: opt_dispatch.func.view(),
            ..bank
        };
        let adapted = WithImported {
            root: dispatch_id,
            imported: &opt_dispatch.imported_refs,
            inner: &opt_bank,
        };
        for &(which, x, expected) in &[
            (0u64, 10u64, 100u64 + 10 * 3 + 5),
            (1u64, 10u64, 100u64 + 10 * 7 + 11),
            (0u64, 0u64, 105u64),
            (1u64, 25u64, 100u64 + 25 * 7 + 11),
        ] {
            let args = [Val::Int(u128::from(which)), Val::Int(u128::from(x))];
            let before = eval::run_calls_in(harness_func.view(), harness_id, &args, 100_000, &bank, alloc).unwrap();
            let after = eval::run_calls_in(harness_func.view(), harness_id, &args, 100_000, &adapted, alloc).unwrap();
            assert_eq!(before, after, "BPG1 PIC eval mismatch for which={which}, x={x}");
            assert_eq!(after, Outcome::Returned(vals![Val::Int(u128::from(expected))]));
        }
    }

    #[test]
    fn dag_ready_heap_and_run_dag_sequential_respect_priority_and_detect_cycles() {
        let shared = blaze_own::testing::heap().shared();
        let mut heap = DagReadyHeap::with_capacity_in(8, shared);
        heap.push(10, 3);
        heap.push(50, 1);
        heap.push(50, 0);
        heap.push(25, 2);
        assert_eq!(heap.pop(), Some((50, 0)));
        assert_eq!(heap.pop(), Some((50, 1)));
        assert_eq!(heap.pop(), Some((25, 2)));
        assert_eq!(heap.pop(), Some((10, 3)));
        assert_eq!(heap.pop(), None);

        // Diamond DAG: 0 -> {1, 2} -> 3; priority(2) > priority(1) so 2 runs before 1.
        let deps_count = [0u32, 1, 1, 2];
        let dependents_offsets = [0u32, 2, 3, 4, 4];
        let dependents = [1u32, 2, 3, 3];
        let priorities = [100u64, 20, 80, 10];
        let order = [
            core::sync::atomic::AtomicUsize::new(usize::MAX),
            core::sync::atomic::AtomicUsize::new(usize::MAX),
            core::sync::atomic::AtomicUsize::new(usize::MAX),
            core::sync::atomic::AtomicUsize::new(usize::MAX),
        ];
        let pos = core::sync::atomic::AtomicUsize::new(0);
        let out = run_dag_sequential(
            4,
            &deps_count,
            &dependents_offsets,
            &dependents,
            &priorities,
            shared,
            |u, completed, _scratch| {
                let p = pos.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
                order[p].store(u, core::sync::atomic::Ordering::Relaxed);
                if u == 1 || u == 2 {
                    assert_eq!(completed.get(0), Some(&10usize));
                }
                if u == 3 {
                    assert_eq!(completed.get(1), Some(&20usize));
                    assert_eq!(completed.get(2), Some(&30usize));
                }
                (u + 1) * 10
            },
        )
        .expect("acyclic DAG succeeds");
        let got_order: [usize; 4] = order.map(|a| a.load(core::sync::atomic::Ordering::Relaxed));
        assert_eq!(got_order, [0, 2, 1, 3]);
        assert_eq!(out.as_slice(), &[10, 20, 30, 40]);

        // Cycle control: 0 <-> 1 must fail with Refused, never hang.
        let cyc_deps = [1u32, 1];
        let cyc_off = [0u32, 1, 2];
        let cyc_dep = [1u32, 0];
        let cyc_prio = [1u64, 1];
        let err = run_dag_sequential(
            2,
            &cyc_deps,
            &cyc_off,
            &cyc_dep,
            &cyc_prio,
            shared,
            |u, _, _| u,
        );
        assert!(err.is_err(), "cyclic DAG must fail with SimplifyError::Refused");
    }

    #[test]
    fn lto_optimize_module_par_matches_sequential_on_skewed_dag_and_multi_node_scc() {
        let shared = blaze_own::testing::heap().shared();
        let alloc = Alloc::from(shared);

        // Construct a module with:
        // - leaf `L` (node 0): x + 3
        // - 8-node mutually-recursive SCC `R0..R7` (nodes 1..=8): each `Ri` calls `L` and `R_{(i+1)%8}`
        // - root `M` (node 9): calls `R0` and `R4`
        // Verify:
        // 1. `lto_optimize_module_par` produces bit-for-bit identical output to `lto_optimize_module`.
        // 2. Inside `par_dag`, all 8 members of the multi-node SCC are unlocked simultaneously
        //    (maximum ready frontier >= 8) rather than serialized inside 1 SCC task!
        const RING_N: usize = 8;
        const TOTAL_N: usize = 1 + RING_N + 1;
        let mut ids = std::vec::Vec::with_capacity(TOTAL_N);
        for i in 0..TOTAL_N {
            let mut bytes = [0u8; 32];
            bytes[0] = u8::try_from(i + 1).expect("id byte");
            ids.push(BodyId(bytes));
        }

        let mut funcs: std::vec::Vec<Func<SharedAlloc<'static>>> = std::vec::Vec::with_capacity(TOTAL_N);
        // Node 0: leaf(x) = x + 3
        {
            let mut b = Builder::<_, Full>::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let c3 = b.iconst(Ty::I64, 3);
            let s = b.binary(Op::Add, Flags::NONE, x, c3);
            b.ret(&[s]);
            funcs.push(b.finish_checked().unwrap());
        }
        // Nodes 1..=8: mutually recursive ring, each calling leaf (ref 0) and next ring peer (ref 1)
        for i in 0..RING_N {
            let mut b = Builder::<_, Full>::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let leaf_ref = b.reference(RefKind::Func, 0);
            let next_ref = b.reference(RefKind::Func, 1);
            let entry = b.create_block(BlockKind::Normal);
            let recurse = b.create_block(BlockKind::Normal);
            let done = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let zero = b.iconst(Ty::I64, 0);
            let is_pos = b.icmp(IntCond::Sgt, x, zero);
            b.br(Flags::NONE, is_pos, (recurse, &[]), (done, &[]));
            b.begin(recurse);
            let c1 = b.iconst(Ty::I64, 1);
            let xm1 = b.binary(Op::Sub, Flags::NONE, x, c1);
            let from_leaf = b.call(Flags::NONE, leaf_ref, sig, &[xm1]);
            let from_peer = b.call(Flags::NONE, next_ref, sig, &[xm1]);
            let add_k = b.iconst(Ty::I64, u128::try_from(i + 1).expect("k"));
            let sum = b.binary(Op::Add, Flags::NONE, from_leaf, from_peer);
            let out = b.binary(Op::Add, Flags::NONE, sum, add_k);
            b.ret(&[out]);
            b.begin(done);
            b.ret(&[x]);
            funcs.push(b.finish_checked().unwrap());
        }
        // Node 9: root calling R0 (ref 0) and R4 (ref 1)
        {
            let mut b = Builder::<_, Full>::new_in(64, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let r0_ref = b.reference(RefKind::Func, 0);
            let r4_ref = b.reference(RefKind::Func, 1);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let a = b.call(Flags::NONE, r0_ref, sig, &[x]);
            let c = b.call(Flags::NONE, r4_ref, sig, &[x]);
            let sum = b.binary(Op::Add, Flags::NONE, a, c);
            b.ret(&[sum]);
            funcs.push(b.finish_checked().unwrap());
        }

        struct RingBank<'a> {
            ids: &'a [BodyId],
            funcs: &'a [Func<SharedAlloc<'static>>],
        }
        impl Bodies for RingBank<'_> {
            fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
                let idx = self.ids.iter().position(|&id| id == from)?;
                let target_idx = if idx >= 1 && idx <= RING_N {
                    if reference == RefId(0) {
                        0
                    } else if reference == RefId(1) {
                        1 + (idx % RING_N)
                    } else {
                        return None;
                    }
                } else if idx == TOTAL_N - 1 {
                    if reference == RefId(0) {
                        1
                    } else if reference == RefId(1) {
                        5
                    } else {
                        return None;
                    }
                } else {
                    return None;
                };
                Some((self.ids[target_idx], self.funcs[target_idx].view()))
            }

            fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
                self.callee(from, reference).map(|(id, _)| Target::Func(id))
            }
        }

        let bank = RingBank { ids: &ids, funcs: &funcs };

        struct FrontierProbeRunner {
            max_ready_frontier: core::sync::atomic::AtomicUsize,
        }
        impl LtoRunner for FrontierProbeRunner {
            fn par_map<T: Send, F>(
                &self,
                count: usize,
                out_alloc: SharedAlloc<'static>,
                f: F,
            ) -> Result<OwnVec<T, SharedAlloc<'static>>, SimplifyError>
            where
                F: Fn(usize, Alloc<'_>) -> T + Sync,
            {
                SequentialLtoRunner.par_map(count, out_alloc, f)
            }

            fn par_dag<T: Send + Sync, F>(
                &self,
                node_count: usize,
                deps_count: &[u32],
                dependents_offsets: &[u32],
                dependents: &[u32],
                priorities: &[u64],
                out_alloc: SharedAlloc<'static>,
                f: F,
            ) -> Result<OwnVec<T, SharedAlloc<'static>>, SimplifyError>
            where
                F: Fn(usize, &dyn DagOutputs<T>, Alloc<'_>) -> T + Sync,
            {
                let mut remaining = OwnVec::with_capacity_in(node_count, out_alloc);
                remaining.extend_from_slice(deps_count);
                let mut ready = DagReadyHeap::with_capacity_in(node_count, out_alloc);
                for (u, &deg) in deps_count.iter().enumerate() {
                    if deg == 0 {
                        ready.push(priorities[u], u32_of(u));
                    }
                }
                let mut slots = OwnVec::with_capacity_in(node_count, out_alloc);
                for _ in 0..node_count {
                    slots.push(None);
                }
                let scratch = out_alloc.local();
                while let Some((_, u_u32)) = ready.pop() {
                    self.max_ready_frontier
                        .fetch_max(ready.len() + 1, core::sync::atomic::Ordering::Relaxed);
                    let u = to_idx(u_u32);
                    let val = {
                        let view = SequentialDagOutputs { slots: slots.as_slice() };
                        f(u, &view, scratch)
                    };
                    slots[u] = Some(val);
                    let s = to_idx(dependents_offsets[u]);
                    let e = to_idx(dependents_offsets[u + 1]);
                    for &v_u32 in &dependents[s..e] {
                        let v = to_idx(v_u32);
                        remaining[v] -= 1;
                        if remaining[v] == 0 {
                            ready.push(priorities[v], v_u32);
                        }
                    }
                }
                let mut out = OwnVec::with_capacity_in(node_count, out_alloc);
                for slot in slots {
                    out.push(slot.unwrap());
                }
                Ok(out)
            }
        }

        let mut seq_mod = OwnVec::with_capacity_in(TOTAL_N, alloc);
        let mut par_mod = OwnVec::with_capacity_in(TOTAL_N, shared);
        for i in 0..TOTAL_N {
            seq_mod.push(ModuleBody { id: ids[i], func: funcs[i].view().to_func_in(alloc) });
            par_mod.push(ModuleBody { id: ids[i], func: funcs[i].view().to_func_in(shared) });
        }

        let policy = InlinePolicy::default();
        let probe = FrontierProbeRunner { max_ready_frontier: core::sync::atomic::AtomicUsize::new(0) };
        let seq = lto_optimize_module(seq_mod, &bank, &NoWeights, policy, alloc).unwrap();
        let par = lto_optimize_module_par(par_mod, &bank, &NoWeights, policy, shared, &probe).unwrap();

        assert_eq!(par.scc_count, 3, "leaf + 8-node recursive ring + root = 3 SCCs");
        assert_eq!(par.scc_count, seq.scc_count);
        assert_eq!(par.total_inlined_bodies, seq.total_inlined_bodies);
        assert!(
            probe.max_ready_frontier.load(core::sync::atomic::Ordering::Relaxed) >= RING_N,
            "all {RING_N} members of multi-node recursive SCC must unlock simultaneously in par_dag (got max frontier {})",
            probe.max_ready_frontier.load(core::sync::atomic::Ordering::Relaxed)
        );
        for (p, s) in par.bodies.iter().zip(seq.bodies.iter()) {
            assert_eq!(p.id, s.id);
            assert_eq!(p.summary.summary_hash, s.summary.summary_hash);
            assert_eq!(p.read.as_slice(), s.read.as_slice());
            assert_eq!(p.imported_refs.as_slice(), s.imported_refs.as_slice());
            assert_eq!(p.func.view().ops, s.func.view().ops);
            assert_eq!(p.func.view().data, s.func.view().data);
            assert_eq!(p.func.view().extra, s.func.view().extra);
            verify(p.func.view()).unwrap();
        }
    }

    #[test]
    fn lto_unchanged_and_leaf_bodies_skip_redundant_simplify_rounds() {
        let shared = blaze_own::testing::heap().shared();
        let alloc = Alloc::from(shared);

        // Build 32 module bodies:
        // - 0..24: tiny leaf bodies (no calls/invokes -> Phase 2 skips inline, TCE, both simplify
        //   rounds, and summary recomputation).
        // - 24..28: callers of an external opaque function (Phase 2 runs inline_guided -> 0 spliced
        //   -> unchanged -> skips both post-inline & post-TCE simplify_body rounds!).
        // - 28..32: callers of leaf 0 (inlineable -> Phase 2 splices -> runs post-inline
        //   simplify_body, skips post-TCE simplify_body).
        const LEAVES: usize = 24;
        const UNCHANGED_CALLERS: usize = 4;
        const INLINED_CALLERS: usize = 4;
        const TOTAL: usize = LEAVES + UNCHANGED_CALLERS + INLINED_CALLERS;

        let mut ids: OwnVec<BodyId, SharedAlloc<'static>> = OwnVec::with_capacity_in(TOTAL, shared);
        let mut funcs: OwnVec<Func<SharedAlloc<'static>>, SharedAlloc<'static>> =
            OwnVec::with_capacity_in(TOTAL, shared);
        for i in 0..TOTAL {
            let mut b = [0u8; 32];
            b[0] = 0xD0;
            b[1] = u8::try_from(i).unwrap();
            ids.push(BodyId(b));
        }

        for i in 0..LEAVES {
            let mut b = Builder::<_, Full>::new_in(32, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let x = b.param(Ty::I64);
            let k = b.iconst(Ty::I64, u128::try_from(i + 1).unwrap());
            let y = b.binary(Op::Add, Flags::NONE, x, k);
            b.ret(&[y]);
            funcs.push(b.finish_checked().unwrap());
        }
        for _ in 0..UNCHANGED_CALLERS {
            let mut b = Builder::<_, Full>::new_in(32, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let ext_ref = b.reference(RefKind::Func, 0);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let x = b.param(Ty::I64);
            let r = b.call(Flags::NONE, ext_ref, sig, &[x]);
            b.ret(&[r]);
            funcs.push(b.finish_checked().unwrap());
        }
        for _ in 0..INLINED_CALLERS {
            let mut b = Builder::<_, Full>::new_in(32, shared);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let leaf_ref = b.reference(RefKind::Func, 0);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let x = b.param(Ty::I64);
            let r = b.call(Flags::NONE, leaf_ref, sig, &[x]);
            b.ret(&[r]);
            funcs.push(b.finish_checked().unwrap());
        }

        struct MixedBank<'a> {
            ids: &'a [BodyId],
            funcs: &'a [Func<SharedAlloc<'static>>],
        }
        impl Bodies for MixedBank<'_> {
            fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
                let idx = self.ids.iter().position(|&id| id == from)?;
                if idx >= LEAVES + UNCHANGED_CALLERS && reference == RefId(0) {
                    return Some((self.ids[0], self.funcs[0].view()));
                }
                None
            }

            fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
                self.callee(from, reference).map(|(id, _)| Target::Func(id))
            }
        }
        let bank = MixedBank { ids: &ids, funcs: &funcs };

        let mut seq_mod = OwnVec::with_capacity_in(TOTAL, alloc);
        let mut par_mod = OwnVec::with_capacity_in(TOTAL, shared);
        for i in 0..TOTAL {
            seq_mod.push(ModuleBody { id: ids[i], func: funcs[i].view().to_func_in(alloc) });
            par_mod.push(ModuleBody { id: ids[i], func: funcs[i].view().to_func_in(shared) });
        }

        let policy = InlinePolicy::default();
        let seq = lto_optimize_module(seq_mod, &bank, &NoWeights, policy, alloc).unwrap();
        let par = lto_optimize_module_par_with_watch(
            par_mod,
            &bank,
            &NoWeights,
            policy,
            shared,
            &SequentialLtoRunner,
            &NoopLtoNodeWatch,
        )
        .unwrap();

        // Bit-identical sequential vs parallel output AND telemetry!
        assert_eq!(par.scc_count, seq.scc_count);
        assert_eq!(par.total_inlined_bodies, seq.total_inlined_bodies);
        assert_eq!(par.total_inlined_bodies, INLINED_CALLERS);
        assert!(
            par.simplify_stats == seq.simplify_stats,
            "parallel vs sequential simplify_stats mismatch: runs {} vs {}, skipped_rounds {} vs {}, subpasses {} vs {}, leaf_skips {} vs {}",
            par.simplify_stats.simplify_body_runs,
            seq.simplify_stats.simplify_body_runs,
            par.simplify_stats.simplify_rounds_skipped_unchanged,
            seq.simplify_stats.simplify_rounds_skipped_unchanged,
            par.simplify_stats.simplify_subpasses_skipped,
            seq.simplify_stats.simplify_subpasses_skipped,
            par.simplify_stats.phase2_leaf_fast_skips,
            seq.simplify_stats.phase2_leaf_fast_skips,
        );

        // Rule 23 causal assertions:
        assert_eq!(
            par.simplify_stats.phase2_leaf_fast_skips, LEAVES,
            "all {LEAVES} leaf bodies must take Phase-2 leaf fast-skip"
        );
        assert_eq!(
            par.simplify_stats.simplify_body_runs,
            TOTAL + INLINED_CALLERS,
            "only Phase 1 ({TOTAL}) + actually-inlined callers ({INLINED_CALLERS}) should run simplify_body"
        );
        assert_eq!(
            par.simplify_stats.simplify_rounds_skipped_unchanged,
            LEAVES * 2 + UNCHANGED_CALLERS * 2 + INLINED_CALLERS,
            "unchanged Phase-2 post-inline and post-TCE rounds must be skipped"
        );
        assert!(
            par.simplify_stats.simplify_subpasses_skipped >= TOTAL * 4,
            "1-block slot-free bodies must skip bulk-memop, SROA, thread_jumps, 2nd prop, and coalesce_cfg (got {})",
            par.simplify_stats.simplify_subpasses_skipped
        );

        for (p, s) in par.bodies.iter().zip(seq.bodies.iter()) {
            assert_eq!(p.id, s.id);
            assert_eq!(p.summary.summary_hash, s.summary.summary_hash);
            assert_eq!(p.func.view().ops, s.func.view().ops);
            assert_eq!(p.func.view().data, s.func.view().data);
            assert_eq!(p.func.view().extra, s.func.view().extra);
            verify(p.func.view()).unwrap();
        }
    }

    #[test]
    fn reg_pressure_aware_inlining_boosts_with_headroom_and_throttles_near_spill() {
        let alloc = blaze_own::testing::heap().alloc();

        // 30-instruction pure non-folding leaf `work(x: i64) -> i64`.
        let work_func = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let c1 = b.iconst(Ty::I64, 1);
            let mut a = x;
            let mut bv = b.binary(Op::Add, Flags::NONE, x, c1);
            for _ in 0..13 {
                let na = b.binary(Op::Xor, Flags::NONE, a, bv);
                let nb = b.binary(Op::Add, Flags::NONE, bv, na);
                a = na;
                bv = nb;
            }
            b.ret(&[bv]);
            b.finish_checked().unwrap()
        };
        assert!(work_func.view().len() >= 28 && work_func.view().len() <= 36);

        // Low-pressure loop caller: only ~4 live GPRs across `call work(acc)` -> ample headroom!
        let (low_func, low_to_work) = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let w_ref = b.reference(RefKind::Func, 0);
            let [entry, hdr, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let n = b.param(Ty::I64);
            let zero = b.iconst(Ty::I64, 0);
            b.jump((hdr, &[zero, zero]));
            b.begin(hdr);
            let i = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let cond = b.icmp(IntCond::Slt, i, n);
            b.br(Flags::NONE, cond, (body, &[]), (exit, &[]));
            b.begin(body);
            let w = b.call(Flags::NONE, w_ref, sig, &[acc]);
            let one = b.iconst(Ty::I64, 1);
            let ni = b.binary(Op::Add, Flags::NONE, i, one);
            let nacc = b.binary(Op::Add, Flags::NONE, acc, w);
            b.jump((hdr, &[ni, nacc]));
            b.begin(exit);
            b.ret(&[acc]);
            (b.finish_checked().unwrap(), w_ref)
        };

        // High-pressure loop caller: 20 live GPR parameters carried across `call work(acc)` ->
        // exceeds `RegBudget::AARCH64.gprs == 18`, triggering `estimated_gpr_spills > 0`!
        let (high_func, high_to_work) = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let params_sig = [Param::of(Ty::I64); 21];
            let sig = b.sig(Conv::C, Variadic::No, &params_sig, &[Param::of(Ty::I64)]);
            let work_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let w_ref = b.reference(RefKind::Func, 0);
            let [entry, hdr, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let n = b.param(Ty::I64);
            let mut live = [n; 20];
            for slot in &mut live {
                *slot = b.param(Ty::I64);
            }
            let zero = b.iconst(Ty::I64, 0);
            b.jump((hdr, &[zero, zero]));
            b.begin(hdr);
            let i = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let cond = b.icmp(IntCond::Slt, i, n);
            b.br(Flags::NONE, cond, (body, &[]), (exit, &[]));
            b.begin(body);
            let w = b.call(Flags::NONE, w_ref, work_sig, &[acc]);
            let one = b.iconst(Ty::I64, 1);
            let ni = b.binary(Op::Add, Flags::NONE, i, one);
            let nacc = b.binary(Op::Add, Flags::NONE, acc, w);
            b.jump((hdr, &[ni, nacc]));
            b.begin(exit);
            let mut sum = acc;
            for p in live {
                sum = b.binary(Op::Add, Flags::NONE, sum, p);
            }
            b.ret(&[sum]);
            (b.finish_checked().unwrap(), w_ref)
        };

        let work_id = BodyId([0x41; 32]);
        let low_id = BodyId([0x42; 32]);
        let high_id = BodyId([0x43; 32]);

        let base_policy = InlinePolicy {
            cost_threshold: 16,
            max_callee_insts: 48,
            hot_multiplier: 1,
            max_growth: 128,
            ..InlinePolicy::default()
        };

        let low_plan =
            plan_reg_pressure_inline(low_func.view(), low_id, &NoWeights, base_policy, RegBudget::AARCH64, alloc);
        let high_plan =
            plan_reg_pressure_inline(high_func.view(), high_id, &NoWeights, base_policy, RegBudget::AARCH64, alloc);

        assert!(low_plan.boosted && !low_plan.throttled, "low-pressure loop must boost headroom: {low_plan:?}");
        assert!(low_plan.gpr_headroom >= 6);
        assert!(low_plan.effective_policy.cost_threshold > base_policy.cost_threshold);

        assert!(high_plan.throttled && !high_plan.boosted, "spilling loop must throttle: {high_plan:?}");
        assert!(high_plan.reg_plan.estimated_gpr_spills > 0);
        assert!(high_plan.effective_policy.max_callee_insts <= 12);

        struct RegBank<'a> {
            work_id: BodyId,
            low_id: BodyId,
            high_id: BodyId,
            low_to_work: RefId,
            high_to_work: RefId,
            work_view: View<'a>,
        }
        impl Bodies for RegBank<'_> {
            fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
                if (from == self.low_id && reference == self.low_to_work)
                    || (from == self.high_id && reference == self.high_to_work)
                {
                    return Some((self.work_id, self.work_view));
                }
                None
            }
            fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
                self.callee(from, reference).map(|(id, _)| Target::Func(id))
            }
        }
        let bank = RegBank {
            work_id,
            low_id,
            high_id,
            low_to_work,
            high_to_work,
            work_view: work_func.view(),
        };

        let mut module = OwnVec::with_capacity_in(3, alloc);
        module.push(ModuleBody { id: low_id, func: low_func.view().to_func_in(alloc) });
        module.push(ModuleBody { id: high_id, func: high_func.view().to_func_in(alloc) });
        module.push(ModuleBody { id: work_id, func: work_func.view().to_func_in(alloc) });

        let lto = lto_optimize_module_with_budget(
            module,
            &bank,
            &NoWeights,
            base_policy,
            RegBudget::AARCH64,
            alloc,
        )
        .unwrap();

        let opt_low = &lto.bodies[0];
        let opt_high = &lto.bodies[1];
        verify(opt_low.func.view()).unwrap();
        verify(opt_high.func.view()).unwrap();

        assert!(
            opt_low.read.contains(&work_id),
            "ample-headroom loop caller must inline 30-inst callee"
        );
        assert_eq!(
            (0..opt_low.func.view().len()).filter(|&i| opt_low.func.view().op(i) == Op::Call).count(),
            0,
            "inlined low-pressure loop must have zero remaining calls"
        );
        assert!(
            opt_high.read.is_empty(),
            "spilling loop caller must throttle inlining of 30-inst callee"
        );
        assert_eq!(
            (0..opt_high.func.view().len()).filter(|&i| opt_high.func.view().op(i) == Op::Call).count(),
            1,
            "throttled high-pressure loop must retain its call to avoid spills"
        );

        let before = eval::run_calls_in(low_func.view(), low_id, &[Val::Int(4)], 100_000, &bank, alloc).unwrap();
        let after = eval::run_in(opt_low.func.view(), &[Val::Int(4)], 100_000, alloc).unwrap();
        assert_eq!(before, after);
    }

    #[test]
    fn bottom_up_escape_summary_propagates_and_promotes_heap_to_stack() {
        let alloc = blaze_own::testing::heap().alloc();
        let never_inline = FnAttrs::default().with_inline(crate::func::Inline::Never);

        // 1. Leaf `leaf_read(p: ptr) -> i64 { return load p; }` (#[inline(never)], non-escaping).
        let leaf_func = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            b.set_attrs(never_inline);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.param(Ty::PTR);
            let v = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
            b.ret(&[v]);
            b.finish_checked().unwrap()
        };

        // 2. Wrapper `mid_read(p: ptr, bias: i64) -> i64 { return leaf_read(p) + bias; }`
        //    Tests BOTH 2-hop bottom-up escape propagation (`leaf -> mid`) AND mixed `(ptr, i64)`
        //    parameters where `bias` contributes to return while `p` stays non-escaping!
        let (mid_func, mid_to_leaf) = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            let leaf_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            b.set_attrs(never_inline);
            let lref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.param(Ty::PTR);
            let bias = b.param(Ty::I64);
            let lv = b.call(Flags::NONE, lref, leaf_sig, &[p]);
            let sum = b.binary(Op::Add, Flags::NONE, lv, bias);
            b.ret(&[sum]);
            (b.finish_checked().unwrap(), lref)
        };

        // 3. Planted escaping control `leak_ptr(p: ptr, sink: ptr) { store p into sink; }`.
        let leak_func = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            b.set_attrs(never_inline);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.param(Ty::PTR);
            let sink = b.param(Ty::PTR);
            b.store(Flags::NONE, p, sink, 0, MemAttrs::aligned(3));
            b.ret(&[]);
            b.finish_checked().unwrap()
        };

        // 4. Good caller: allocates 16 bytes, stores `x`, passes `p` to `mid_read(p, 7)`, deallocs.
        let (good_func, good_alloc_ref, good_dealloc_ref, good_mid_ref) = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            let alloc_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::PTR)],
            );
            let dealloc_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
            let mid_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let r_alloc = b.reference(RefKind::Func, 0);
            let r_dealloc = b.reference(RefKind::Func, 1);
            let r_mid = b.reference(RefKind::Func, 2);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let sz = b.iconst(Ty::I64, 16);
            let al = b.iconst(Ty::I64, 8);
            let p = b.call(Flags::NONE, r_alloc, alloc_sig, &[sz, al]);
            b.store(Flags::NONE, x, p, 0, MemAttrs::aligned(3));
            let c7 = b.iconst(Ty::I64, 7);
            let res = b.call(Flags::NONE, r_mid, mid_sig, &[p, c7]);
            let _ = b.call(Flags::NONE, r_dealloc, dealloc_sig, &[p]);
            b.ret(&[res]);
            (b.finish_checked().unwrap(), r_alloc, r_dealloc, r_mid)
        };

        // 5. Escaping caller (planted control): passes `p` to `leak_ptr(p, sink)` -> MUST NOT promote!
        let (bad_func, bad_alloc_ref, bad_dealloc_ref, bad_leak_ref) = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::PTR)],
                &[Param::of(Ty::I64)],
            );
            let alloc_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::PTR)],
            );
            let dealloc_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
            let leak_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let r_alloc = b.reference(RefKind::Func, 0);
            let r_dealloc = b.reference(RefKind::Func, 1);
            let r_leak = b.reference(RefKind::Func, 2);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let sink = b.param(Ty::PTR);
            let sz = b.iconst(Ty::I64, 16);
            let al = b.iconst(Ty::I64, 8);
            let p = b.call(Flags::NONE, r_alloc, alloc_sig, &[sz, al]);
            b.store(Flags::NONE, x, p, 0, MemAttrs::aligned(3));
            let _ = b.call(Flags::NONE, r_leak, leak_sig, &[p, sink]);
            let _ = b.call(Flags::NONE, r_dealloc, dealloc_sig, &[p]);
            b.ret(&[x]);
            (b.finish_checked().unwrap(), r_alloc, r_dealloc, r_leak)
        };

        let leaf_id = BodyId([0x51; 32]);
        let mid_id = BodyId([0x52; 32]);
        let leak_id = BodyId([0x53; 32]);
        let good_id = BodyId([0x54; 32]);
        let bad_id = BodyId([0x55; 32]);

        struct EscBank<'a> {
            leaf_id: BodyId,
            mid_id: BodyId,
            leak_id: BodyId,
            good_id: BodyId,
            bad_id: BodyId,
            mid_to_leaf: RefId,
            good_mid_ref: RefId,
            bad_leak_ref: RefId,
            leaf_view: View<'a>,
            mid_view: View<'a>,
            leak_view: View<'a>,
        }
        impl Bodies for EscBank<'_> {
            fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
                if from == self.mid_id && reference == self.mid_to_leaf {
                    return Some((self.leaf_id, self.leaf_view));
                }
                if from == self.good_id && reference == self.good_mid_ref {
                    return Some((self.mid_id, self.mid_view));
                }
                if from == self.bad_id && reference == self.bad_leak_ref {
                    return Some((self.leak_id, self.leak_view));
                }
                None
            }
            fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
                self.callee(from, reference).map(|(id, _)| Target::Func(id))
            }
        }
        let bank = EscBank {
            leaf_id,
            mid_id,
            leak_id,
            good_id,
            bad_id,
            mid_to_leaf,
            good_mid_ref,
            bad_leak_ref,
            leaf_view: leaf_func.view(),
            mid_view: mid_func.view(),
            leak_view: leak_func.view(),
        };

        let mut module = OwnVec::with_capacity_in(5, alloc);
        module.push(ModuleBody { id: good_id, func: good_func.view().to_func_in(alloc) });
        module.push(ModuleBody { id: bad_id, func: bad_func.view().to_func_in(alloc) });
        module.push(ModuleBody { id: mid_id, func: mid_func.view().to_func_in(alloc) });
        module.push(ModuleBody { id: leaf_id, func: leaf_func.view().to_func_in(alloc) });
        module.push(ModuleBody { id: leak_id, func: leak_func.view().to_func_in(alloc) });

        let lto = lto_optimize_module_opt_with_alloc_classifier(
            module,
            &bank,
            &NoWeights,
            &NoIndirectProfiles,
            InlinePolicy::default(),
            OptLtoOpts {
                auto_vectorize: false,
                scalar_unroll: false,
                superopt: None,
                ..OptLtoOpts::default()
            },
            |body_id, ref_id| {
                if (body_id == good_id && ref_id == good_alloc_ref)
                    || (body_id == bad_id && ref_id == bad_alloc_ref)
                {
                    return Some(AllocRole::Alloc { size_arg: 0, align_arg: Some(1) });
                }
                if (body_id == good_id && ref_id == good_dealloc_ref)
                    || (body_id == bad_id && ref_id == bad_dealloc_ref)
                {
                    return Some(AllocRole::Dealloc { ptr_arg: 0 });
                }
                None
            },
            alloc,
        )
        .unwrap();

        let opt_good = &lto.bodies[0];
        let opt_bad = &lto.bodies[1];
        let opt_mid = &lto.bodies[2];
        let opt_leaf = &lto.bodies[3];
        let opt_leak = &lto.bodies[4];

        assert!(opt_leaf.summary.param_non_escaping(0), "leaf_read param 0 must be non-escaping");
        assert!(
            opt_mid.summary.param_non_escaping(0),
            "mid_read param 0 must be refined bottom-up to non-escaping via leaf_read (mask={:#x})",
            opt_mid.summary.escape_mask
        );
        assert!(!opt_leak.summary.param_non_escaping(0), "leak_ptr param 0 must remain escaping");

        // Good caller promoted alloc -> stack slot and elided dealloc (only `mid_read` call remains!).
        let gv = opt_good.func.view();
        verify(gv).unwrap();
        let good_calls = (0..gv.len()).filter(|&i| gv.op(i) == Op::Call).count();
        assert_eq!(good_calls, 1, "alloc + dealloc must be promoted/elided, leaving only mid_read");
        assert!(
            (0..gv.len()).any(|i| gv.op(i) == Op::SlotAddr),
            "promoted allocation must become a local Op::SlotAddr"
        );

        // Planted control: bad caller still has alloc + leak_ptr + dealloc (3 calls, 0 SlotAddr).
        let bv = opt_bad.func.view();
        verify(bv).unwrap();
        let bad_calls = (0..bv.len()).filter(|&i| bv.op(i) == Op::Call).count();
        assert_eq!(bad_calls, 3, "escaping allocation passed to leak_ptr must NOT be promoted");
        assert!(
            !(0..bv.len()).any(|i| bv.op(i) == Op::SlotAddr),
            "escaping allocation must not create a stack slot"
        );
    }

    #[test]
    fn whole_program_defunctionalize_3_targets_with_cold_indirect_fallback() {
        let alloc = blaze_own::testing::heap().alloc();
        let never_inline = FnAttrs::default().with_inline(crate::func::Inline::Never);

        let build_target = |delta: u128| {
            let mut b = Builder::<_, Full>::new_in(32, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let c = b.iconst(Ty::I64, delta);
            let r = b.binary(Op::Add, Flags::NONE, x, c);
            b.ret(&[r]);
            b.finish_checked().unwrap()
        };
        let f0 = build_target(10);
        let f1 = build_target(20);
        let f2 = build_target(30);

        // Open-parameter indirect dispatcher: `fp` comes from param 0 so `defunctionalize_auto`
        // cannot close it locally, and 3 address-taken targets exceed Step 2c's mono/bi guard ->
        // Step 2d invokes `defunc::defunctionalize(..., ClosedDefault::ColdIndirectFallback)`!
        let dispatch_func = {
            let mut b = Builder::<_, Full>::new_in(32, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            let fn_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            b.set_attrs(never_inline);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let fp = b.param(Ty::PTR);
            let x = b.param(Ty::I64);
            let r = b.call_indirect(Flags::NONE, fp, fn_sig, &[x]);
            b.ret(&[r]);
            b.finish_checked().unwrap()
        };

        // Helper taking addresses of all 3 implementers so whole-program CHA discovers all 3.
        let (reg_func, r0, r1, r2) = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::PTR)]);
            b.set_signature(sig);
            let rf0 = b.reference(RefKind::Func, 0);
            let rf1 = b.reference(RefKind::Func, 1);
            let rf2 = b.reference(RefKind::Func, 2);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let which = b.param(Ty::I64);
            let p0 = b.func_addr(rf0);
            let p1 = b.func_addr(rf1);
            let p2 = b.func_addr(rf2);
            let z = b.iconst(Ty::I64, 0);
            let o = b.iconst(Ty::I64, 1);
            let is0 = b.icmp(IntCond::Eq, which, z);
            let is1 = b.icmp(IntCond::Eq, which, o);
            let s1 = b.select(Flags::NONE, is1, p1, p2);
            let res = b.select(Flags::NONE, is0, p0, s1);
            b.ret(&[res]);
            (b.finish_checked().unwrap(), rf0, rf1, rf2)
        };

        let f0_id = BodyId([0x60; 32]);
        let f1_id = BodyId([0x61; 32]);
        let f2_id = BodyId([0x62; 32]);
        let disp_id = BodyId([0x63; 32]);
        let reg_id = BodyId([0x64; 32]);

        struct ThreeTargetBank<'a> {
            reg_id: BodyId,
            r0: RefId,
            r1: RefId,
            r2: RefId,
            f0_id: BodyId,
            f1_id: BodyId,
            f2_id: BodyId,
            f0_v: View<'a>,
            f1_v: View<'a>,
            f2_v: View<'a>,
        }
        impl Bodies for ThreeTargetBank<'_> {
            fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
                if from == self.reg_id {
                    if reference == self.r0 {
                        return Some((self.f0_id, self.f0_v));
                    }
                    if reference == self.r1 {
                        return Some((self.f1_id, self.f1_v));
                    }
                    if reference == self.r2 {
                        return Some((self.f2_id, self.f2_v));
                    }
                }
                None
            }
            fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
                self.callee(from, reference).map(|(id, _)| Target::Func(id))
            }
        }
        let bank = ThreeTargetBank {
            reg_id,
            r0,
            r1,
            r2,
            f0_id,
            f1_id,
            f2_id,
            f0_v: f0.view(),
            f1_v: f1.view(),
            f2_v: f2.view(),
        };

        let mut module = OwnVec::with_capacity_in(5, alloc);
        module.push(ModuleBody { id: disp_id, func: dispatch_func.view().to_func_in(alloc) });
        module.push(ModuleBody { id: reg_id, func: reg_func.view().to_func_in(alloc) });
        module.push(ModuleBody { id: f0_id, func: f0.view().to_func_in(alloc) });
        module.push(ModuleBody { id: f1_id, func: f1.view().to_func_in(alloc) });
        module.push(ModuleBody { id: f2_id, func: f2.view().to_func_in(alloc) });

        let lto = lto_optimize_module_opt(
            module,
            &bank,
            &NoWeights,
            &NoIndirectProfiles,
            InlinePolicy::default(),
            OptLtoOpts {
                split_fastpaths: false,
                auto_vectorize: false,
                scalar_unroll: false,
                superopt: None,
                ..OptLtoOpts::default()
            },
            alloc,
        )
        .unwrap();

        let dv = lto.bodies[0].func.view();
        verify(dv).unwrap();
        assert!(
            (0..dv.len()).any(|i| dv.op(i) == Op::Switch),
            "3-target whole-program site must defunctionalize into dense Op::Switch"
        );
        let cold_indirects = (0..dv.len())
            .filter(|&i| dv.op(i) == Op::CallIndirect && Flags(dv.flags[i]).contains(Flags::COLD))
            .count();
        assert_eq!(
            cold_indirects, 1,
            "open-world defunctionalization must retain 1 Flags::COLD Op::CallIndirect fallback"
        );
        assert!(
            lto.bodies[0].read.contains(&f0_id)
                && lto.bodies[0].read.contains(&f1_id)
                && lto.bodies[0].read.contains(&f2_id),
            "all 3 defunctionalized direct arms must inline into dispatch"
        );
    }
}
