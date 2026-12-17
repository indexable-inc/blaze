//! The LIR-to-LIR inliner:
//!
//! - [`inline_trivial`] (D98's first point): splices small loop-free bodies and `#[inline(always)]`
//!   ones into their callers in deterministic DFS-preorder within a [`Bound`], keeping callees
//!   CLOSED (no external refs imported).
//! - [`inline_guided`]: PGO + cost-model priority-scored inliner driven by [`SiteWeights`],
//!   [`InlinePolicy`], and cached [`FnSummary`] metadata. Replaces greedy DFS-preorder budget
//!   exhaustion with a deterministic priority worklist (tie-broken by layout order and depth),
//!   scores PGO hotness, caller loop depth, `#[inline]` hints, constant/SROA/`func_addr`
//!   specialization opportunities, refuses cold sites and `#[cold]` callees, and (when
//!   `allow_external_refs` is enabled) lifts the CLOSED barrier by importing external `RefRec`s
//!   and remapping `DataRec` relocations and source positions.

use alloc::vec::Vec;
use core::alloc::Allocator;
use core::cmp::Ordering;
use core::convert::Infallible;
use core::fmt;
use core::{hash::BuildHasher, hash::Hash, hash::Hasher};

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::{Alloc, Erased, cap};
use crate::{GuardedVec, guard_filled, guard_vec, index, scratch_vec};

use crate::{
    body::{Bodies, BodyId, Datum, DatumId, Target},
    builder::BuildError,
    func::{
        Block, BlockKind, CompoundRec, DataId, DataRec, DataRelocRec, Func, Inline,
        InlinedRec, IntrinsicId, IntrinsicRec, NONE, ParamFactsRec, ParamKind, RefId,
        RefKind, RefRec, SCOPE_IN, SCOPE_OUTSIDE, SigId, SigRec, View,
    },
    op::{Field, Layout, Op, Word, walk},
    simplify::dce::{EmptyReturn, empty_return},
    summary::{FnSummary, carried, forbids_splice},
    ty::Ty,
    VerifyError, verify,
};

/// How much the trivial inliner may splice.
#[derive(Clone, Copy, Debug)]
pub struct Bound {
    /// A callee without `#[inline(always)]` has at most this many instructions.
    pub insts: u32,
    /// Sites are nested at most this deep.
    pub depth: u8,
    /// The spliced instructions of one function, in total, are at most this many.
    pub growth: u32,
}

/// The fast tier's bound: estimates until the measurement named in backend-next.md's section.
pub const TRIVIAL: Bound = Bound { insts: 16, depth: 4, growth: 256 };

/// A function with its trivial sites spliced.
pub struct Inlined<A: Allocator> {
    func: Func<A>,
    read: cap::Vec<BodyId>,
}

impl<A: Allocator> Inlined<A> {
    pub fn func(&self) -> &Func<A> {
        &self.func
    }

    /// The spliced bodies, sorted, unique: the fast record's read list gains exactly these.
    pub fn read(&self) -> &[BodyId] {
        self.read.as_slice()
    }

    /// The stage must build the replacement with the same allocator as the input.
    pub(crate) fn replace_func(&mut self, func: Func<A>) {
        self.func = func;
    }

    pub fn into_func(mut self) -> Func<A>
    where
        A: Copy,
    {
        let empty = Func::new_in(self.func.head, *self.func.allocator());
        core::mem::replace(&mut self.func, empty)
    }
}

impl<A: Allocator> Drop for Inlined<A> {
    fn drop(&mut self) {
        // The private fields keep the read list paired with its function's allocator.
        let arena = Erased::new(self.func.allocator());
        with alloc = arena.handle() { self.read.clear_and_free() }
    }
}

/// Hotness weight for a call site `(caller, site_inst)`, e.g. from PGO profile counts.
pub trait SiteWeights {
    /// Returns the execution weight of call instruction `site_inst` in `caller`.
    fn weight(&self, caller: BodyId, site_inst: u32) -> u64;
}

/// Default uniform site weights: every call site has weight `1`.
#[derive(Clone, Copy, Default, Debug)]
pub struct NoWeights;

impl SiteWeights for NoWeights {
    fn weight(&self, _caller: BodyId, _site_inst: u32) -> u64 {
        1
    }
}

/// Cost model, thresholds, and budget policy for [`inline_guided`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct InlinePolicy {
    /// Base instruction cost threshold for normal call sites.
    pub cost_threshold: u32,
    /// Base callee size limit, scaled by the hot multiplier. Always bypasses it.
    pub max_callee_insts: u32,
    /// Threshold multiplier applied to hot call sites (`weight >= hot_weight_threshold` or inside a loop).
    pub hot_multiplier: u32,
    /// Minimum [`SiteWeights::weight`] considered hot.
    pub hot_weight_threshold: u64,
    /// Maximum nesting depth of spliced calls.
    pub max_depth: u8,
    /// Discretionary growth budget. Always uses only the hard caller limits.
    pub max_growth: u32,
    /// When true, lifts the CLOSED restriction: callees referencing external `Func`/`Static`/
    /// `Tls`/`Vtable` or relocated/positioned `Data` may be inlined, importing their `RefRec`s
    /// into the caller's `refs` table and recording them in [`GuidedInlined::imported_refs`].
    pub allow_external_refs: bool,
    /// Whether non-`#[inline(always)]` callees containing loops may be considered under the cost model.
    pub allow_loops: bool,
}

impl Default for InlinePolicy {
    fn default() -> Self {
        Self {
            cost_threshold: 45,
            max_callee_insts: 128,
            hot_multiplier: 4,
            hot_weight_threshold: 10,
            max_depth: 6,
            max_growth: 512,
            allow_external_refs: true,
            allow_loops: true,
        }
    }
}

/// One external reference imported from a spliced callee into the caller's `refs` table.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ImportedRef {
    /// The newly allocated `RefId` in the output function's `refs` table.
    pub caller_ref: RefId,
    /// The callee body this reference originated from (or the direct target body itself when
    /// `source_ref == ImportedRef::DIRECT_BODY_REF`).
    pub source_body: BodyId,
    /// The original `RefId` in `source_body`, or [`ImportedRef::DIRECT_BODY_REF`] when CHA /
    /// PGO devirtualization synthesized a direct reference to `source_body` itself (e.g. a
    /// vtable method body with no existing `RefRec` in any caller).
    pub source_ref: RefId,
    /// The `RefRec` written at `func.refs[caller_ref]`.
    pub rec: RefRec,
}

impl ImportedRef {
    /// Sentinel `source_ref` indicating that `caller_ref` targets `source_body` directly as a
    /// `RefKind::Func` symbol rather than forwarding through a `RefId` inside `source_body`.
    pub const DIRECT_BODY_REF: RefId = RefId(u32::MAX);
}

/// A function with its priority-guided sites spliced.
pub struct GuidedInlined<A: Allocator> {
    pub func: Func<A>,
    /// The spliced bodies, sorted, unique.
    pub read: Vec<BodyId, A>,
    /// External references imported into `func.refs`, in deterministic order of `caller_ref`.
    pub imported_refs: Vec<ImportedRef, A>,
}

/// [`Bodies`] adapter that resolves a root function's [`ImportedRef`]s back to their source
/// bodies in `inner`, enabling evaluation or downstream resolution after [`inline_guided`].
pub struct WithImported<'a, B: ?Sized> {
    pub root: BodyId,
    pub imported: &'a [ImportedRef],
    pub inner: &'a B,
}

impl<'a, B: Bodies + ?Sized> WithImported<'a, B> {
    #[inline]
    fn find(&self, reference: RefId) -> Option<&'a ImportedRef> {
        let idx = self
            .imported
            .binary_search_by_key(&reference, |imp| imp.caller_ref)
            .ok()?;
        self.imported.get(idx)
    }
}

impl<B: Bodies + ?Sized> Bodies for WithImported<'_, B> {
    fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
        if from == self.root {
            if let Some(imp) = self.find(reference) {
                if imp.source_ref == ImportedRef::DIRECT_BODY_REF {
                    return self.inner.body(imp.source_body).map(|v| (imp.source_body, v));
                }
                return self.inner.callee(imp.source_body, imp.source_ref);
            }
        }
        self.inner.callee(from, reference)
    }

    fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
        if from == self.root {
            if let Some(imp) = self.find(reference) {
                if imp.source_ref == ImportedRef::DIRECT_BODY_REF {
                    return Some(Target::Func(imp.source_body));
                }
                return self.inner.target(imp.source_body, imp.source_ref);
            }
        }
        self.inner.target(from, reference)
    }

    fn datum(&self, id: DatumId) -> Option<Datum<'_>> {
        self.inner.datum(id)
    }

    fn body(&self, id: BodyId) -> Option<View<'_>> {
        self.inner.body(id)
    }

    fn position(&self, item: u128, site: u32) -> Option<(u32, u32)> {
        self.inner.position(item, site)
    }
}

/// Why the inliner made no function.
#[derive(Debug)]
pub enum InlineError {
    /// Building the output or its tables failed.
    Build(BuildError),
    /// A caller, callee or the inlined output breaks a verifier rule.
    Verify(VerifyError),
    /// Instruction `inst` of the body holding it is a form the inliner does not take.
    Refused { inst: usize, what: &'static str },
}

impl fmt::Display for InlineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            InlineError::Build(error) => write!(f, "the inlined function: {error}"),
            InlineError::Verify(error) => write!(f, "invalid LIR during inlining: {error}"),
            InlineError::Refused { inst, what } => {
                write!(f, "v{inst}: {what} (refused by the inliner, blaze_lir::inline)")
            }
        }
    }
}

impl core::error::Error for InlineError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Build(error) => Some(error),
            Self::Verify(error) => Some(error),
            Self::Refused { .. } => None,
        }
    }
}

/// `view` (the body `root`) with its trivial sites spliced, the callees found through
/// `bodies`, within `bound`, in `alloc`.
pub fn inline_trivial<A: Allocator + Copy>(
    view: View<'_>,
    root: BodyId,
    bodies: &dyn Bodies,
    bound: Bound,
    alloc: A,
) -> Result<Inlined<A>, InlineError> {
    inline_as(view, root, bodies, bound, false, alloc)
}

/// [`inline_trivial`] with a planted bug (test builds only): the first spliced call's first two
/// arguments are swapped.
#[cfg(test)]
pub(crate) fn inline_swapping_first_args<A: Allocator + Copy>(
    view: View<'_>,
    root: BodyId,
    bodies: &dyn Bodies,
    bound: Bound,
    alloc: A,
) -> Result<Inlined<A>, InlineError> {
    inline_as(view, root, bodies, bound, true, alloc)
}

fn inline_as<A: Allocator + Copy>(
    view: View<'_>,
    root: BodyId,
    bodies: &dyn Bodies,
    bound: Bound,
    swap: bool,
    alloc: A,
) -> Result<Inlined<A>, InlineError> {
    let mut summaries: Map<BodyId, FnSummary, FixedState, A> = new_map(&alloc);
    let scratch = Erased::new(alloc);
    let (nodes, children) = plan_trivial(view, root, bodies, bound, &mut summaries, &alloc, scratch.handle())?;
    let (func, _imported) = emit(&nodes, &children, bodies, false, swap, &alloc)?;
    let mut read = guard_vec(cap::Vec::new(), scratch.handle());
    let count = nodes.len().saturating_sub(1);
    read.try_reserve_exact(count).map_err(|cause| InlineError::Build(BuildError::Allocation {
        inst: 0, table: "inlined body IDs", cause,
    }))?;
    read.extend_from_iter(nodes.iter().skip(1).map(|node| node.id));
    read.sort_unstable();
    read.dedup();
    Ok(Inlined { func, read: read.into_inner() })
}

/// PGO + cost-model priority inliner: splices sites into `view` (body `root`) using `weights`
/// and `policy`, caching [`FnSummary`] per callee body, in `alloc`.
pub fn inline_guided<A: Allocator + Copy>(
    view: View<'_>,
    root: BodyId,
    bodies: &dyn Bodies,
    weights: &dyn SiteWeights,
    policy: InlinePolicy,
    alloc: A,
) -> Result<GuidedInlined<A>, InlineError> {
    let mut summaries: Map<BodyId, FnSummary, FixedState, A> = new_map(&alloc);
    inline_guided_with_cache(view, root, bodies, weights, policy, &mut summaries, alloc)
}

/// Shared-cache entry point used by [`crate::lto`] and Tier-1 optimizer inlining so callee summaries
/// are computed at most once across an entire module or compile batch.
pub fn inline_guided_with_cache<A: Allocator + Copy>(
    view: View<'_>,
    root: BodyId,
    bodies: &dyn Bodies,
    weights: &dyn SiteWeights,
    policy: InlinePolicy,
    summaries: &mut Map<BodyId, FnSummary, FixedState, A>,
    alloc: A,
) -> Result<GuidedInlined<A>, InlineError> {
    inline_guided_with_base_cache(view, root, bodies, weights, policy, None, summaries, alloc)
}

/// Read-only base summary table queried by [`inline_guided_with_base_cache`] before falling back
/// to computing a summary into the worker-local cache.
pub(crate) trait SummaryLookup {
    fn get_summary(&self, id: BodyId) -> Option<FnSummary>;
}

impl<B: Allocator> SummaryLookup for Map<BodyId, FnSummary, FixedState, B> {
    #[inline]
    fn get_summary(&self, id: BodyId) -> Option<FnSummary> {
        self.get(&id).copied()
    }
}

/// Parallel-friendly entry point used by [`crate::lto::lto_optimize_module_par`]: looks up
/// immutable precomputed module summaries in `base` first and stores any newly computed external
/// summaries in the worker-local `local` map without mutating `base`.
#[expect(clippy::too_many_arguments, reason = "internal LTO inliner entry over view, root, bodies, weights, policy, base cache, local cache, and scratch allocator")]
pub(crate) fn inline_guided_with_base_cache<A: Allocator + Copy>(
    view: View<'_>,
    root: BodyId,
    bodies: &dyn Bodies,
    weights: &dyn SiteWeights,
    policy: InlinePolicy,
    base: Option<&dyn SummaryLookup>,
    local: &mut Map<BodyId, FnSummary, FixedState, A>,
    alloc: A,
) -> Result<GuidedInlined<A>, InlineError> {
    let scratch = Erased::new(alloc);
    let (nodes, children) =
        plan_guided(view, root, bodies, weights, policy, base, local, &alloc, scratch.handle())?;
    let (func, imported_refs) =
        emit(&nodes, &children, bodies, policy.allow_external_refs, false, &alloc)?;
    let mut read = Vec::with_capacity_in(nodes.len().saturating_sub(1), alloc);
    read.extend(nodes.iter().skip(1).map(|node| node.id));
    read.sort_unstable();
    read.dedup();
    Ok(GuidedInlined { func, read, imported_refs })
}

// The emitter selects Fast above 4096 blocks or 65,536 instructions.
// Use a tighter instruction budget even for repeated Always calls.
const MAX_CALLER_INSTS: usize = 16_384;
const MAX_CALLER_BLOCKS: usize = 4096;
/// Ordinary tiny-body limit, also the floor for wrapper simplification.
pub const TINY_INSTS: usize = 24;

/// Price the whole body, including cold sinks. An explicit hint buys room
/// for a checked fast path without exempting large helpers from growth limits.
pub fn tiny_body(body: View<'_>) -> bool {
    let limit = match crate::func::FnAttrs(body.head.attrs).inline() {
        Inline::Hint | Inline::Always => 40,
        Inline::None => TINY_INSTS,
        Inline::Never => return false,
    };
    body.len() <= limit
}

impl InlinePolicy {
    /// Reject impossible candidates before binding trap columns or summarizing.
    pub fn admits_body(self, body: View<'_>) -> bool {
        if body.len() > MAX_CALLER_INSTS || body.blocks() >= MAX_CALLER_BLOCKS {
            return false;
        }
        match crate::func::FnAttrs(body.head.attrs).inline() {
            // Some providers use this filter before exposing local bodies. Keep exact
            // return-only bodies available for call elimination even under noinline.
            Inline::Never => empty_return(body).is_some(),
            Inline::Always => true,
            Inline::None | Inline::Hint => {
                u32::try_from(body.len()).is_ok_and(|len| {
                    len <= self.max_callee_insts.saturating_mul(self.hot_multiplier.max(1))
                })
            }
        }
    }
}

/// Maximum number of scalar/vector return values supported for multi-return inlining.
const MAX_MULTI_RET: usize = 8;

/// Decoded call or invoke site operands from a body's `extra` column.
#[derive(Clone, Copy)]
struct CallSite<'v> {
    args: &'v [u32],
    /// Adjacent normal and unwind targets in `extra`, present together only for an invoke.
    invoke: Option<&'v [u32; 2]>,
    reference: RefId,
    sig: SigId,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<CallSite<'static>>() == 32);

/// Extracts callee ref, signature, arguments, and optional `Op::Invoke` normal/unwind blocks.
fn call_site(view: View<'_>, at: usize) -> Option<CallSite<'_>> {
    let op = view.op(at);
    if !matches!(op, Op::Call | Op::Invoke) {
        return None;
    }
    let data_word = *view.data.get(at)?;
    let start = usize::try_from(data_word).ok()?;
    let words = view.extra.get(start..)?;
    let reference = RefId(*words.first()?);
    let sig = SigId(*words.get(1)?);
    let rest = words.get(2..)?;
    let (invoke, rest) = if op == Op::Invoke {
        let Ok(targets) = <&[u32; 2]>::try_from(rest.get(..2)?) else { return None };
        (Some(targets), rest.get(2..)?)
    } else {
        (None, rest)
    };
    let (&count, args) = rest.split_first()?;
    let args = args.get(..index(count))?;
    Some(CallSite { args, invoke, reference, sig })
}

/// One body in the inlining tree: the root (node 0) or an instance spliced at `site` of
/// `parent`.
#[derive(Clone, Copy)]
struct Node<'v> {
    view: View<'v>,
    site: usize,
    /// Enclosing call-site weight inherited from the call site that spliced this node.
    site_weight: u64,
    parent: u32,
    id: BodyId,
    depth: u8,
    /// Enclosing loop depth inherited from the call site that spliced this node.
    loop_depth: u8,
    /// For `Op::Invoke`, the `BlockKind` of the parent's unwind landing block.
    invoke_unwind_kind: Option<BlockKind>,
    /// Whether the parent's call site lies inside a cleanup/terminate path of the parent.
    in_cleanup: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Node<'static>>() <= 632);

#[inline]
fn new_map<K, V, A: Allocator + Copy>(alloc: &A) -> Map<K, V, FixedState, A> {
    Map::new(MapOpts { hasher: FixedState, alloc: *alloc, capacity: None })
}

fn too_large(table: &'static str) -> InlineError {
    InlineError::Build(BuildError::Full { table })
}

fn row(len: usize, table: &'static str) -> Result<u32, InlineError> {
    let Ok(row) = u32::try_from(len) else { return Err(too_large(table)) };
    Ok(row)
}

/// Cached [`FnSummary`] lookup for `id`/`view`, consulting optional read-only `base` first.
fn summary_of_with_base<A: Allocator + Copy>(
    id: BodyId,
    view: View<'_>,
    base: Option<&dyn SummaryLookup>,
    summaries: &mut Map<BodyId, FnSummary, FixedState, A>,
    alloc: &A,
) -> Result<FnSummary, InlineError> {
    if let Some(mut summary) = summaries.get(&id).copied().or_else(|| base.and_then(|map| map.get_summary(id))) {
        // A precomputed summary does not certify the provider's current columns.
        // On a miss try_compute checks the view before summarizing it.
        verify::verify_in(view, alloc).map_err(InlineError::Verify)?;
        // BodyId names a function across optimization rounds. An earlier
        // summary can price this site but cannot authorize the splice.
        summary.inline_attr = crate::func::FnAttrs(view.head.attrs).inline();
        summary.has_return = view.ops.contains(&Op::Return.to_byte());
        summary.has_forbidden_ops = view.head.attrs & crate::func::FnAttrs::NAKED != 0
            || (0..view.len()).any(|at| forbids_splice(view.op(at)));
        // With references, closed_with must inspect the current operands
        // after pruning children, even if the previous body was closed.
        summary.is_closed = view.refs.is_empty();
        return Ok(summary);
    }
    let summary = FnSummary::try_compute(view, alloc).map_err(|error| match error {
        crate::simplify::SimplifyError::Build(error) => InlineError::Build(error),
        crate::simplify::SimplifyError::Verify(error) => InlineError::Verify(error),
        crate::simplify::SimplifyError::Refused { inst, what } => InlineError::Refused { inst, what },
    })?;
    let _previous = summaries.insert(id, summary);
    Ok(summary)
}

/// Cached [`FnSummary`] lookup for `id`/`view`.
fn summary_of<A: Allocator + Copy>(
    id: BodyId,
    view: View<'_>,
    summaries: &mut Map<BodyId, FnSummary, FixedState, A>,
    alloc: &A,
) -> Result<FnSummary, InlineError> {
    summary_of_with_base(id, view, None, summaries, alloc)
}

/// Walk both inline and extra operands with the same column checks.
fn each_operand_word(view: View<'_>, at: usize, mut visit: impl FnMut(Word)) -> Result<(), InlineError> {
    let invalid = || InlineError::Refused { inst: at, what: "invalid operand columns" };
    let data = *view.data.get(at).ok_or_else(invalid)?;
    match view.checked_op(at).ok_or_else(invalid)?.info().layout {
        Layout::None => {}
        Layout::Data(field) => {
            if field == Field::Block {
                visit(Word::Block(data));
            } else if field == Field::Value {
                visit(Word::Value(data));
            } else {
                visit(Word::Of(field, data));
            }
        }
        Layout::Extra(fields) => {
            let Ok(start) = usize::try_from(data) else { return Err(invalid()) };
            let words = view.extra.get(start..).ok_or_else(invalid)?;
            let ty = Ty(*view.tys.get(at).ok_or_else(invalid)?);
            let Ok(_) = walk(words, fields, ty, view.tys, &mut |word| -> Result<(), Infallible> {
                visit(word);
                Ok(())
            }) else {
                return Err(InlineError::Refused { inst: at, what: "operands that run past their words" });
            };
        }
    }
    Ok(())
}

/// Hands `f` every block the terminator `at` leads to.
fn each_successor(view: View<'_>, at: usize, f: &mut impl FnMut(u32)) -> Result<(), InlineError> {
    each_operand_word(view, at, |word| {
        if let Word::Block(block) = word {
            f(block);
        }
    })
}

/// Whether every reference node `n` keeps in the output is carried (used when
/// `allow_external_refs` is false).
fn closed_with<A: Allocator + Copy>(
    view: View<'_>,
    summary: FnSummary,
    n: u32,
    children: &Map<(u32, usize), u32, FixedState, A>,
) -> Result<bool, InlineError> {
    if summary.is_closed {
        return Ok(true);
    }
    for at in 0..view.len() {
        let mut open = false;
        each_operand_word(view, at, |word| {
            if let Word::Of(Field::Ref, reference) = word {
                open |= !carried(view, RefId(reference));
            }
        })?;
        if open && !(matches!(view.op(at), Op::Call | Op::Invoke) && children.contains_key(&(n, at))) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Computes which blocks of `view` are reachable from any `BlockKind::Cleanup` or
/// `BlockKind::Terminate` landing block via ordinary (non-unwind) edges — matching
/// `blaze-emit`'s cleanup-call rule (a plain `Op::Call` inside cleanup aborts on panic rather
/// than unwinding to an outer handler). Returns an empty vector when `view` has no cleanup or
/// terminate blocks (fast path: zero allocation).
fn cleanup_blocks<'a>(
    view: View<'_>,
    grant: Alloc<'a>,
) -> Result<GuardedVec<'a, bool>, InlineError> {
    let blocks = view.blocks();
    let mut any = false;
    for b in 0..blocks {
        let b_u32 = row(b, "cleanup blocks")?;
        if matches!(view.block_kind(Block(b_u32)), BlockKind::Cleanup | BlockKind::Terminate) {
            any = true;
            break;
        }
    }
    if !any {
        return Ok(guard_vec(cap::Vec::new(), grant));
    }
    let mut is_cleanup = guard_filled(blocks, false, grant);
    let mut todo = guard_vec(cap::Vec::new(), grant);
    for b in 0..blocks {
        let b_u32 = row(b, "cleanup blocks")?;
        if matches!(view.block_kind(Block(b_u32)), BlockKind::Cleanup | BlockKind::Terminate) {
            if let Some(slot) = is_cleanup.get_mut(b) {
                *slot = true;
            }
            todo.push(b_u32);
        }
    }
    while let Some(cb) = todo.pop() {
        let term = view.terminator(Block(cb));
        let op = view.op(term);
        let mut invalid_target = false;
        let mut visit = |to: u32| {
            if let Some(slot) = usize::try_from(to).ok().and_then(|idx| is_cleanup.get_mut(idx)) {
                if *slot {
                    return;
                }
                *slot = true;
                todo.push(to);
            } else {
                invalid_target = true;
            }
        };
        if matches!(op, Op::Invoke | Op::InvokeIndirect) {
            let &normal = view.data.get(term)
                .and_then(|&d| usize::try_from(d).ok())
                .and_then(|start| start.checked_add(2))
                .and_then(|idx| view.extra.get(idx))
                .ok_or(InlineError::Refused { inst: term, what: "missing normal invoke target" })?;
            visit(normal);
        } else {
            each_successor(view, term, &mut visit)?;
        }
        if invalid_target {
            return Err(InlineError::Refused { inst: term, what: "invalid cleanup successor" });
        }
    }
    Ok(is_cleanup)
}

/// Moving a handler onto a cleanup path changes which exceptions terminate.
/// Check the source pads even if a planned splice could eliminate their invokes.
fn has_inner_eh(view: View<'_>) -> bool {
    (0..view.blocks()).any(|b| {
        let Ok(index) = u32::try_from(b) else { return true };
        let block = Block(index);
        view.block_kind(block).is_landing()
            || matches!(view.op(view.terminator(block)), Op::Invoke | Op::InvokeIndirect | Op::Resume)
    })
}

/// Returns the block containing instruction `inst` in `view`.
fn block_of_inst(view: View<'_>, inst: usize) -> Option<u32> {
    let pos = view.block_starts.partition_point(|&start| usize::try_from(start).ok().is_some_and(|s| s <= inst));
    let blk = pos.checked_sub(1)?;
    u32::try_from(blk).ok()
}

/// Summary of residual exception-handling behavior for node `n` after splicing its planned
/// `children`, used to decide legality of inlining into `Catch` / `Terminate` invoke sites and
/// cleanup-path calls.
#[derive(Clone, Copy, Default)]
struct ResidualEh {
    /// Whether `n` (or any spliced child) executes any potentially-unwinding operation.
    may_unwind: bool,
    /// Whether `n` (or any spliced child) retains an inner landing-pad handler (`Invoke`,
    /// `InvokeIndirect`, or `Resume`), which must not shadow an outer `Catch` / `Terminate` pad.
    has_inner_eh: bool,
    /// Whether `n` (or any spliced non-cleanup child) executes an `Op::Resume` that propagates
    /// out of `n`.
    has_resume: bool,
}

/// Whether the `Op::Call` / `Op::CallIndirect` instruction at `at` in `view` invokes a C-variadic
/// signature (`SigRec::VARIADIC`). In Rust/blaze-build semantics a `"C"` variadic callee does not
/// unwind (`blaze-build/src/walk/c_variadic.rs`) and `blaze-emit/src/pass/variadic.rs` refuses
/// `Op::Invoke` with stacked variadic arguments; the inliner must never promote it to `Op::Invoke`.
fn call_is_variadic(view: View<'_>, at: usize) -> bool {
    let Some(&extra_start) = view.data.get(at) else { return false };
    let Ok(start) = usize::try_from(extra_start) else { return false };
    let Some(&sig_word) = view.extra.get(start.saturating_add(1)) else { return false };
    let Ok(sig_idx) = usize::try_from(sig_word) else { return false };
    view.sigs.get(sig_idx).is_some_and(|s| (s.bits & SigRec::VARIADIC) != 0)
}

/// Computes [`ResidualEh`] for node `n` bottom-up from its already-computed `child_eh` entries.
fn residual_eh_with<A: Allocator + Copy>(
    view: View<'_>,
    n: u32,
    children: &Map<(u32, usize), u32, FixedState, A>,
    child_eh: &[ResidualEh],
    cleanup: &[bool],
) -> ResidualEh {
    let mut out = ResidualEh::default();
    for at in 0..view.len() {
        let op = view.op(at);
        if matches!(op, Op::Call | Op::CallIndirect) {
            let in_clean = block_of_inst(view, at)
                .and_then(|b| usize::try_from(b).ok())
                .and_then(|bi| cleanup.get(bi).copied())
                .unwrap_or(false);
            if in_clean {
                continue;
            }
            if let Some(&child) = children.get(&(n, at)) {
                let c_eh = usize::try_from(child)
                    .ok()
                    .and_then(|ci| child_eh.get(ci).copied())
                    .unwrap_or(ResidualEh { may_unwind: true, has_inner_eh: true, has_resume: true });
                out.may_unwind |= c_eh.may_unwind;
                out.has_inner_eh |= c_eh.has_inner_eh;
                out.has_resume |= c_eh.has_resume;
            } else if !call_is_variadic(view, at) {
                out.may_unwind = true;
            }
        } else if matches!(op, Op::Invoke | Op::InvokeIndirect) {
            if let Some(&child) = children.get(&(n, at)) {
                let c_eh = usize::try_from(child)
                    .ok()
                    .and_then(|ci| child_eh.get(ci).copied())
                    .unwrap_or(ResidualEh { may_unwind: true, has_inner_eh: true, has_resume: true });
                out.may_unwind |= c_eh.may_unwind;
                out.has_inner_eh |= c_eh.may_unwind || c_eh.has_inner_eh;
            } else {
                out.may_unwind = true;
                out.has_inner_eh = true;
            }
        } else if op == Op::Resume {
            out.may_unwind = true;
            out.has_inner_eh = true;
            out.has_resume = true;
        }
    }
    out
}

/// A spliced multi-return has scalar continuation parameters and no whole
/// value. Index non-projection uses once per caller, even for forward uses.
/// Verification checks each projection index against the source members.
fn unprojected_uses<'a>(view: View<'_>, grant: Alloc<'a>) -> GuardedVec<'a, bool> {
    let mut used = guard_filled(view.len(), false, grant);
    for at in 0..view.len() {
        if view.op(at) != Op::Project {
            let mut missing = false;
            let valid = view.try_each_value(at, |v| {
                if let Some(slot) = usize::try_from(v).ok().and_then(|i| used.get_mut(i)) {
                    *slot = true;
                } else {
                    missing = true;
                }
            });
            if missing || valid.is_none() {
                // An incomplete use walk cannot prove a call is only projected.
                used.fill(true);
                break;
            }
        }
    }
    used
}

/// Only positive feature lists are sets. Disables and overrides are ordered
/// and require an exact match. Never add requirements to the root.
fn features_fit(required: &[u8], available: &[u8]) -> bool {
    if required == available {
        return true;
    }
    let positive = |token: &[u8]| token.len() > 1 && token.first() == Some(&b'+');
    let have = available.split(|&b| b == b',');
    have.clone().all(positive) && (required.is_empty()
        || required.split(|&b| b == b',').all(|req| positive(req) && have.clone().any(|f| f == req)))
}

/// Cloning a local allocation changes its address relative to residual
/// calls. Only direct ordinary loads hide the address. A relocation to
/// another local allocation can expose that allocation even through a load.
pub(crate) fn local_data_stays_private(view: View<'_>) -> bool {
    if view.datas.is_empty() || !view.ops.contains(&Op::DataAddr.to_byte()) {
        return true;
    }
    let local = |r| view.try_reference(RefId(r)).is_none_or(|rec| rec.kind == RefKind::Data.to_word());
    if view.data_relocs.iter().any(|reloc| local(reloc.target)) {
        return false;
    }
    for at in 0..view.len() {
        if view.op(at) == Op::Load && !view.flags(at).contains(crate::Flags::VOLATILE) {
            continue;
        }
        let mut exposed = false;
        let complete = view.try_each_value(at, |v| {
            let source = index(v);
            exposed |= view.op(source) == Op::DataAddr
                && view.data.get(source).is_none_or(|&r| local(r));
        });
        if exposed || complete.is_none() {
            return false;
        }
    }
    true
}

/// Checks ABI/structural legality shared by `inline_trivial` and `inline_guided`:
/// pointer width, ancestor cycle check, features, signature, and param/return types
/// (including multi-return compound calls projected solely via `Op::Project`).
fn check_legal(
    nodes: &[Node<'_>],
    n: u32,
    at: usize,
    site: CallSite<'_>,
    id: BodyId,
    callee: View<'_>,
    only_projected: impl FnOnce() -> bool,
) -> Result<bool, InlineError> {
    let Ok(n_idx) = usize::try_from(n) else {
        return Ok(false);
    };
    let Some(&caller) = nodes.get(n_idx) else {
        return Ok(false);
    };
    let Some(&root_node) = nodes.first() else {
        return Ok(false);
    };
    let view = caller.view;
    let root = root_node.view;
    // The splice has no operation carrying a convergent call's uniformity
    // constraint, and a naked root cannot acquire frame slots or byval copies.
    if callee.head.attrs & crate::func::FnAttrs::GPU_CONVERGENT != 0
        || root.head.attrs & crate::func::FnAttrs::NAKED != 0
    {
        return Ok(false);
    }
    if callee.head.ptr_bits != root.head.ptr_bits {
        return Err(InlineError::Refused {
            inst: at,
            what: "a callee of another pointer width than its caller",
        });
    }
    // Never a body already on the inlining stack.
    let mut up = n;
    loop {
        let Ok(up_idx) = usize::try_from(up) else {
            return Ok(false);
        };
        let Some(&up_node) = nodes.get(up_idx) else {
            return Ok(false);
        };
        if up_node.id == id {
            return Ok(false);
        }
        if up == 0 {
            break;
        }
        up = up_node.parent;
    }
    if !features_fit(callee.features, root.features) || !local_data_stays_private(callee) {
        return Ok(false);
    }
    let sig = callee.sig(SigId(callee.head.sig));
    let caller_sig = view.sig(site.sig);
    let args = site.args;
    if (sig.bits | caller_sig.bits) & SigRec::VARIADIC != 0
        || sig.conv != caller_sig.conv
        || sig.params.len() != caller_sig.params.len()
        || sig.rets.len() != caller_sig.rets.len()
        || sig.rets.iter().zip(caller_sig.rets).any(|(a, b)| a.ty != b.ty || a.ext != b.ext || a.kind != b.kind)
    {
        return Ok(false);
    }
    for (param, actual) in sig.params.iter().zip(caller_sig.params) {
        if param.kind != actual.kind || param.ext != actual.ext {
            return Ok(false);
        }
        if param.kind == ParamKind::Sret.to_byte() {
            // The verifier checks the kind tag and operand types independently.
            // Sret forwards the original destination, including any aliases.
            let layout = |f: &ParamFactsRec| (f.size, f.align);
            if Ty(param.ty) != Ty::PTR || callee.facts(param).map(layout) != view.facts(actual).map(layout) {
                return Ok(false);
            }
        } else if param.kind == ParamKind::Byval.to_byte() {
            let Some(facts) = callee.facts(param) else { return Ok(false) };
            let Some(source) = view.facts(actual) else { return Ok(false) };
            // Limit private stack copies to small, naturally supported slots.
            if Ty(param.ty) != Ty::PTR || facts.size == 0 || facts.size > 256 || facts.align > 4
                || facts.size != source.size || facts.align != source.align
            {
                return Ok(false);
            }
        }
    }
    let has = view.tys.get(at).copied().map_or(Ty::NONE, Ty);
    match sig.rets {
        [] => {
            if !has.is_none() {
                return Ok(false);
            }
        }
        [one] => {
            if Ty(one.ty) != has || has.compound_row().is_some() {
                return Ok(false);
            }
        }
        many => {
            if many.len() > MAX_MULTI_RET || has.compound_row().is_none() {
                return Ok(false);
            }
            let members = view.members(has);
            if members.len() != many.len()
                || !members
                    .iter()
                    .zip(many.iter())
                    .all(|(&m, ret)| m == ret.ty && Ty(m).compound_row().is_none())
            {
                return Ok(false);
            }
            if !only_projected() {
                return Ok(false);
            }
        }
    }
    let params = callee.params(Block(0));
    if params.len() != args.len() {
        return Ok(false);
    }
    for (k, param) in params.enumerate() {
        let Some(&arg) = args.get(k) else {
            return Ok(false);
        };
        let Ok(arg_idx) = usize::try_from(arg) else {
            return Ok(false);
        };
        let Some(&want_ty) = callee.tys.get(param) else {
            return Ok(false);
        };
        let Some(&has_ty) = view.tys.get(arg_idx) else {
            return Ok(false);
        };
        // A call consumes the argument once. Substituting Uninit for the
        // parameter would let each callee use choose different bits.
        if view.op(arg_idx) == Op::Uninit {
            return Ok(false);
        }
        let (want, has) = (Ty(want_ty), Ty(has_ty));
        if want != has || want.compound_row().is_some() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// A direct call replaced by at most one literal cannot grow its caller.
fn trivial_growth(body: View<'_>) -> u64 {
    if empty_return(body).is_some() { 0 } else { crate::size64(body.len()) }
}

/// The callee of the call `at` of node `n`, if the trivial site is inlined.
fn candidate_trivial<'a, 'v, A: Allocator + Copy>(
    nodes: &[Node<'v>],
    n: u32,
    at: usize,
    bodies: &'v dyn Bodies,
    bound: Bound,
    used: u64,
    unprojected: &mut Option<GuardedVec<'a, bool>>,
    summaries: &mut Map<BodyId, FnSummary, FixedState, A>,
    alloc: &A,
    grant: Alloc<'a>,
) -> Result<Option<(BodyId, View<'v>, FnSummary)>, InlineError> {
    let Ok(n_idx) = usize::try_from(n) else {
        return Ok(None);
    };
    let Some(&caller) = nodes.get(n_idx) else {
        return Ok(None);
    };
    let Some(&root_node) = nodes.first() else {
        return Ok(None);
    };
    let view = caller.view;
    let Some(cs) = call_site(view, at) else {
        return Ok(None);
    };
    let Some((id, callee)) = bodies.callee(caller.id, cs.reference) else {
        return Ok(None);
    };
    let root = root_node.view;
    if callee.head.ptr_bits != root.head.ptr_bits {
        return Err(InlineError::Refused {
            inst: at,
            what: "a callee of another pointer width than its caller",
        });
    }
    if caller.depth >= bound.depth {
        return Ok(None);
    }
    let callee_len = trivial_growth(callee);
    if used.saturating_add(callee_len) > u64::from(bound.growth) {
        return Ok(None);
    }
    let summary = summary_of(id, callee, summaries, alloc)?;
    if summary.inline_attr != Inline::Always
        && (summary.inline_attr == Inline::Never || summary.insts > bound.insts || summary.has_loops)
        && callee_len != 0
    {
        return Ok(None);
    }
    if summary.has_forbidden_ops || !summary.has_return {
        return Ok(None);
    }
    if !check_legal(nodes, n, at, cs, id, callee, || {
        unprojected.get_or_insert_with(|| unprojected_uses(view, grant)).get(at) == Some(&false)
    })? {
        return Ok(None);
    }
    Ok(Some((id, callee, summary)))
}

/// The trivial inlining tree, in the output's layout order (preorder): node 0 is the root.
fn plan_trivial<'a, 'v, A: Allocator + Copy>(
    view: View<'v>,
    root: BodyId,
    bodies: &'v dyn Bodies,
    bound: Bound,
    summaries: &mut Map<BodyId, FnSummary, FixedState, A>,
    alloc: &A,
    grant: Alloc<'a>,
) -> Result<(GuardedVec<'a, Node<'v>>, Map<(u32, usize), u32, FixedState, A>), InlineError> {
    verify::verify_in(view, alloc).map_err(InlineError::Verify)?;
    let mut nodes = guard_vec(cap::Vec::new(), grant);
    let mut children: Map<(u32, usize), u32, FixedState, A> = new_map(alloc);
    nodes.push(Node {
        id: root,
        view,
        parent: NONE,
        site: 0,
        depth: 0,
        loop_depth: 0,
        site_weight: 0,
        invoke_unwind_kind: None,
        in_cleanup: false,
    });
    // Only non-root frames have a callee summary, needed once when that frame closes.
    let mut stack = guard_vec(cap::Vec::new(), grant);
    stack.push((0u32, 0usize, None, cleanup_blocks(view, grant)?, None));
    let mut used = 0u64;
    while let Some(top) = stack.last_mut() {
        let (n, at) = (top.0, top.1);
        let Ok(node_idx) = usize::try_from(n) else { return Err(too_large("inlined bodies")) };
        let caller = nodes.get(node_idx).ok_or(InlineError::Refused {
            inst: at,
            what: "caller missing from the trivial inline plan",
        })?;
        let body = caller.view;
        if at == body.len() {
            let callee_summary = top.4;
            let _finished = stack.pop();
            if let Some(summary) = callee_summary {
                if !closed_with(body, summary, n, &children)? {
                    for node in nodes.iter().skip(node_idx) {
                        used = used.checked_sub(trivial_growth(node.view)).ok_or(InlineError::Refused {
                            inst: at, what: "inconsistent trivial inline growth",
                        })?;
                        let _removed = children.remove(&(node.parent, node.site));
                    }
                    nodes.truncate(node_idx);
                }
            }
            continue;
        }
        top.1 = at + 1;
        if body.op(at) != Op::Call {
            continue;
        }
        if let Some((id, callee, summary)) =
            candidate_trivial(&nodes, n, at, bodies, bound, used, &mut top.2, summaries, alloc, grant)?
        {
            // With no intervening invoke, the entire splice inherits cleanup semantics.
            let in_cleanup = if caller.in_cleanup || top.3.is_empty() {
                caller.in_cleanup
            } else {
                block_of_inst(body, at)
                    .and_then(|block| usize::try_from(block).ok())
                    .and_then(|block| top.3.get(block))
                    .copied()
                    .ok_or(InlineError::Refused { inst: at, what: "call outside the cleanup block map" })?
            };
            if in_cleanup && has_inner_eh(callee) {
                continue;
            }
            let child = row(nodes.len(), "inlined bodies")?;
            used = used.checked_add(trivial_growth(callee)).ok_or_else(|| too_large("inline growth"))?;
            let depth = caller.depth.checked_add(1).ok_or_else(|| too_large("inline depth"))?;
            nodes.push(Node {
                id,
                view: callee,
                parent: n,
                site: at,
                depth,
                loop_depth: 0,
                site_weight: 0,
                invoke_unwind_kind: None,
                in_cleanup,
            });
            let _previous = children.insert((n, at), child);
            stack.push((child, 0, None, cleanup_blocks(callee, grant)?, Some(summary)));
        }
    }
    Ok((nodes, children))
}

#[derive(Clone, Copy)]
struct BlockLoop {
    depth: u8,
    /// First block of a chain of unconditional jumps into single-predecessor blocks.
    run: u32,
}

/// Compute natural loop depth and co-execution runs on the original CFG. Planning
/// precedes emission, so splitting a block for a splice cannot split its run.
fn block_loops<'a>(
    view: View<'_>,
    inherited: u8,
    grant: Alloc<'a>,
) -> Result<GuardedVec<'a, BlockLoop>, InlineError> {
    let blocks = view.blocks();
    let mut loops = guard_filled(blocks, BlockLoop { depth: inherited, run: 0 }, grant);
    if blocks <= 1 {
        return Ok(loops);
    }
    let invalid = || InlineError::Refused { inst: 0, what: "invalid inline loop graph" };
    let offsets = blocks.checked_add(1).ok_or_else(invalid)?;
    let mut edges = guard_vec(cap::Vec::new(), grant);
    let mut succ_starts = scratch_vec(offsets, grant);
    let mut any_back = false;
    for (b, info) in loops.iter_mut().enumerate() {
        let source = row(b, "inline loop blocks")?;
        info.run = source;
        succ_starts.push(edges.len());
        let term = view.terminator(Block(source));
        let mut valid = true;
        each_successor(view, term, &mut |to| {
            valid &= index(to) < blocks;
            any_back |= to <= source;
            edges.push((source, to));
        })?;
        if !valid {
            return Err(InlineError::Refused { inst: term, what: "invalid inline loop successor" });
        }
    }
    succ_starts.push(edges.len());
    if !any_back && inherited == 0 {
        return Ok(loops);
    }

    // Build reverse adjacency (predecessors) in CSR.
    let mut pred_starts = guard_filled(offsets, 0usize, grant);
    for &(_, to) in edges.iter() {
        *pred_starts.get_mut(index(to) + 1).ok_or_else(invalid)? += 1;
    }
    let mut total = 0usize;
    for count in pred_starts.iter_mut() {
        total = total.checked_add(*count).ok_or_else(invalid)?;
        *count = total;
    }
    let mut pred_fill = guard_filled(blocks, 0usize, grant);
    let mut preds = guard_filled(edges.len(), 0u32, grant);
    for &(from, to) in edges.iter() {
        let t = index(to);
        let fill = pred_fill.get_mut(t).ok_or_else(invalid)?;
        let pos = pred_starts.get(t).ok_or_else(invalid)?.checked_add(*fill).ok_or_else(invalid)?;
        *preds.get_mut(pos).ok_or_else(invalid)? = from;
        *fill += 1;
    }

    // Iterative DFS from block 0 to find back-edges `(u -> h)` where `h` is on stack.
    let mut state = guard_filled(blocks, 0u8, grant); // 0=unvisited, 1=on-stack, 2=done
    let mut dfs = scratch_vec::<(u32, usize)>(blocks, grant);
    let mut back_edges = guard_vec(cap::Vec::new(), grant);
    *state.first_mut().ok_or_else(invalid)? = 1;
    dfs.push((0, 0));
    while let Some(top) = dfs.last_mut() {
        let b = index(top.0);
        if top.1 < *succ_starts.get(b + 1).ok_or_else(invalid)? {
            let to = edges.get(top.1).ok_or_else(invalid)?.1;
            top.1 += 1;
            let t = index(to);
            let target = state.get_mut(t).ok_or_else(invalid)?;
            match *target {
                0 => {
                    // A jump target post-dominates its source, and the source is the
                    // only way into its target. Neither branches nor joins qualify.
                    if pred_fill.get(t) == Some(&1) && view.op(view.terminator(Block(top.0))) == Op::Jump {
                        let run = loops.get(b).ok_or_else(invalid)?.run;
                        loops.get_mut(t).ok_or_else(invalid)?.run = run;
                    }
                    *target = 1;
                    dfs.push((to, *succ_starts.get(t).ok_or_else(invalid)?));
                }
                1 => back_edges.push((top.0, to)),
                _ => {}
            }
        } else {
            *state.get_mut(b).ok_or_else(invalid)? = 2;
            let _finished = dfs.pop();
        }
    }
    if back_edges.is_empty() {
        return Ok(loops);
    }

    // Group back-edges by header `h` (sorted deterministically) and mark each natural loop once.
    back_edges.sort_unstable_by_key(|&(u, h)| (h, u));
    let mut seen_stamp = guard_filled(blocks, 0u32, grant);
    let mut mark = |block: u32, stamp: u32| -> Result<bool, InlineError> {
        let seen = seen_stamp.get_mut(index(block)).ok_or_else(invalid)?;
        if *seen == stamp {
            return Ok(false);
        }
        *seen = stamp;
        let info = loops.get_mut(index(block)).ok_or_else(invalid)?;
        info.depth = info.depth.saturating_add(1);
        Ok(true)
    };
    let mut work = scratch_vec(blocks, grant);
    let mut pending = back_edges.iter().copied().peekable();
    while let Some(&(_, header)) = pending.peek() {
        let stamp = header.checked_add(1).ok_or_else(invalid)?;
        mark(header, stamp)?;
        while let Some((tail, _)) = pending.next_if(|&(_, h)| h == header) {
            if mark(tail, stamp)? {
                work.push(tail);
            }
        }
        while let Some(x) = work.pop() {
            let xs = index(x);
            let start = *pred_starts.get(xs).ok_or_else(invalid)?;
            let end = *pred_starts.get(xs + 1).ok_or_else(invalid)?;
            for &p in preds.get(start..end).ok_or_else(invalid)? {
                if mark(p, stamp)? {
                    work.push(p);
                }
            }
        }
    }
    Ok(loops)
}

/// Allocator-aware deterministic binary max-heap (zero global-heap allocations).
struct MaxHeap<'a, T> {
    data: GuardedVec<'a, T>,
}

impl<'a, T: Ord> MaxHeap<'a, T> {
    fn new_in(grant: Alloc<'a>) -> Self {
        Self { data: guard_vec(cap::Vec::new(), grant) }
    }

    fn push(&mut self, item: T) {
        let mut idx = self.data.len();
        self.data.push(item);
        while idx > 0 {
            let parent = (idx - 1) / 2;
            if self.data.get(idx).zip(self.data.get(parent)).is_some_and(|(a, b)| a > b) {
                self.data.swap(idx, parent);
                idx = parent;
            } else {
                break;
            }
        }
    }

    fn pop(&mut self) -> Option<T> {
        if self.data.is_empty() {
            return None;
        }
        let last = self.data.len() - 1;
        self.data.swap(0, last);
        let top = self.data.pop();
        let len = self.data.len();
        let mut idx = 0usize;
        while idx < len / 2 {
            let left = 2 * idx + 1;
            let right = left + 1;
            let mut largest = idx;
            if self.data.get(left)? > self.data.get(largest)? {
                largest = left;
            }
            if right < len && self.data.get(right)? > self.data.get(largest)? {
                largest = right;
            }
            if largest == idx {
                break;
            }
            self.data.swap(idx, largest);
            idx = largest;
        }
        top
    }
}

/// One candidate call site in [`plan_guided`]'s priority worklist.
struct SiteCandidate<'v> {
    callee_view: View<'v>,
    callee_summary: FnSummary,
    score: u64,
    site_weight: u64,
    /// Position of the enclosing top-level call site in root (layout-order tie-breaker).
    root_site: u32,
    site: u32,
    parent: u32,
    run: u32,
    callee_id: BodyId,
    always: bool,
    eliminate: bool,
    depth: u8,
    loop_depth: u8,
    invoke_unwind_kind: Option<BlockKind>,
    in_cleanup: bool,
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<SiteCandidate<'static>>() <= 720);

impl PartialEq for SiteCandidate<'_> {
    fn eq(&self, other: &Self) -> bool {
        (self.always, self.score, self.root_site, self.depth, self.parent, self.site)
            == (other.always, other.score, other.root_site, other.depth, other.parent, other.site)
    }
}

impl Eq for SiteCandidate<'_> {}

impl PartialOrd for SiteCandidate<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SiteCandidate<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        // Max-heap: higher `always` and `score` win; ties broken deterministically by
        // earlier `(root_site, depth, parent, site)` (smaller wins).
        self.always
            .cmp(&other.always)
            .then_with(|| self.score.cmp(&other.score))
            .then_with(|| other.root_site.cmp(&self.root_site))
            .then_with(|| other.depth.cmp(&self.depth))
            .then_with(|| other.parent.cmp(&self.parent))
            .then_with(|| other.site.cmp(&self.site))
    }
}

/// Scans node `n`'s blocks and pushes all policy-eligible call/invoke sites onto `heap`.
#[expect(clippy::too_many_arguments)]
fn enqueue_sites<'v, A: Allocator + Copy>(
    nodes: &[Node<'v>],
    n: u32,
    root_site_for_node: u32,
    bodies: &'v dyn Bodies,
    weights: &dyn SiteWeights,
    policy: InlinePolicy,
    base: Option<&dyn SummaryLookup>,
    summaries: &mut Map<BodyId, FnSummary, FixedState, A>,
    heap: &mut MaxHeap<'_, SiteCandidate<'v>>,
    alloc: &A,
    grant: Alloc<'_>,
) -> Result<(), InlineError> {
    let Ok(n_idx) = usize::try_from(n) else {
        return Ok(());
    };
    let Some(&caller) = nodes.get(n_idx) else {
        return Ok(());
    };
    let Some(&root_node) = nodes.first() else {
        return Ok(());
    };
    if caller.depth >= policy.max_depth || root_node.view.len() >= MAX_CALLER_INSTS
        || root_node.view.blocks() >= MAX_CALLER_BLOCKS
    {
        return Ok(());
    }
    let view = caller.view;
    let loops = block_loops(view, caller.loop_depth, grant)?;
    let cleanup = cleanup_blocks(view, grant)?;
    let mut unprojected = None;
    let blocks = view.blocks();
    for b in 0..blocks {
        let block = Block(row(b, "inline loop blocks")?);
        let block_kind = view.block_kind(block);
        let in_cleanup = (caller.invoke_unwind_kind.is_none() && caller.in_cleanup) || cleanup.get(b).copied().unwrap_or(false);
        let BlockLoop { depth: loop_depth, run } = *loops.get(b).ok_or_else(|| InlineError::Refused {
            inst: view.terminator(block), what: "missing inline loop metadata",
        })?;
        for at in view.block(block) {
            let Some(cs) = call_site(view, at) else {
                continue;
            };
            let invoke_unwind_kind = cs.invoke.map(|&[_, unwind]| view.block_kind(Block(unwind)));
            let Some((id, callee)) = bodies.callee(caller.id, cs.reference) else {
                continue;
            };
            let root = root_node.view;
            if callee.head.ptr_bits != root.head.ptr_bits {
                return Err(InlineError::Refused {
                    inst: at,
                    what: "a callee of another pointer width than its caller",
                });
            }
            // Bodies::callee identifies the body this direct edge runs. A symbol
            // name, an indirect profile or an unresolved external is insufficient.
            let eliminate = invoke_unwind_kind.is_none() && empty_return(callee).is_some();
            if !eliminate && !policy.admits_body(callee) {
                continue;
            }
            let summary = summary_of_with_base(id, callee, base, summaries, alloc)?;
            if (summary.inline_attr == Inline::Never && !eliminate)
                || summary.has_forbidden_ops
                || !summary.has_return
            {
                continue;
            }
            if in_cleanup && has_inner_eh(callee) {
                continue;
            }
            let always = eliminate || summary.inline_attr == Inline::Always;
            if !always {
                // Strong refusal for cold/landing call sites and `#[cold]` callees.
                if block_kind != BlockKind::Normal || summary.is_cold {
                    continue;
                }
                if !policy.allow_loops && summary.has_loops {
                    continue;
                }
            }
            if !check_legal(nodes, n, at, cs, id, callee, || {
                unprojected.get_or_insert_with(|| unprojected_uses(view, grant)).get(at) == Some(&false)
            })? {
                continue;
            }

            // Specialization bonuses from call-site arguments.
            let mut const_hits = 0u64;
            let mut sroa_hits = 0u64;
            let mut devirt_hits = 0u64;
            for (k, &arg) in cs.args.iter().enumerate() {
                let Ok(arg_idx) = usize::try_from(arg) else {
                    continue;
                };
                if arg_idx >= view.len() {
                    continue;
                }
                let arg_op = view.op(arg_idx);
                if k < 64 {
                    let bit = 1u64 << k;
                    if (summary.const_param_mask & bit) != 0
                        && matches!(
                            arg_op,
                            Op::Iconst
                                | Op::IconstWide
                                | Op::Fconst
                                | Op::FconstWide
                                | Op::Null
                        )
                    {
                        const_hits += 1;
                    }
                    let is_slot_ptr = arg_op == Op::SlotAddr
                        || (arg_op == Op::PtrAdd
                            && view
                                .data
                                .get(arg_idx)
                                .and_then(|&d| usize::try_from(d).ok())
                                .and_then(|start| view.extra.get(start))
                                .and_then(|&base| usize::try_from(base).ok())
                                .is_some_and(|base_idx| {
                                    base_idx < view.len() && view.op(base_idx) == Op::SlotAddr
                                }));
                    if (summary.sroa_ptr_param_mask & bit) != 0 && is_slot_ptr {
                        sroa_hits += 1;
                    }
                }
                if arg_op == Op::FuncAddr {
                    devirt_hits += 1;
                }
            }

            let base_cost = u64::from(summary.insts)
                + if summary.has_loops && !always { 16 } else { 0 };
            let at_u32 = row(at, "inline call sites")?;
            let own_weight = weights.weight(caller.id, at_u32);
            let site_weight = if n == 0 {
                own_weight
            } else {
                own_weight.max(caller.site_weight)
            };
            if !always {
                let mut threshold = u64::from(policy.cost_threshold);
                if summary.inline_attr == Inline::Hint {
                    threshold = threshold.saturating_mul(2);
                }
                let is_hot =
                    site_weight >= policy.hot_weight_threshold || loop_depth > 0;
                if is_hot {
                    threshold = threshold.saturating_mul(u64::from(policy.hot_multiplier.max(1)));
                }
                if loop_depth > 1 {
                    threshold = threshold.saturating_add(
                        u64::from(policy.cost_threshold)
                            .saturating_mul(u64::from(loop_depth - 1)),
                    );
                }
                threshold = threshold
                    .saturating_add(const_hits.saturating_mul(16))
                    .saturating_add(sroa_hits.saturating_mul(24))
                    .saturating_add(devirt_hits.saturating_mul(20));
                if base_cost > threshold {
                    continue;
                }
            }

            // Priority score: monotonic in PGO weight, loop depth, hints, specialization, and inverse size.
            let w = site_weight.saturating_add(1).min(1u64 << 36);
            let loop_mult = 1u64 << loop_depth.min(6);
            let hint_mult = if summary.inline_attr == Inline::Hint { 2u64 } else { 1u64 };
            let spec_pct = 100u64
                + const_hits.saturating_mul(40)
                + sroa_hits.saturating_mul(60)
                + devirt_hits.saturating_mul(50);
            let score = w
                .saturating_mul(loop_mult)
                .saturating_mul(hint_mult)
                .saturating_mul(spec_pct)
                / base_cost.max(1);

            let root_site = if n == 0 { at_u32 } else { root_site_for_node };
            heap.push(SiteCandidate {
                always,
                eliminate,
                score,
                root_site,
                depth: caller.depth.saturating_add(1),
                loop_depth,
                run,
                site_weight,
                invoke_unwind_kind,
                in_cleanup,
                parent: n,
                site: at_u32,
                callee_id: id,
                callee_view: callee,
                callee_summary: summary,
            });
        }
    }
    Ok(())
}

const HOT_COPY_LIMIT: usize = 4;

/// At most four copies can start distinct runs. Later copies must share a
/// loop run with one of those first four, so the history stays bounded.
#[derive(Default)]
struct ExpensiveCopies {
    count: usize,
    runs: [(u32, u32); HOT_COPY_LIMIT],
}

/// Priority-scored planning for [`inline_guided`], canonicalized into DFS preorder for [`emit`].
#[expect(clippy::too_many_arguments)]
fn plan_guided<'a, 'v, A: Allocator + Copy>(
    view: View<'v>,
    root: BodyId,
    bodies: &'v dyn Bodies,
    weights: &dyn SiteWeights,
    policy: InlinePolicy,
    base: Option<&dyn SummaryLookup>,
    summaries: &mut Map<BodyId, FnSummary, FixedState, A>,
    alloc: &A,
    grant: Alloc<'a>,
) -> Result<(GuardedVec<'a, Node<'v>>, Map<(u32, usize), u32, FixedState, A>), InlineError> {
    verify::verify_in(view, alloc).map_err(InlineError::Verify)?;
    let mut raw_nodes = guard_vec(cap::Vec::new(), grant);
    let mut raw_summaries = guard_vec(cap::Vec::<Option<FnSummary>>::new(), grant);
    let mut raw_children: Map<(u32, usize), u32, FixedState, A> = new_map(alloc);
    raw_nodes.push(Node {
        id: root,
        view,
        parent: NONE,
        site: 0,
        depth: 0,
        loop_depth: 0,
        site_weight: 0,
        invoke_unwind_kind: None,
        in_cleanup: false,
    });
    raw_summaries.push(None);

    let mut heap = MaxHeap::new_in(grant);
    enqueue_sites(&raw_nodes, 0, 0, bodies, weights, policy, base, summaries, &mut heap, alloc, grant)?;

    let invalid = || InlineError::Refused { inst: 0, what: "invalid inline planning index" };
    let Ok(mut remaining) = usize::try_from(policy.max_growth) else { return Err(invalid()) };
    let mut repeats: Map<BodyId, ExpensiveCopies, FixedState, A> = new_map(alloc);
    let mut insts = view.len();
    let mut blocks = view.blocks();
    while let Some(cand) = heap.pop() {
        let body = cand.callee_view;
        // In large roots the call sequence and argument setup often cost
        // as much as a tiny body. Keep explicit small-root PGO budgets precise.
        let charge = if cand.always {
            0
        } else if view.len() >= 1024 && tiny_body(body) {
            1
        } else {
            body.len()
        };
        if charge > remaining {
            continue;
        }
        // Calls and returns become jumps. Reserve continuation params, a
        // normal jump and split landing pad per invoke, and private byval
        // copies. A residual call under an inherited unwind can split a block.
        let sig = body.sig(SigId(body.head.sig));
        let copies = sig.params.iter().filter(|p| p.kind == ParamKind::Byval.to_byte()).count();
        let is_invoke = cand.invoke_unwind_kind.is_some();
        let invoke = usize::from(is_invoke);
        let added = if cand.eliminate {
            // A literal replaces the call in place, and void removes it entirely.
            0
        } else {
            body.len().checked_sub(sig.params.len())
                .and_then(|n| n.checked_add(sig.rets.len()))
                .and_then(|n| n.checked_add(3 * (invoke + copies)))
                .ok_or_else(invalid)?
        };
        if added > MAX_CALLER_INSTS.saturating_sub(insts) {
            continue;
        }
        // Only a surviving unwind target can turn a plain call into an
        // invoke. A plain call on a cleanup path stops inheritance.
        let mut inherited = is_invoke;
        let mut parent = cand.parent;
        if !cand.in_cleanup {
            while !inherited && parent != 0 {
                let ancestor = raw_nodes.get(index(parent)).ok_or_else(invalid)?;
                inherited = ancestor.invoke_unwind_kind.is_some();
                if ancestor.in_cleanup {
                    break;
                }
                parent = ancestor.parent;
            }
        }
        let splits = if inherited {
            body.ops.iter().filter(|&&op| op == Op::Call.to_byte() || op == Op::CallIndirect.to_byte()).count()
        } else {
            0
        };
        let added_blocks = if cand.eliminate {
            0
        } else {
            body.blocks().checked_add(1 + invoke)
                .and_then(|n| n.checked_add(splits))
                .ok_or_else(invalid)?
        };
        if added_blocks > MAX_CALLER_BLOCKS.saturating_sub(blocks) {
            continue;
        }
        if !cand.always && !tiny_body(body) {
            let taken = repeats.entry(cand.callee_id).or_default();
            // Loop depth boosts the score, but only profile heat raises the cap.
            let limit = if cand.site_weight >= policy.hot_weight_threshold { HOT_COPY_LIMIT } else { 2 };
            // Parent distinguishes identical block numbers in different splices.
            let run = (cand.parent, cand.run);
            let runs = taken.runs.get(..taken.count).ok_or_else(invalid)?;
            if taken.count >= limit && (cand.loop_depth == 0 || !runs.contains(&run)) {
                continue;
            }
            if taken.count < HOT_COPY_LIMIT {
                *taken.runs.get_mut(taken.count).ok_or_else(invalid)? = run;
                taken.count += 1;
            }
        }
        let child = row(raw_nodes.len(), "inlined bodies")?;
        remaining -= charge;
        insts += added;
        blocks += added_blocks;
        let site = index(cand.site);
        raw_nodes.push(Node {
            id: cand.callee_id,
            view: cand.callee_view,
            parent: cand.parent,
            site,
            depth: cand.depth,
            loop_depth: cand.loop_depth,
            site_weight: cand.site_weight,
            invoke_unwind_kind: cand.invoke_unwind_kind,
            in_cleanup: cand.in_cleanup,
        });
        raw_summaries.push(Some(cand.callee_summary));
        let _previous = raw_children.insert((cand.parent, site), child);
        if cand.eliminate {
            continue;
        }
        enqueue_sites(
            &raw_nodes,
            child,
            cand.root_site,
            bodies,
            weights,
            policy,
            base,
            summaries,
            &mut heap,
            alloc,
            grant,
        )?;
    }

    // Bottom-up pruning in reverse creation order (every child has index > parent):
    // - when `allow_external_refs` is false, prune open subtrees;
    // - for `Op::Invoke` targeting `BlockKind::Catch | BlockKind::Terminate`, prune only if the
    //   subtree retains an inner `Invoke`/`InvokeIndirect`/`Resume` that would shadow the outer
    //   `Catch`/`Terminate` LSDA action during DWARF Phase 1 (plain `Call`/`CallIndirect` rewrite
    //   directly to `Invoke`/`InvokeIndirect` targeting the `Catch`/`Terminate` pad and stay!);
    // - for `Op::Invoke` targeting `BlockKind::Cleanup`, ALL unwinding callees are kept and
    //   inlined (rewriting inner `Call`/`CallIndirect` -> `Invoke`/`InvokeIndirect` and inner
    //   `Resume` -> `Jump` to the split cleanup body);
    // - a plain cleanup call cannot acquire a handler or resume through a spliced child.
    let needs_eh_prune = raw_nodes.iter().skip(1).any(|node| {
        matches!(node.invoke_unwind_kind, Some(BlockKind::Catch | BlockKind::Terminate))
            || (node.invoke_unwind_kind.is_none() && node.in_cleanup)
    });
    let mut alive = guard_filled(raw_nodes.len(), true, grant);
    if (!policy.allow_external_refs || needs_eh_prune) && raw_nodes.len() > 1 {
        let mut node_eh = guard_filled(raw_nodes.len(), ResidualEh::default(), grant);
        for i in (1..raw_nodes.len()).rev() {
            if !*alive.get(i).ok_or_else(invalid)? {
                continue;
            }
            let node = *raw_nodes.get(i).ok_or_else(invalid)?;
            let i_u32 = row(i, "inlined bodies")?;
            let mut keep = true;
            if !policy.allow_external_refs {
                if let Some(Some(summary)) = raw_summaries.get(i).copied() {
                    if !closed_with(node.view, summary, i_u32, &raw_children)? {
                        keep = false;
                    }
                } else {
                    keep = false;
                }
            }
            if needs_eh_prune {
                let cleanup = cleanup_blocks(node.view, grant)?;
                let eh = residual_eh_with(node.view, i_u32, &raw_children, &node_eh, &cleanup);
                *node_eh.get_mut(i).ok_or_else(invalid)? = eh;
                if matches!(node.invoke_unwind_kind, Some(BlockKind::Catch | BlockKind::Terminate))
                    && eh.has_inner_eh
                {
                    keep = false;
                }
                if node.invoke_unwind_kind.is_none() && node.in_cleanup && (eh.has_resume || eh.has_inner_eh) {
                    keep = false;
                }
            }
            if !keep {
                *alive.get_mut(i).ok_or_else(invalid)? = false;
                *node_eh.get_mut(i).ok_or_else(invalid)? =
                    ResidualEh { may_unwind: true, has_inner_eh: true, has_resume: true };
                let _removed = raw_children.remove(&(node.parent, node.site));
            }
        }
        // Propagate dead parents downward.
        for i in 1..raw_nodes.len() {
            let parent = index(raw_nodes.get(i).ok_or_else(invalid)?.parent);
            let parent_alive = *alive.get(parent).ok_or_else(invalid)?;
            *alive.get_mut(i).ok_or_else(invalid)? &= parent_alive;
        }
    }

    // Canonicalize surviving nodes into DFS preorder (children sorted by `site` ascending)
    // so `emit` visits every frame in exact layout order.
    let mut adj = scratch_vec::<GuardedVec<'_, (usize, u32)>>(raw_nodes.len(), grant);
    for _ in 0..raw_nodes.len() {
        adj.push(guard_vec(cap::Vec::new(), grant));
    }
    for i in 1..raw_nodes.len() {
        if *alive.get(i).ok_or_else(invalid)? {
            let node = raw_nodes.get(i).ok_or_else(invalid)?;
            adj.get_mut(index(node.parent)).ok_or_else(invalid)?
                .push((node.site, row(i, "inlined bodies")?));
        }
    }
    for list in adj.iter_mut() {
        list.sort_unstable_by_key(|&(site, _)| site);
    }

    let mut ordered = scratch_vec(raw_nodes.len(), grant);
    let mut children: Map<(u32, usize), u32, FixedState, A> = new_map(alloc);
    let mut stack = scratch_vec::<(u32, u32)>(raw_nodes.len(), grant);
    // Stack holds `(raw_idx, new_parent_idx)`.
    stack.push((0, NONE));
    while let Some((raw_idx, new_parent)) = stack.pop() {
        let new_idx = row(ordered.len(), "inlined bodies")?;
        let mut node = *raw_nodes.get(index(raw_idx)).ok_or_else(invalid)?;
        node.parent = new_parent;
        ordered.push(node);
        if new_parent != NONE {
            let _previous = children.insert((new_parent, node.site), new_idx);
        }
        // Push children in reverse site order so pop yields ascending site order (DFS preorder).
        for &(_, child_raw) in adj.get(index(raw_idx)).ok_or_else(invalid)?.iter().rev() {
            stack.push((child_raw, new_idx));
        }
    }
    Ok((ordered, children))
}

/// What a fixup names: a value or block of its frame's body, its frame's continuation, or the
/// non-landing body block split off a landing pad targeted by inlined `Op::Resume` jumps.
#[derive(Clone, Copy)]
enum Fix {
    Value,
    Block,
    Cont,
    ResumeBody,
}

/// Enclosing unwind landing pad inherited by an inlined frame (from the nearest ancestor
/// `Op::Invoke` site not separated by a cleanup-path call).
#[derive(Clone, Copy)]
struct UnwindTarget {
    frame: u32,
    block: u32,
}

/// A word of the output to set once every block is copied: `data[place]` if `in_data`, else
/// `extra[place]`, holding the body's own number until then.
#[derive(Clone, Copy)]
struct Fixup {
    place: u32,
    in_data: bool,
    frame: u32,
    fix: Fix,
}

/// One node as the output has it. Frame `k` is node `k`.
struct Frame<'a> {
    /// Whether this is the root, whose tables are the output's.
    root: bool,
    /// Per value of the body: its value here.
    values: GuardedVec<'a, u32>,
    /// Per block of the body: its block here.
    blocks: GuardedVec<'a, u32>,
    /// Per landing block split for inlined `Op::Resume` jumps: its `BlockKind::Cold` body block
    /// (empty when no `Op::Resume` targets any landing pad in this frame).
    resume_bodies: GuardedVec<'a, u32>,
    /// The block the body's returns jump to.
    cont: u32,
    /// Continuation block parameters created for multi-return callees (`rets.len() >= 2`).
    cont_params: [u32; MAX_MULTI_RET],
    /// Whether debug locations from this frame are dropped (e.g., spliced at a `loc == 0` site).
    drop_locs: bool,
    slot_off: u32,
    span_off: u32,
    range_off: u32,
    mem_off: u32,
    /// Per row of the body's tables: its row here, [`NONE`] until first named.
    refs: GuardedVec<'a, u32>,
    sigs: GuardedVec<'a, u32>,
    intrinsics: GuardedVec<'a, u32>,
}

/// Where the emission is in one frame: its body's block and next instruction.
#[derive(Clone, Copy)]
struct Cursor {
    frame: u32,
    block: u32,
    at: usize,
}

#[inline]
fn hash_val(v: impl Hash) -> u64 {
    let mut h = FixedState.build_hasher();
    v.hash(&mut h);
    h.finish()
}

/// O(1) expected-time table interning with exact equality check and collision fallback
/// (matching [`crate::builder::Builder`]'s `intern` pattern).
fn intern<A: Allocator + Copy>(
    map: &mut Map<u64, u32, FixedState, A>,
    hash: u64,
    rows: u32,
    same: impl Fn(u32) -> bool,
) -> Result<u32, u32> {
    match map.get(&hash) {
        Some(&r) if same(r) => Ok(r),
        Some(_) => (0..rows).find(|&r| same(r)).ok_or(rows),
        None => {
            let _previous = map.insert(hash, rows);
            Err(rows)
        }
    }
}

/// Resolves the semantic [`Target`] of a non-data reference in `body`, checking both
/// [`Bodies::target`] and (for `RefKind::Func`) [`Bodies::callee`].
fn resolve_semantic_target(
    bodies: &dyn Bodies,
    body: BodyId,
    reference: RefId,
    kind: RefKind,
) -> Option<Target> {
    if let Some(target) = bodies.target(body, reference) {
        return Some(target);
    }
    if kind == RefKind::Func {
        return bodies.callee(body, reference).map(|(callee_id, _)| Target::Func(callee_id));
    }
    None
}

struct Emit<'a, 'p, 'v, 'b, A: Allocator + Copy> {
    nodes: &'p [Node<'v>],
    children: &'p Map<(u32, usize), u32, FixedState, A>,
    bodies: &'b dyn Bodies,
    allow_external_refs: bool,
    out: Func<A>,
    frames: GuardedVec<'a, Frame<'a>>,
    /// Per frame: cleanup/terminate-reachable block flags (empty if the body has no cleanup blocks).
    frame_cleanup: GuardedVec<'a, GuardedVec<'a, bool>>,
    /// Per frame: enclosing unwind landing pad inherited from an ancestor `Op::Invoke` site.
    frame_unwind: GuardedVec<'a, Option<UnwindTarget>>,
    /// `(frame, block)` landing pads that must be split into `(landing -> Jump(cold_body))`
    /// because an inlined callee's `Op::Resume` jumps into them.
    needs_resume_body: Map<(u32, u32), (), FixedState, A>,
    /// Per frame: whether `needs_resume_body` names at least one landing block in that frame.
    frame_needs_resume_body: GuardedVec<'a, bool>,
    fixups: GuardedVec<'a, Fixup>,
    /// Deferred `Op::Project(spliced_multi_ret_call, k)` aliases: `(frame, proj_inst, child_frame, ret_idx)`.
    project_aliases: GuardedVec<'a, (u32, usize, u32, u8)>,
    /// O(1) interning tables for merged columns.
    compound_rows: Map<u64, u32, FixedState, A>,
    fact_rows: Map<ParamFactsRec, u32, FixedState, A>,
    sig_rows: Map<u64, u32, FixedState, A>,
    intrinsic_rows: Map<u64, u32, FixedState, A>,
    /// Evaluator allocation identity is the source body and its data row.
    data_ref_rows: Map<(BodyId, u32), u32, FixedState, A>,
    /// Deduplication for imported external refs by resolved `(ref_kind, Target)`.
    target_ref_rows: Map<(u32, Target), u32, FixedState, A>,
    /// Fallback deduplication for opaque external refs by `(source_body, source_ref)`.
    source_ref_rows: Map<(BodyId, RefId), u32, FixedState, A>,
    /// Next collision-free `place` per `RefKind` when appending imported external refs.
    next_place: [u32; 5],
    /// Newly imported external refs in deterministic order of creation.
    imported_refs: Vec<ImportedRef, A>,
    /// Whether the output's spans have scopes: as the root's do (all or none).
    scoped: bool,
    grant: Alloc<'a>,
}

/// Keep the last appended index strictly below the reserved NONE sentinel.
fn append_offset(current: usize, count: usize, table: &'static str) -> Result<u32, InlineError> {
    let start = row(current, table)?;
    start.checked_add(row(count, table)?).ok_or(too_large(table))?;
    Ok(start)
}

fn remap_range(range: u32, off: u32) -> Result<u32, InlineError> {
    match range {
        0 => Ok(0),
        r => r.checked_add(off).ok_or(too_large("ranges")),
    }
}

fn missing(inst: usize, what: &'static str) -> InlineError {
    InlineError::Refused { inst, what }
}

fn segment<T>(column: &[T], first: u32, len: usize) -> Option<&[T]> {
    column.get(index(first)..)?.get(..len)
}

impl<A: Allocator + Copy> Emit<'_, '_, '_, '_, A> {
    fn seed_interners(&mut self) -> Result<(), InlineError> {
        let out = &self.out;
        for (i, rec) in out.compounds.iter().enumerate() {
            let members = segment(&out.compound_tys, rec.first, index(rec.len)).ok_or(missing(0, "invalid compound_tys range"))?;
            let _row = self.compound_rows.entry(hash_val(members)).or_insert(row(i, "compounds")?);
        }
        for (i, &rec) in out.param_facts.iter().enumerate() {
            let _row = self.fact_rows.entry(rec).or_insert(row(i, "param_facts")?);
        }
        for (i, rec) in out.sigs.iter().enumerate() {
            let len = usize::from(rec.params) + usize::from(rec.rets);
            let params = segment(&out.sig_params, rec.first, len).ok_or(missing(0, "invalid sig_params range"))?;
            let h = hash_val((rec.conv, rec.bits, rec.params, rec.rets, params));
            let _row = self.sig_rows.entry(h).or_insert(row(i, "sigs")?);
        }
        for (i, rec) in out.intrinsics.iter().enumerate() {
            let name = segment(&out.names, rec.name_first, index(rec.name_len)).ok_or(missing(0, "invalid names range"))?;
            let h = hash_val((rec.sig, name));
            let _row = self.intrinsic_rows.entry(h).or_insert(row(i, "intrinsics")?);
        }
        let root_id = self.nodes.first().ok_or(missing(0, "missing root"))?.id;
        for (i, rec) in out.refs.iter().enumerate() {
            if let Some(kind) = RefKind::from_word(rec.kind) {
                let k_idx = index(rec.kind);
                let next = rec.place.saturating_add(1);
                let slot = self.next_place.get_mut(k_idx).ok_or(missing(0, "unknown reference kind"))?;
                *slot = (*slot).max(next);
                if kind != RefKind::Data && self.allow_external_refs {
                    if let Some(target) =
                        resolve_semantic_target(self.bodies, root_id, RefId(row(i, "refs")?), kind)
                    {
                        let _row = self.target_ref_rows.entry((rec.kind, target)).or_insert(row(i, "refs")?);
                    }
                }
            }
        }
        Ok(())
    }

    fn begin(&mut self, kind: BlockKind) -> Result<u32, InlineError> {
        let number = append_offset(self.out.block_starts.len(), 1, "blocks")?;
        let start = row(self.out.ops.len(), "instructions")?;
        self.out.block_starts.push(start);
        self.out.block_kinds.push(kind.to_byte());
        Ok(number)
    }

    fn raw(&mut self, op: Op, flags: u8, ty: Ty, data: u32, attrs: u32, loc: u32) -> Result<u32, InlineError> {
        let at = append_offset(self.out.ops.len(), 1, "instructions")?;
        self.out.ops.push(op.to_byte());
        self.out.flags.push(flags);
        self.out.tys.push(ty.0);
        self.out.data.push(data);
        self.out.attrs.push(attrs);
        self.out.locs.push(loc);
        Ok(at)
    }

    fn fix_extra(&mut self, frame: u32, fix: Fix, word: u32) -> Result<(), InlineError> {
        let place = append_offset(self.out.extra.len(), 1, "extra")?;
        self.fixups.push(Fixup { place, in_data: false, frame, fix });
        self.out.extra.push(word);
        Ok(())
    }

    fn loc(&self, frame: u32, loc: u32) -> Result<u32, InlineError> {
        let frame = self.frames.get(index(frame)).ok_or(missing(0, "missing location frame"))?;
        if loc == 0 || frame.drop_locs {
            return Ok(0);
        }
        loc.checked_add(frame.span_off).ok_or(too_large("spans"))
    }

    fn attrs(&self, frame: u32, attrs: u32) -> Result<u32, InlineError> {
        let frame = self.frames.get(index(frame)).ok_or(missing(0, "missing attributes frame"))?;
        if attrs == 0 {
            return Ok(0);
        }
        attrs.checked_add(frame.mem_off).ok_or(too_large("mem_attrs"))
    }

    fn slot(&self, frame: u32, slot: u32) -> Result<u32, InlineError> {
        let frame = self.frames.get(index(frame)).ok_or(missing(0, "missing slot frame"))?;
        slot.checked_add(frame.slot_off).ok_or(too_large("slots"))
    }

    /// The type `ty` of frame `frame`'s body, as the output names it: a compound by its
    /// members, found in O(1) or appended.
    fn ty(&mut self, frame: u32, ty: Ty) -> Result<Ty, InlineError> {
        let Some(compound) = ty.compound_row() else {
            return Ok(ty);
        };
        if self.frames.get(index(frame)).ok_or(missing(0, "missing inline frame"))?.root {
            return Ok(ty);
        }
        let view = self.nodes.get(index(frame)).ok_or(missing(0, "missing inline node"))?.view;
        let rec = *view.compounds.get(index(compound)).ok_or(missing(0, "missing compounds row"))?;
        let members = segment(view.compound_tys, rec.first, index(rec.len)).ok_or(missing(0, "invalid compound_tys range"))?;
        let rows = row(self.out.compounds.len(), "compounds")?;
        let hash = hash_val(members);
        let out = &mut self.out;
        let at = match intern(&mut self.compound_rows, hash, rows, |r| {
            let Some(it) = out.compounds.get(index(r)) else { return false };
            segment(&out.compound_tys, it.first, index(it.len)) == Some(members)
        }) {
            Ok(at) => at,
            Err(at) => {
                append_offset(out.compounds.len(), 1, "compounds")?;
                let first = append_offset(out.compound_tys.len(), members.len(), "compound_tys")?;
                out.compounds.push(CompoundRec { first, len: rec.len });
                out.compound_tys.extend_from_slice(members);
                at
            }
        };
        Ty::compound(at).ok_or(too_large("compounds"))
    }

    /// A row of `param_facts` of frame `frame`'s body (0, or 1 + a row), found in O(1) or appended.
    fn facts(&mut self, frame: u32, facts: u32) -> Result<u32, InlineError> {
        if facts == 0 {
            return Ok(0);
        }
        let view = self.nodes.get(index(frame)).ok_or(missing(0, "missing inline node"))?.view;
        let mut rec = *view.param_facts.get(index(facts) - 1).ok_or(missing(0, "missing param_facts row"))?;
        rec.range = remap_range(rec.range, self.frames.get(index(frame)).ok_or(missing(0, "missing inline frame"))?.range_off)?;
        let at = match self.fact_rows.get(&rec) {
            Some(&at) => at,
            None => {
                let at = append_offset(self.out.param_facts.len(), 1, "param_facts")?;
                self.out.param_facts.push(rec);
                let _previous = self.fact_rows.insert(rec, at);
                at
            }
        };
        at.checked_add(1).ok_or(too_large("param_facts"))
    }

    /// A signature of frame `frame`'s body, as the output names it: found in O(1) or appended.
    fn sig(&mut self, frame: u32, sig: u32) -> Result<u32, InlineError> {
        if self.frames.get(index(frame)).ok_or(missing(0, "missing inline frame"))?.root {
            return Ok(sig);
        }
        let cached = *self.frames.get(index(frame))
            .and_then(|f| f.sigs.get(index(sig))).ok_or(missing(0, "invalid frame sigs row"))?;
        if cached != NONE {
            return Ok(cached);
        }
        let view = self.nodes.get(index(frame)).ok_or(missing(0, "missing inline node"))?.view;
        let rec = *view.sigs.get(index(sig)).ok_or(missing(0, "missing sigs row"))?;
        let len = usize::from(rec.params) + usize::from(rec.rets);
        let source = segment(view.sig_params, rec.first, len).ok_or(missing(0, "invalid sig_params range"))?;
        let mut params = scratch_vec(len, self.grant);
        for param in source {
            let mut param = *param;
            param.ty = self.ty(frame, Ty(param.ty))?.0;
            param.facts = self.facts(frame, param.facts)?;
            params.push(param);
        }
        let rows = row(self.out.sigs.len(), "sigs")?;
        let hash = hash_val((rec.conv, rec.bits, rec.params, rec.rets, params.as_slice()));
        let out = &mut self.out;
        let at = match intern(&mut self.sig_rows, hash, rows, |r| {
            let Some(it) = out.sigs.get(index(r)) else { return false };
            it.conv == rec.conv
                && it.bits == rec.bits
                && it.params == rec.params
                && it.rets == rec.rets
                && segment(&out.sig_params, it.first, len) == Some(params.as_slice())
        }) {
            Ok(at) => at,
            Err(at) => {
                append_offset(out.sigs.len(), 1, "sigs")?;
                let first = append_offset(out.sig_params.len(), params.len(), "sig_params")?;
                out.sigs.push(SigRec { first, ..rec });
                out.sig_params.extend_from_slice(&params);
                at
            }
        };
        *self.frames.get_mut(index(frame))
            .and_then(|f| f.sigs.get_mut(index(sig))).ok_or(missing(0, "invalid frame sigs row"))? = at;
        Ok(at)
    }

    /// An intrinsic of frame `frame`'s body, as the output names it: found in O(1) or appended.
    fn intrinsic(&mut self, frame: u32, intrinsic: u32) -> Result<u32, InlineError> {
        if self.frames.get(index(frame)).ok_or(missing(0, "missing inline frame"))?.root {
            return Ok(intrinsic);
        }
        let cached = *self.frames.get(index(frame))
            .and_then(|f| f.intrinsics.get(index(intrinsic))).ok_or(missing(0, "invalid frame intrinsics row"))?;
        if cached != NONE {
            return Ok(cached);
        }
        let view = self.nodes.get(index(frame)).ok_or(missing(0, "missing inline node"))?.view;
        let rec = *view.intrinsics.get(index(intrinsic)).ok_or(missing(0, "missing intrinsics row"))?;
        let name = view.intrinsic_name(IntrinsicId(intrinsic));
        let sig = self.sig(frame, rec.sig)?;
        let rows = row(self.out.intrinsics.len(), "intrinsics")?;
        let hash = hash_val((sig, name));
        let out = &mut self.out;
        let at = match intern(&mut self.intrinsic_rows, hash, rows, |r| {
            let Some(it) = out.intrinsics.get(index(r)) else { return false };
            it.sig == sig && segment(&out.names, it.name_first, index(it.name_len)) == Some(name)
        }) {
            Ok(at) => at,
            Err(at) => {
                append_offset(out.intrinsics.len(), 1, "intrinsics")?;
                let name_first = append_offset(out.names.len(), name.len(), "names")?;
                out.intrinsics.push(IntrinsicRec { name_first, name_len: rec.name_len, sig });
                out.names.extend_from_slice(name);
                at
            }
        };
        *self.frames.get_mut(index(frame))
            .and_then(|f| f.intrinsics.get_mut(index(intrinsic))).ok_or(missing(0, "invalid frame intrinsics row"))? = at;
        Ok(at)
    }

    /// Resolves one reference of `frame`, pushing any nested `DataRelocRec` fixups onto
    /// `reloc_work` so `out.datas` always tiles `data_bytes`/`data_relocs`/`data_positions`
    /// in strict ascending row order (even for cyclic data relocations).
    fn resolve_ref_step(
        &mut self,
        frame: u32,
        reference: u32,
        inst: usize,
        reloc_work: &mut GuardedVec<'_, (usize, u32)>,
    ) -> Result<u32, InlineError> {
        if self.frames.get(index(frame)).ok_or(missing(0, "missing inline frame"))?.root {
            return Ok(reference);
        }
        let cached = *self.frames.get(index(frame))
            .and_then(|f| f.refs.get(index(reference))).ok_or(missing(0, "invalid frame refs row"))?;
        if cached != NONE {
            return Ok(cached);
        }
        let node = *self.nodes.get(index(frame)).ok_or(missing(0, "missing inline node"))?;
        let view = node.view;
        let rec = view.reference(RefId(reference));
        let Some(kind) = RefKind::from_word(rec.kind) else {
            return Err(InlineError::Refused { inst, what: "a reference of no known kind" });
        };

        if kind == RefKind::Data {
            let place = rec.place;
            // Copy each source row once even across repeated splices.
            if let Some(&at) = self.data_ref_rows.get(&(node.id, place)) {
                *self.frames.get_mut(index(frame))
                    .and_then(|f| f.refs.get_mut(index(reference))).ok_or(missing(0, "invalid frame refs row"))? = at;
                return Ok(at);
            }
            let data = *view.datas.get(index(place)).ok_or(missing(0, "missing data row"))?;
            if !self.allow_external_refs && (data.relocs_len != 0 || data.positions_len != 0) {
                return Err(InlineError::Refused {
                    inst,
                    what: "a spliced body's reference to relocated or positioned data",
                });
            }
            let bytes = view.data_bytes_of(DataId(place));
            let relocs = view.data_relocs_of(DataId(place));
            let positions = view.data_positions_of(DataId(place));
            let new_place = append_offset(self.out.datas.len(), 1, "datas")?;
            let bytes_first = append_offset(self.out.data_bytes.len(), bytes.len(), "data_bytes")?;
            let relocs_first = append_offset(self.out.data_relocs.len(), relocs.len(), "data_relocs")?;
            let positions_first = append_offset(self.out.data_positions.len(), positions.len(), "data_positions")?;
            self.out.datas.push(DataRec {
                bytes_first,
                bytes_len: data.bytes_len,
                relocs_first,
                relocs_len: data.relocs_len,
                align: data.align,
                positions_first,
                positions_len: data.positions_len,
            });
            self.out.data_bytes.extend_from_slice(bytes);
            for reloc in relocs {
                let out_reloc_idx = self.out.data_relocs.len();
                self.out.data_relocs.push(DataRelocRec {
                    addend: reloc.addend,
                    offset: reloc.offset,
                    target: 0, // Patched when `reloc_work` drains.
                });
                reloc_work.push((out_reloc_idx, reloc.target));
            }
            self.out.data_positions.extend_from_slice(positions);
            let at = append_offset(self.out.refs.len(), 1, "refs")?;
            self.out.refs.push(RefRec { place: new_place, kind: RefKind::Data.to_word() });
            let _previous = self.data_ref_rows.insert((node.id, place), at);
            *self.frames.get_mut(index(frame))
                .and_then(|f| f.refs.get_mut(index(reference))).ok_or(missing(0, "invalid frame refs row"))? = at;
            return Ok(at);
        }

        // External reference (`Func`, `Static`, `Tls`, `Vtable`).
        if !self.allow_external_refs {
            return Err(InlineError::Refused {
                inst,
                what: "a spliced body's reference to a function, static, thread-local, vtable or relocated data: its place is the callee's, which the caller's references cannot name",
            });
        }

        let source_ref = RefId(reference);
        let semantic = resolve_semantic_target(self.bodies, node.id, source_ref, kind);
        if let Some(&existing) = semantic.and_then(|target| self.target_ref_rows.get(&(rec.kind, target))) {
            *self.frames.get_mut(index(frame))
                .and_then(|f| f.refs.get_mut(index(reference))).ok_or(missing(0, "invalid frame refs row"))? = existing;
            return Ok(existing);
        }
        if let Some(&existing) = self.source_ref_rows.get(&(node.id, source_ref)) {
            *self.frames.get_mut(index(frame))
                .and_then(|f| f.refs.get_mut(index(reference))).ok_or(missing(0, "invalid frame refs row"))? = existing;
            return Ok(existing);
        }

        // Allocate a fresh collision-free `place` in the caller's namespace for this kind.
        let k_idx = index(rec.kind);
        let next = self.next_place.get_mut(k_idx).ok_or(missing(inst, "unknown reference kind"))?;
        let new_place = *next;
        *next = new_place
            .checked_add(1)
            .ok_or(too_large("refs"))?;
        let new_rec = RefRec { place: new_place, kind: rec.kind };
        let at = append_offset(self.out.refs.len(), 1, "refs")?;
        self.out.refs.push(new_rec);
        self.imported_refs.push(ImportedRef {
            caller_ref: RefId(at),
            source_body: node.id,
            source_ref,
            rec: new_rec,
        });
        if let Some(target) = semantic {
            let _previous = self.target_ref_rows.insert((rec.kind, target), at);
        }
        let _previous = self.source_ref_rows.insert((node.id, source_ref), at);
        *self.frames.get_mut(index(frame))
            .and_then(|f| f.refs.get_mut(index(reference))).ok_or(missing(0, "invalid frame refs row"))? = at;
        Ok(at)
    }

    /// A reference of frame `frame`'s body named at its instruction `inst`, as the output
    /// names it.
    fn reference(&mut self, frame: u32, reference: u32, inst: usize) -> Result<u32, InlineError> {
        if self.frames.get(index(frame)).ok_or(missing(0, "missing inline frame"))?.root {
            return Ok(reference);
        }
        let cached = *self.frames.get(index(frame))
            .and_then(|f| f.refs.get(index(reference))).ok_or(missing(0, "invalid frame refs row"))?;
        if cached != NONE {
            return Ok(cached);
        }
        let mut reloc_work = guard_vec(cap::Vec::new(), self.grant);
        let top = self.resolve_ref_step(frame, reference, inst, &mut reloc_work)?;
        let mut cursor = 0;
        while let Some(&(out_reloc_idx, callee_target)) = reloc_work.get(cursor) {
            cursor += 1;
            let mapped = self.resolve_ref_step(frame, callee_target, inst, &mut reloc_work)?;
            self.out.data_relocs.get_mut(out_reloc_idx).ok_or(missing(inst, "missing relocation"))?.target = mapped;
        }
        Ok(top)
    }

    fn target(&mut self, frame: u32, words: &mut core::slice::Iter<'_, u32>, inst: usize) -> Result<(), InlineError> {
        let end = || missing(inst, "truncated branch target");
        self.fix_extra(frame, Fix::Block, *words.next().ok_or_else(end)?)?;
        let n = *words.next().ok_or_else(end)?;
        self.out.extra.push(n);
        for _ in 0..n {
            self.fix_extra(frame, Fix::Value, *words.next().ok_or_else(end)?)?;
        }
        Ok(())
    }

    /// Appends each operand as the output names it. The mirror of [`walk`].
    fn rewrite(&mut self, frame: u32, inst: usize, words: &[u32], fields: &[Field], ty: Ty) -> Result<(), InlineError> {
        let tys = self.nodes.get(index(frame)).ok_or(missing(0, "missing inline node"))?.view.tys;
        let mut words = words.iter();
        let end = || missing(inst, "truncated instruction operands");
        let mut scrutinee = None;
        for &field in fields {
            match field {
                Field::Value => {
                    let value = *words.next().ok_or_else(end)?;
                    scrutinee = Some(value);
                    self.fix_extra(frame, Fix::Value, value)?;
                }
                Field::Block => self.fix_extra(frame, Fix::Block, *words.next().ok_or_else(end)?)?,
                Field::Slot => {
                    let slot = self.slot(frame, *words.next().ok_or_else(end)?)?;
                    self.out.extra.push(slot);
                }
                Field::Ref => {
                    let reference = self.reference(frame, *words.next().ok_or_else(end)?, inst)?;
                    self.out.extra.push(reference);
                }
                Field::Sig => {
                    let sig = self.sig(frame, *words.next().ok_or_else(end)?)?;
                    self.out.extra.push(sig);
                }
                Field::Intrinsic => {
                    let intrinsic = self.intrinsic(frame, *words.next().ok_or_else(end)?)?;
                    self.out.extra.push(intrinsic);
                }
                Field::Asm => {
                    if !self.frames.get(index(frame)).ok_or(missing(0, "missing inline frame"))?.root {
                        return Err(InlineError::Refused { inst, what: "an `asm!` block in a spliced body" });
                    }
                    self.out.extra.push(*words.next().ok_or_else(end)?);
                }
                Field::Imm | Field::Offset | Field::IntCond | Field::FloatCond | Field::Rmw => {
                    self.out.extra.push(*words.next().ok_or_else(end)?);
                }
                Field::Target => self.target(frame, &mut words, inst)?,
                Field::Values | Field::Blocks => {
                    let n = *words.next().ok_or_else(end)?;
                    self.out.extra.push(n);
                    let fix = if matches!(field, Field::Values) { Fix::Value } else { Fix::Block };
                    for _ in 0..n {
                        self.fix_extra(frame, fix, *words.next().ok_or_else(end)?)?;
                    }
                }
                Field::Mask => {
                    let n = *words.next().ok_or_else(end)?;
                    self.out.extra.push(n);
                    for _ in 0..n {
                        self.out.extra.push(*words.next().ok_or_else(end)?);
                    }
                }
                Field::Const => {
                    for _ in 0..ty.const_words() {
                        self.out.extra.push(*words.next().ok_or_else(end)?);
                    }
                }
                Field::Cases => {
                    let value = scrutinee.ok_or(missing(inst, "missing switch scrutinee"))?;
                    let width = Ty(*tys.get(index(value)).ok_or(missing(inst, "missing switch type"))?).const_words();
                    let n = *words.next().ok_or_else(end)?;
                    self.out.extra.push(n);
                    for _ in 0..n {
                        for _ in 0..width {
                            self.out.extra.push(*words.next().ok_or_else(end)?);
                        }
                        self.target(frame, &mut words, inst)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// Copies frame `frame`'s instruction `at`, its operands as the output names them.
    fn copy(&mut self, frame: u32, at: usize) -> Result<(), InlineError> {
        let view = self.nodes.get(index(frame)).ok_or(missing(0, "missing inline node"))?.view;
        let op = view.checked_op(at).ok_or(missing(at, "invalid instruction opcode"))?;
        let original = Ty(*view.tys.get(at).ok_or(missing(at, "missing instruction type"))?);
        let raw = *view.data.get(at).ok_or(missing(at, "missing instruction data"))?;
        let ty = self.ty(frame, original)?;
        let new = row(self.out.ops.len(), "instructions")?;
        let data = match op.info().layout {
            Layout::None => 0,
            Layout::Data(Field::Value) => {
                self.fixups.push(Fixup { place: new, in_data: true, frame, fix: Fix::Value });
                raw
            }
            Layout::Data(Field::Slot) => self.slot(frame, raw)?,
            Layout::Data(Field::Ref) => self.reference(frame, raw, at)?,
            Layout::Data(Field::Imm) => raw,
            Layout::Data(
                Field::Offset | Field::IntCond | Field::FloatCond | Field::Rmw
                | Field::Sig | Field::Intrinsic | Field::Asm | Field::Block
                | Field::Target | Field::Values | Field::Blocks | Field::Mask
                | Field::Const | Field::Cases,
            ) => return Err(InlineError::Refused { inst: at, what: "an unsupported inline operand layout" }),
            Layout::Extra(fields) => {
                let start = row(self.out.extra.len(), "extra")?;
                let words: &[u32] = view.extra.get(index(raw)..).ok_or(missing(at, "invalid operand offset"))?;
                self.rewrite(frame, at, words, fields, original)?;
                start
            }
        };
        let attrs = self.attrs(frame, *view.attrs.get(at).ok_or(missing(at, "missing instruction attrs"))?)?;
        let loc = self.loc(frame, *view.locs.get(at).ok_or(missing(at, "missing instruction locs"))?)?;
        let made = self.raw(op, *view.flags.get(at).ok_or(missing(at, "missing instruction flags"))?, ty, data, attrs, loc)?;
        *self.frames.get_mut(index(frame))
            .and_then(|f| f.values.get_mut(at)).ok_or(missing(0, "invalid frame values row"))? = made;
        Ok(())
    }

    fn is_cleanup(&self, frame: u32, block: u32) -> bool {
        let Ok(f_idx) = usize::try_from(frame) else { return false };
        let Ok(b_idx) = usize::try_from(block) else { return false };
        self.frame_cleanup
            .get(f_idx)
            .and_then(|v| v.get(b_idx).copied())
            .unwrap_or(false)
    }

    /// Rewrites an un-spliced `Op::Call` or `Op::CallIndirect` at `at` in a non-cleanup block of
    /// `frame` into `Op::Invoke` / `Op::InvokeIndirect` targeting `ut` (enclosing caller unwind
    /// pad), splitting the current block immediately into a fresh normal/cold continuation block.
    fn copy_as_invoke(
        &mut self,
        frame: u32,
        block: u32,
        at: usize,
        ut: UnwindTarget,
    ) -> Result<(), InlineError> {
        let Ok(f_idx) = usize::try_from(frame) else {
            return Err(InlineError::Refused { inst: at, what: "a frame index past usize" });
        };
        let Some(view) = self.nodes.get(f_idx).map(|n| n.view) else {
            return Err(InlineError::Refused { inst: at, what: "a frame past the plan's nodes" });
        };
        let op = view.checked_op(at).ok_or(missing(at, "invalid instruction opcode"))?;
        let original = Ty(*view.tys.get(at).ok_or(missing(at, "missing instruction tys"))?);
        let ty = self.ty(frame, original)?;
        let Some(extra_start) = view.data.get(at).and_then(|&d| usize::try_from(d).ok()) else {
            return Err(InlineError::Refused { inst: at, what: "call operands past extra table" });
        };
        let Some(words) = view.extra.get(extra_start..) else {
            return Err(InlineError::Refused { inst: at, what: "call operands past extra table" });
        };
        let Some(&callee_word) = words.first() else {
            return Err(InlineError::Refused { inst: at, what: "call missing callee operand" });
        };
        let Some(&sig_word) = words.get(1) else {
            return Err(InlineError::Refused { inst: at, what: "call missing signature operand" });
        };
        let Some(&argc_word) = words.get(2) else {
            return Err(InlineError::Refused { inst: at, what: "call missing argument count" });
        };
        let Ok(argc) = usize::try_from(argc_word) else {
            return Err(InlineError::Refused { inst: at, what: "call argument count past usize" });
        };
        let Some(arg_end) = 3usize.checked_add(argc) else {
            return Err(InlineError::Refused { inst: at, what: "call arguments overflow" });
        };
        let Some(args) = words.get(3..arg_end) else {
            return Err(InlineError::Refused { inst: at, what: "call arguments past extra table" });
        };

        let start = row(self.out.extra.len(), "extra")?;
        let invoke_op = if op == Op::Call {
            let reference = self.reference(frame, callee_word, at)?;
            self.out.extra.push(reference);
            Op::Invoke
        } else if op == Op::CallIndirect {
            self.fix_extra(frame, Fix::Value, callee_word)?;
            Op::InvokeIndirect
        } else {
            return Err(InlineError::Refused { inst: at, what: "non-call rewritten as invoke" });
        };
        let sig = self.sig(frame, sig_word)?;
        self.out.extra.push(sig);
        let split_blk = row(self.out.block_starts.len(), "blocks")?;
        self.out.extra.push(split_blk);
        self.fix_extra(ut.frame, Fix::Block, ut.block)?;
        self.out.extra.push(argc_word);
        for &arg in args {
            self.fix_extra(frame, Fix::Value, arg)?;
        }

        let attrs = self.attrs(frame, *view.attrs.get(at).ok_or(missing(at, "missing instruction attrs"))?)?;
        let loc = self.loc(frame, *view.locs.get(at).ok_or(missing(at, "missing instruction locs"))?)?;
        let flags = *view.flags.get(at).ok_or(missing(at, "missing instruction flags"))?;
        let made = self.raw(invoke_op, flags, ty, start, attrs, loc)?;
        *self.frames.get_mut(f_idx).and_then(|f| f.values.get_mut(at))
            .ok_or(missing(at, "missing output slot"))? = made;
        let cont_kind = match view.block_kind(Block(block)) {
            BlockKind::Normal => BlockKind::Normal,
            BlockKind::Cold | BlockKind::Cleanup | BlockKind::Catch | BlockKind::Terminate => BlockKind::Cold,
        };
        let actual_split = self.begin(cont_kind)?;
        if actual_split != split_blk {
            return Err(InlineError::Refused { inst: at, what: "invoke split block id mismatch" });
        }
        Ok(())
    }

    /// Rewrites an inlined frame's `Op::Resume(exc)` into `Op::Jump(resume_body(ut), [exc])`
    /// so unwinding transfers directly into the enclosing caller's split landing-pad body.
    fn resume_to_unwind(
        &mut self,
        frame: u32,
        at: usize,
        ut: UnwindTarget,
    ) -> Result<(), InlineError> {
        let Ok(f_idx) = usize::try_from(frame) else {
            return Err(InlineError::Refused { inst: at, what: "a frame index past usize" });
        };
        let Some(view) = self.nodes.get(f_idx).map(|n| n.view) else {
            return Err(InlineError::Refused { inst: at, what: "a frame past the plan's nodes" });
        };
        let Some(&exc) = view.data.get(at) else {
            return Err(InlineError::Refused { inst: at, what: "resume missing exception operand" });
        };
        let start = row(self.out.extra.len(), "extra")?;
        self.fix_extra(ut.frame, Fix::ResumeBody, ut.block)?;
        self.out.extra.push(1);
        self.fix_extra(frame, Fix::Value, exc)?;
        let loc = self.loc(frame, *view.locs.get(at).ok_or(missing(at, "missing instruction locs"))?)?;
        self.raw(Op::Jump, 0, Ty::NONE, start, 0, loc)?;
        Ok(())
    }

    /// Begins the output's copy of block `block` of frame `frame`'s body with its parameters;
    /// where its other instructions start. When `(frame, block)` is a landing pad targeted by an
    /// inlined callee's `Op::Resume`, splits it into a 1-instruction landing trampoline
    /// (`landing_param -> Jump(body_block, [landing_param])`) followed by the `BlockKind::Cold`
    /// body block whose parameter receives both unwind entries and inlined `Resume` jumps.
    fn body_block(&mut self, frame: u32, block: u32) -> Result<usize, InlineError> {
        let Ok(f_idx) = usize::try_from(frame) else {
            return Err(InlineError::Refused { inst: 0, what: "a frame index past usize" });
        };
        let Ok(b_idx) = usize::try_from(block) else {
            return Err(InlineError::Refused { inst: 0, what: "a block index past usize" });
        };
        let Some(view) = self.nodes.get(f_idx).map(|n| n.view) else {
            return Err(InlineError::Refused { inst: 0, what: "a frame past the plan's nodes" });
        };
        let kind = view.block_kind(Block(block));
        let params = view.params(Block(block));
        if self.needs_resume_body.contains_key(&(frame, block)) {
            if !kind.is_landing() || params.len() != 1 {
                return Err(InlineError::Refused {
                    inst: params.start,
                    what: "an unwind target block that is not a single-param landing block",
                });
            }
            let p0 = params.start;
            let landing_num = self.begin(kind)?;
            *self.frames.get_mut(f_idx).and_then(|f| f.blocks.get_mut(b_idx))
                .ok_or(missing(0, "missing output slot"))? = landing_num;
            let p_ty = self.ty(frame, Ty(*view.tys.get(p0).ok_or(missing(p0, "missing instruction tys"))?))?;
            let p_flags = *view.flags.get(p0).ok_or(missing(p0, "missing instruction flags"))?;
            let p_attrs = self.attrs(frame, *view.attrs.get(p0).ok_or(missing(p0, "missing instruction attrs"))?)?;
            let p_loc = self.loc(frame, *view.locs.get(p0).ok_or(missing(p0, "missing instruction locs"))?)?;
            let lp_param = self.raw(Op::Param, p_flags, p_ty, 0, p_attrs, p_loc)?;
            let body_num = row(self.out.block_starts.len(), "blocks")?;
            let jump_start = row(self.out.extra.len(), "extra")?;
            self.out.extra.push(body_num);
            self.out.extra.push(1);
            self.out.extra.push(lp_param);
            self.raw(Op::Jump, 0, Ty::NONE, jump_start, 0, p_loc)?;

            let actual_body = self.begin(BlockKind::Cold)?;
            if actual_body != body_num {
                return Err(InlineError::Refused { inst: p0, what: "landing split block id mismatch" });
            }
            *self.frames.get_mut(f_idx).and_then(|f| f.resume_bodies.get_mut(b_idx))
                .ok_or(missing(0, "missing output slot"))? = actual_body;
            let body_param = self.raw(Op::Param, p_flags, p_ty, 0, p_attrs, p_loc)?;
            *self.frames.get_mut(f_idx).and_then(|f| f.values.get_mut(p0))
                .ok_or(missing(p0, "missing output slot"))? = body_param;
            return Ok(params.end);
        }
        let number = self.begin(kind)?;
        *self.frames.get_mut(f_idx).and_then(|f| f.blocks.get_mut(b_idx))
            .ok_or(missing(0, "missing output slot"))? = number;
        for at in params.start..params.end {
            let ty = self.ty(frame, Ty(*view.tys.get(at).ok_or(missing(at, "missing instruction tys"))?))?;
            let flags = *view.flags.get(at).ok_or(missing(at, "missing instruction flags"))?;
            let attrs = self.attrs(frame, *view.attrs.get(at).ok_or(missing(at, "missing instruction attrs"))?)?;
            let loc = self.loc(frame, *view.locs.get(at).ok_or(missing(at, "missing instruction locs"))?)?;
            let made = self.raw(Op::Param, flags, ty, 0, attrs, loc)?;
            *self.frames.get_mut(f_idx).and_then(|f| f.values.get_mut(at))
                .ok_or(missing(at, "missing output slot"))? = made;
        }
        Ok(params.end)
    }

    /// Frame `child`, its body's tables appended to the output's.
    fn make_frame(&mut self, child: u32) -> Result<(), InlineError> {
        let node = *self.nodes.get(index(child)).ok_or(missing(0, "missing inline node"))?;
        let view = node.view;
        let parent = self.nodes.get(index(node.parent)).ok_or(missing(0, "missing inline node"))?.view;
        let call_loc = *parent.locs.get(node.site).ok_or(missing(node.site, "missing call location"))?;
        let call_loc = self.loc(node.parent, call_loc)?;
        let out = &mut self.out;
        let slot_off = append_offset(out.slots.len(), view.slots.len(), "slots")?;
        out.slots.extend_from_slice(view.slots);
        let range_off = append_offset(out.ranges.len(), view.ranges.len(), "ranges")?;
        out.ranges.extend_from_slice(view.ranges);
        let mem_off = append_offset(out.mem_attrs.len(), view.mem_attrs.len(), "mem_attrs")?;
        for rec in view.mem_attrs {
            let mut rec = *rec;
            rec.range = remap_range(rec.range, range_off)?;
            out.mem_attrs.push(rec);
        }
        let scope_off = append_offset(out.scope_parents.len(), view.scope_parents.len(), "scope_parents")?;
        for &up in view.scope_parents {
            out.scope_parents.push(if up == NONE { NONE } else { up.checked_add(scope_off).ok_or(too_large("scope"))? });
        }
        for var in view.variables {
            let mut var = *var;
            var.slot = var.slot.checked_add(slot_off).ok_or(too_large("slot"))?;
            if var.scope != NONE {
                var.scope = var.scope.checked_add(scope_off).ok_or(too_large("scope"))?;
            }
            out.variables.push(var);
        }
        let mut span_off = 0;
        let mut drop_locs = false;
        if !view.spans.is_empty() {
            if let Some((call_row, call_site)) = usize::try_from(call_loc).ok()
                .and_then(|v| v.checked_sub(1))
                .and_then(|r| out.spans.get(r).map(|&span| (r, span)))
            {
                if out.span_inlined.len() < out.spans.len() {
                    out.span_inlined.resize(out.spans.len(), NONE);
                }
                let up = out.span_inlined.get(call_row).copied().unwrap_or(NONE);
                let count = view.inlined.len().checked_add(1).ok_or(too_large("inlined"))?;
                let instance = append_offset(out.inlined.len(), count, "inlined")?;
                let inlined_off = instance.checked_add(1).ok_or(too_large("inlined"))?;
                out.inlined.push(InlinedRec { parent: up, call_site });
                for rec in view.inlined {
                    let parent = if rec.parent == NONE { instance } else { rec.parent.checked_add(inlined_off).ok_or(too_large("inlined"))? };
                    out.inlined.push(InlinedRec { parent, call_site: rec.call_site });
                }
                span_off = append_offset(out.spans.len(), view.spans.len(), "spans")?;
                for (r, &span) in view.spans.iter().enumerate() {
                    out.spans.push(span);
                    let inlined = match view.span_inlined.get(r) {
                        Some(&NONE) | None => instance,
                        Some(&it) => it.checked_add(inlined_off).ok_or(too_large("inlined"))?,
                    };
                    out.span_inlined.push(inlined);
                    if self.scoped {
                        let scope = match view.span_scopes.get(r) {
                            Some(&it) if it >= SCOPE_IN => it.checked_add(scope_off).ok_or(too_large("scope"))?,
                            Some(&it) => it,
                            None => SCOPE_OUTSIDE,
                        };
                        out.span_scopes.push(scope);
                    }
                }
            } else {
                drop_locs = true;
            }
        }
        if usize::try_from(child).ok() != Some(self.frames.len()) {
            return Err(InlineError::Refused {
                inst: node.site,
                what: "a site the emission reached out of the plan's order",
            });
        }
        let grant = self.grant;
        let needs_rb = usize::try_from(child)
            .ok()
            .and_then(|ci| self.frame_needs_resume_body.get(ci).copied())
            .unwrap_or(false);
        let resume_bodies = if needs_rb {
            guard_filled(view.blocks(), NONE, grant)
        } else {
            guard_vec(cap::Vec::new(), grant)
        };
        self.frames.push(Frame {
            root: false,
            values: guard_filled(view.len(), NONE, grant),
            blocks: guard_filled(view.blocks(), NONE, grant),
            resume_bodies,
            cont: NONE,
            cont_params: [NONE; MAX_MULTI_RET],
            drop_locs,
            slot_off,
            span_off,
            range_off,
            mem_off,
            refs: guard_filled(view.refs.len(), NONE, grant),
            sigs: guard_filled(view.sigs.len(), NONE, grant),
            intrinsics: guard_filled(view.intrinsics.len(), NONE, grant),
        });
        Ok(())
    }

    /// If `Op::Project` at `at` of `frame` projects a return value of a spliced multi-return
    /// call or invoke in `frame`, returns `(child_frame, ret_idx)`.
    fn spliced_project(&self, frame: u32, at: usize) -> Option<(u32, u8)> {
        let frame_idx = usize::try_from(frame).ok()?;
        let view = self.nodes.get(frame_idx)?.view;
        let start = usize::try_from(*view.data.get(at)?).ok()?;
        let words = view.extra.get(start..)?;
        let src_inst = usize::try_from(*words.first()?).ok()?;
        let &child = self.children.get(&(frame, src_inst))?;
        let child_idx = usize::try_from(child).ok()?;
        let callee = self.nodes.get(child_idx)?.view;
        let rets = callee.sig(SigId(callee.head.sig)).rets;
        if rets.len() < 2 {
            return None;
        }
        let ret_idx_usize = usize::try_from(*words.get(1)?).ok()?;
        if ret_idx_usize >= rets.len() {
            return None;
        }
        let ret_idx = u8::try_from(ret_idx_usize).ok()?;
        Some((child, ret_idx))
    }

    /// The site `at` of frame `frame`, spliced as node `child`: a jump to the copy of the
    /// callee's entry, which is begun; where its other instructions start.
    fn enter(&mut self, frame: u32, at: usize, child: u32) -> Result<usize, InlineError> {
        self.make_frame(child)?;
        let Some(view) = usize::try_from(frame).ok().and_then(|i| self.nodes.get(i)).map(|n| n.view) else {
            return Err(InlineError::Refused { inst: at, what: "a frame past the plan's nodes" });
        };
        let Some(cs) = call_site(view, at) else {
            return Err(InlineError::Refused { inst: at, what: "a spliced site that is not a call or invoke" });
        };
        let loc = self.loc(frame, *view.locs.get(at).ok_or(missing(at, "missing instruction locs"))?)?;
        let body = self.nodes.get(index(child)).ok_or(missing(0, "missing inline node"))?.view;
        let sig = body.sig(SigId(body.head.sig));
        // Byval parameters name independent objects even when two arguments
        // alias. Materialize every copy before executing any callee code.
        for (k, param) in sig.params.iter().enumerate() {
            if param.kind != ParamKind::Byval.to_byte() {
                continue;
            }
            let facts = body.facts(param).ok_or(InlineError::Refused { inst: at, what: "missing byval layout" })?;
            let slot = append_offset(self.out.slots.len(), 1, "slots")?;
            self.out.slots.push(crate::func::SlotRec {
                size: facts.size, align: facts.align, kind: crate::func::SlotKind::Temp.to_byte(), pad: [0; 2],
            });
            let ptr = self.raw(Op::SlotAddr, 0, Ty::PTR, slot, 0, loc)?;
            let len_ty = if body.head.ptr_bits == 64 { Ty::I64 } else { Ty::I32 };
            let len = self.raw(Op::Iconst, 0, len_ty, facts.size, 0, loc)?;
            let copy = row(self.out.extra.len(), "extra")?;
            self.out.extra.push(ptr);
            self.fix_extra(frame, Fix::Value, *cs.args.get(k).ok_or(missing(at, "missing byval argument"))?)?;
            self.out.extra.push(len);
            self.raw(Op::Memcpy, 0, Ty::NONE, copy, 0, loc)?;
            *self.frames.get_mut(index(child))
                .and_then(|f| f.values.get_mut(k)).ok_or(missing(0, "invalid frame values row"))? = ptr;
        }
        let start = row(self.out.extra.len(), "extra")?;
        self.fix_extra(child, Fix::Block, 0)?;
        self.out.extra.push(0);
        self.raw(Op::Jump, 0, Ty::NONE, start, 0, loc)?;
        let entry = self.begin(body.block_kind(Block(0)))?;
        *self.frames.get_mut(index(child))
            .and_then(|f| f.blocks.get_mut(0)).ok_or(missing(0, "invalid frame blocks row"))? = entry;
        // A loop can execute this splice again after SlotDead. Restore the
        // fresh frame's implicit entry lifetime before any callee access.
        if !body.slots.is_empty() && body.ops.contains(&Op::SlotDead.to_byte()) {
            let mut reopened = guard_filled(body.slots.len(), false, self.grant);
            for inst in 0..body.len() {
                if body.op(inst) == Op::SlotDead {
                    let slot = *body.data.get(inst).ok_or(missing(inst, "missing dead slot"))?;
                    let live = reopened.get_mut(index(slot)).ok_or(missing(inst, "invalid dead slot"))?;
                    if !*live {
                        *live = true;
                        let cloned = self.slot(child, slot)?;
                        self.raw(Op::SlotLive, 0, Ty::NONE, cloned, 0, loc)?;
                    }
                }
            }
        }
        Ok(body.params(Block(0)).end)
    }

    /// Frame `frame`'s `return` at `at`: a jump to its continuation.
    fn ret(&mut self, frame: u32, at: usize) -> Result<(), InlineError> {
        let view = self.nodes.get(index(frame)).ok_or(missing(0, "missing inline node"))?.view;
        let data = *view.data.get(at).ok_or(missing(at, "missing return data"))?;
        let words = view.extra.get(index(data)..).ok_or(missing(at, "invalid return offset"))?;
        let (&count, values) = words.split_first().ok_or(missing(at, "missing return count"))?;
        let values = values.get(..index(count)).ok_or(missing(at, "truncated return values"))?;
        let start = row(self.out.extra.len(), "extra")?;
        self.fix_extra(frame, Fix::Cont, 0)?;
        self.out.extra.push(count);
        for &value in values {
            self.fix_extra(frame, Fix::Value, value)?;
        }
        let loc = self.loc(frame, *view.locs.get(at).ok_or(missing(at, "missing instruction locs"))?)?;
        self.raw(Op::Jump, 0, Ty::NONE, start, 0, loc)?;
        Ok(())
    }

    /// The continuation of node `child`, in its parent at `cursor`: a block whose parameter(s) are
    /// the call's return value(s), where the rest of the caller's block (or an `Op::Invoke`'s
    /// normal target) goes.
    fn after(&mut self, child: u32, cursor: Cursor) -> Result<(), InlineError> {
        let Ok(child_idx) = usize::try_from(child) else {
            return Err(InlineError::Refused { inst: cursor.at, what: "a child frame index past usize" });
        };
        let Some(&node) = self.nodes.get(child_idx) else {
            return Err(InlineError::Refused { inst: cursor.at, what: "a child frame past the plan's nodes" });
        };
        let parent = cursor.frame;
        let Ok(parent_idx) = usize::try_from(parent) else {
            return Err(InlineError::Refused { inst: node.site, what: "a parent frame index past usize" });
        };
        let Some(view) = self.nodes.get(parent_idx).map(|n| n.view) else {
            return Err(InlineError::Refused { inst: node.site, what: "a parent frame past the plan's nodes" });
        };
        let kind = match view.block_kind(Block(cursor.block)) {
            BlockKind::Normal => BlockKind::Normal,
            BlockKind::Cold | BlockKind::Cleanup | BlockKind::Catch | BlockKind::Terminate => BlockKind::Cold,
        };
        let number = self.begin(kind)?;
        self.frames.get_mut(child_idx).ok_or(missing(node.site, "missing child frame"))?.cont = number;
        let loc = self.loc(parent, *view.locs.get(node.site).ok_or(missing(node.site, "missing instruction locs"))?)?;
        let callee_rets = node.view.sig(SigId(node.view.head.sig)).rets;
        match callee_rets {
            [] => {}
            [_one] => {
                let site_ty = Ty(*view.tys.get(node.site).ok_or(missing(node.site, "missing call type"))?);
                let ty = self.ty(parent, site_ty)?;
                if !ty.is_none() {
                    let made = self.raw(Op::Param, 0, ty, 0, 0, loc)?;
                    *self.frames.get_mut(parent_idx).and_then(|pf| pf.values.get_mut(node.site))
                        .ok_or(missing(node.site, "missing output slot"))? = made;
                }
            }
            many => {
                let mut cont_params = [NONE; MAX_MULTI_RET];
                for (k, ret_rec) in many.iter().enumerate() {
                    let ret_ty = self.ty(child, Ty(ret_rec.ty))?;
                    let made = self.raw(Op::Param, 0, ret_ty, 0, 0, loc)?;
                    *cont_params.get_mut(k)
                        .ok_or(missing(node.site, "missing output slot"))? = made;
                }
                self.frames.get_mut(child_idx).ok_or(missing(node.site, "missing child frame"))?.cont_params = cont_params;
            }
        }
        if node.invoke_unwind_kind.is_some() {
            let Some(&[normal, _]) = call_site(view, node.site).and_then(|cs| cs.invoke) else {
                return Err(InlineError::Refused { inst: node.site, what: "an invoke without a normal target" });
            };
            let start = row(self.out.extra.len(), "extra")?;
            self.fix_extra(parent, Fix::Block, normal)?;
            self.out.extra.push(0);
            self.raw(Op::Jump, 0, Ty::NONE, start, 0, loc)?;
        }
        Ok(())
    }
}

/// The output: the plan's tree, spliced, plus any external references imported into `out.refs`.
fn emit<A: Allocator + Copy>(
    nodes: &[Node<'_>],
    children: &Map<(u32, usize), u32, FixedState, A>,
    bodies: &dyn Bodies,
    allow_external_refs: bool,
    swap: bool,
    alloc: &A,
) -> Result<(Func<A>, Vec<ImportedRef, A>), InlineError> {
    let view = nodes.first().ok_or(missing(0, "missing inline node"))?.view;
    // Planning already verified the root.
    if nodes.len() == 1 {
        return Ok((view.to_func_in(*alloc), Vec::new_in(*alloc)));
    }
    let scratch = Erased::new(alloc);
    let grant = scratch.handle();
    let mut out = view.to_func_in(*alloc);
    out.ops.clear();
    out.flags.clear();
    out.tys.clear();
    out.data.clear();
    out.extra.clear();
    out.attrs.clear();
    out.locs.clear();
    out.block_starts.clear();
    out.block_kinds.clear();
    // Precompute per-frame cleanup-path masks, inherited unwind landing pads, and which landing
    // pads require a split `BlockKind::Cold` body block for inlined `Op::Resume` jumps.
    let mut frame_cleanup = scratch_vec(nodes.len(), grant);
    for node in nodes {
        frame_cleanup.push(cleanup_blocks(node.view, grant)?);
    }
    let mut frame_unwind = scratch_vec::<Option<UnwindTarget>>(nodes.len(), grant);
    frame_unwind.push(None);
    for node in nodes.iter().skip(1) {
        let p = node.parent;
        let Ok(p_idx) = usize::try_from(p) else { return Err(too_large("parent frame")) };
        let ut = if node.invoke_unwind_kind.is_some() {
            let parent_view = nodes.get(p_idx).map(|n| n.view);
            parent_view
                .and_then(|pv| call_site(pv, node.site))
                .and_then(|cs| cs.invoke)
                .map(|&[_, block]| UnwindTarget { frame: p, block })
        } else if node.in_cleanup {
            None
        } else {
            frame_unwind.get(p_idx).copied().flatten()
        };
        frame_unwind.push(ut);
    }
    let mut needs_resume_body: Map<(u32, u32), (), FixedState, A> = new_map(alloc);
    let mut frame_needs_resume_body = guard_filled(nodes.len(), false, grant);
    for (f_idx, node) in nodes.iter().enumerate().skip(1) {
        let Some(Some(ut)) = frame_unwind.get(f_idx).copied() else { continue };
        if (0..node.view.len()).any(|i| node.view.op(i) == Op::Resume) {
            let _previous = needs_resume_body.insert((ut.frame, ut.block), ());
            if let Some(slot) = usize::try_from(ut.frame).ok()
                .and_then(|idx| frame_needs_resume_body.get_mut(idx))
            {
                *slot = true;
            }
        }
    }
    let root_resume_bodies = if frame_needs_resume_body.first().copied().unwrap_or(false) {
        guard_filled(view.blocks(), NONE, grant)
    } else {
        guard_vec(cap::Vec::new(), grant)
    };

    let mut e = Emit {
        nodes,
        children,
        bodies,
        allow_external_refs,
        out,
        frames: scratch_vec(nodes.len(), grant),
        frame_cleanup,
        frame_unwind,
        needs_resume_body,
        frame_needs_resume_body,
        fixups: guard_vec(cap::Vec::new(), grant),
        project_aliases: guard_vec(cap::Vec::new(), grant),
        compound_rows: new_map(alloc),
        fact_rows: new_map(alloc),
        sig_rows: new_map(alloc),
        intrinsic_rows: new_map(alloc),
        data_ref_rows: new_map(alloc),
        target_ref_rows: new_map(alloc),
        source_ref_rows: new_map(alloc),
        next_place: [0; 5],
        imported_refs: Vec::new_in(*alloc),
        scoped: !view.span_scopes.is_empty(),
        grant,
    };
    e.seed_interners()?;
    e.frames.push(Frame {
        root: true,
        values: guard_filled(view.len(), NONE, grant),
        blocks: guard_filled(view.blocks(), NONE, grant),
        resume_bodies: root_resume_bodies,
        cont: NONE,
        cont_params: [NONE; MAX_MULTI_RET],
        drop_locs: false,
        slot_off: 0,
        span_off: 0,
        range_off: 0,
        mem_off: 0,
        refs: guard_vec(cap::Vec::new(), grant),
        sigs: guard_vec(cap::Vec::new(), grant),
        intrinsics: guard_vec(cap::Vec::new(), grant),
    });
    let mut stack = guard_vec(cap::Vec::new(), grant);
    let at = e.body_block(0, 0)?;
    stack.push(Cursor { frame: 0, block: 0, at });
    while let Some(&cursor) = stack.last() {
        let body = nodes.get(index(cursor.frame)).ok_or(missing(0, "missing inline node"))?.view;
        if cursor.at == body.block(Block(cursor.block)).end {
            let next = cursor.block.checked_add(1).ok_or(too_large("blocks"))?;
            if index(next) < body.blocks() {
                let at = e.body_block(cursor.frame, next)?;
                let _finished = stack.pop();
                stack.push(Cursor { frame: cursor.frame, block: next, at });
                continue;
            }
            let _finished = stack.pop();
            if let Some(&parent) = stack.last() {
                e.after(cursor.frame, parent)?;
            }
            continue;
        }
        if let Some(top) = stack.last_mut() {
            top.at = top.at.checked_add(1).ok_or(too_large("instructions"))?;
        }
        let at = cursor.at;
        let op = body.checked_op(at).ok_or(missing(at, "invalid instruction opcode"))?;
        if matches!(op, Op::Call | Op::Invoke) {
            if let Some(&child) = e.children.get(&(cursor.frame, at)) {
                // Keep this node in the dependency list and frame order, but skip
                // both jumps and the continuation phi. Copy wide literals through
                // the regular operand remapper so their extra words move with them.
                if op == Op::Call {
                    if let Some(result) = empty_return(nodes.get(index(child)).ok_or(missing(0, "missing inline node"))?.view) {
                        e.make_frame(child)?;
                        if let EmptyReturn::Constant(value) = result {
                            e.copy(child, value)?;
                            let made = *e.frames.get(index(child))
                                .and_then(|f| f.values.get(value)).ok_or(missing(0, "invalid frame values row"))?;
                            *e.frames.get_mut(index(cursor.frame))
                                .and_then(|f| f.values.get_mut(at)).ok_or(missing(0, "invalid frame values row"))? = made;
                        }
                        continue;
                    }
                }
                let at = e.enter(cursor.frame, at, child)?;
                stack.push(Cursor { frame: child, block: 0, at });
                continue;
            }
        }
        if op == Op::Project {
            if let Some((child, ret_idx)) = e.spliced_project(cursor.frame, at) {
                e.project_aliases.push((cursor.frame, at, child, ret_idx));
                continue;
            }
        }
        if op == Op::Return && cursor.frame != 0 {
            e.ret(cursor.frame, at)?;
            continue;
        }
        if matches!(op, Op::Resume | Op::Call | Op::CallIndirect) {
            if let Some(ut) = usize::try_from(cursor.frame)
                .ok()
                .and_then(|fi| e.frame_unwind.get(fi).copied().flatten())
            {
                if op == Op::Resume {
                    e.resume_to_unwind(cursor.frame, at, ut)?;
                    continue;
                }
                if !e.is_cleanup(cursor.frame, cursor.block) && !call_is_variadic(body, at) {
                    e.copy_as_invoke(cursor.frame, cursor.block, at, ut)?;
                    continue;
                }
            }
        }
        e.copy(cursor.frame, at)?;
    }
    // Resolve deferred multi-return `Op::Project` aliases to continuation block parameters.
    let Emit { mut out, mut frames, fixups, project_aliases, imported_refs, .. } = e;
    for &(frame, proj_inst, child, ret_idx) in project_aliases.iter() {
        let Ok(child_idx) = usize::try_from(child) else {
            return Err(InlineError::Refused {
                inst: proj_inst,
                what: "a multi-return projection whose child frame index overflows usize",
            });
        };
        let Some(param) = frames
            .get(child_idx)
            .and_then(|cf| cf.cont_params.get(usize::from(ret_idx)).copied())
            .filter(|&p| p != NONE)
        else {
            return Err(InlineError::Refused {
                inst: proj_inst,
                what: "a multi-return projection past its callee's continuation parameters",
            });
        };
        let Ok(frame_idx) = usize::try_from(frame) else {
            return Err(InlineError::Refused {
                inst: proj_inst,
                what: "a multi-return projection whose frame index overflows usize",
            });
        };
        *frames.get_mut(frame_idx).and_then(|f| f.values.get_mut(proj_inst))
            .ok_or(missing(proj_inst, "missing output slot"))? = param;
    }
    // Verified entries have no incoming edges in the original body. The
    // caller's actuals dominate the splice, so preserve slot addresses and
    // constants directly for SROA. Resolve in parent-first order after all
    // projections, since definitions can follow their uses in layout order.
    for (child, node) in nodes.iter().enumerate().skip(1) {
        let parent = index(node.parent);
        let caller = nodes.get(parent).ok_or(missing(node.site, "missing parent node"))?;
        let site = call_site(caller.view, node.site).ok_or(InlineError::Refused {
            inst: node.site, what: "missing spliced call arguments",
        })?;
        if child >= frames.len() {
            return Err(missing(node.site, "missing child frame"));
        }
        let (parents, rest) = frames.split_at_mut(child);
        let values = &mut rest.first_mut().ok_or(missing(node.site, "missing child frame"))?.values;
        let plant = cfg!(test) && swap && child == 1 && site.args.len() >= 2;
        for (k, &arg) in site.args.iter().enumerate() {
            let value = values.get_mut(k).ok_or(missing(node.site, "missing argument slot"))?;
            if *value == NONE {
                let source = if plant && k < 2 {
                    *site.args.get(1 - k).ok_or(missing(node.site, "missing swapped argument"))?
                } else {
                    arg
                };
                *value = *parents.get(parent).and_then(|p| p.values.get(index(source)))
                    .ok_or(missing(node.site, "invalid argument source"))?;
            }
        }
    }
    // Every value and block named in a copied operand becomes its number here.
    for fixup in fixups.iter() {
        let word = match fixup.in_data {
            true => out.data.get_mut(index(fixup.place)),
            false => out.extra.get_mut(index(fixup.place)),
        }.ok_or(missing(index(fixup.place), "missing fixup destination"))?;
        let frame = frames.get(index(fixup.frame))
            .ok_or(missing(index(fixup.place), "missing fixup frame"))?;
        let to = match fixup.fix {
            Fix::Value => frame.values.get(index(*word)).copied(),
            Fix::Block => frame.blocks.get(index(*word)).copied(),
            Fix::Cont => Some(frame.cont),
            Fix::ResumeBody => frame.resume_bodies.get(index(*word)).copied(),
        };
        match to {
            Some(NONE) | None => {
                return Err(InlineError::Refused {
                    inst: index(fixup.place),
                    what: "an operand naming a value or block of a body that the output does not make",
                });
            }
            Some(to) => *word = to,
        }
    }
    row(out.extra.len(), "extra")?;
    verify::verify_in(out.view(), out.allocator()).map_err(InlineError::Verify)?;
    Ok((out, imported_refs))
}

#[cfg(test)]
mod tests {
    use super::{
        Alloc, Allocator, Block, BlockKind, Bodies, BodyId, FnSummary, Func, GuardedVec, Inline,
        InlinePolicy, MAX_CALLER_BLOCKS, MAX_CALLER_INSTS, NoWeights, Op, ParamFactsRec, ParamKind,
        RefId, RefKind, SiteWeights, TINY_INSTS, TRIVIAL, Ty, Vec, View, block_of_inst, cap,
        guard_vec, inline_guided, inline_guided_with_cache, inline_trivial, new_map, verify,
    };
    use crate::tests::{must_ok, must_ok_msg, must_some_msg};
    use crate::{
        Flags, IntCond,
        builder::{Builder, Facts, Full, MemAttrs, Param, Variadic},
        eval::{Outcome, Val, run_calls_in, run_in},
        func::{Conv, Ext, FnAttrs, SlotKind},
    };

    const TEST_FUEL: u64 = 100_000;

    fn body_id(tag: u8) -> BodyId {
        BodyId([tag; 32])
    }

    struct LocalBank<'a> {
        bodies: GuardedVec<'a, (BodyId, Func<Alloc<'a>>)>,
        links: GuardedVec<'a, (BodyId, RefId, BodyId)>,
    }

    impl Bodies for LocalBank<'_> {
        fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
            let &(_, _, to) = self.links.iter().find(|link| link.0 == from && link.1 == reference)?;
            let (_, func) = self.bodies.iter().find(|body| body.0 == to)?;
            Some((to, func.view()))
        }
    }

    fn inline_slot_write(kind: ParamKind, alloc: Alloc<'_>) -> Func<Alloc<'_>> {
        let ptr = Param {
            kind,
            facts: Facts { size: 8, align: 3, ..Facts::default() },
            ..Param::of(Ty::PTR)
        };
        let byval = kind == ParamKind::Byval;
        let result = [Param::of(Ty::I64)];
        let rets: &[Param] = if byval { &result } else { &[] };
        let params = [ptr, Param::of(Ty::I64)];
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &params, rets);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let p = b.param(Ty::PTR);
        let len = b.param(Ty::I64);
        let old = byval.then(|| b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3)));
        let new = b.iconst(Ty::I64, 42);
        let temp = b.slot(8, 3, SlotKind::Temp);
        let src = b.slot_addr(temp);
        b.store(Flags::NONE, new, src, 0, MemAttrs::aligned(3));
        b.bulk(Op::Memmove, Flags::NONE, p, src, len, MemAttrs { src_align: 3, ..MemAttrs::aligned(3) });
        b.ret(old.as_slice());
        let callee = must_ok_msg(b.finish_checked(), "slot writer builds");

        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[], &result);
        b.set_signature(sig);
        let call_sig = b.sig(Conv::C, Variadic::No, &params, rets);
        let target = b.reference(RefKind::Func, 0);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let slot = b.slot(8, 3, SlotKind::Temp);
        let addr = b.slot_addr(slot);
        if byval {
            let initial = b.iconst(Ty::I64, 7);
            b.store(Flags::NONE, initial, addr, 0, MemAttrs::aligned(3));
        }
        let eight = b.iconst(Ty::I64, 8);
        let old = b.call(Flags::NONE, target, call_sig, &[addr, eight]);
        let current = b.load(Ty::I64, Flags::NONE, addr, 0, MemAttrs::aligned(3));
        let value = if byval { b.binary(Op::Add, Flags::NONE, old, current) } else { current };
        b.ret(&[value]);
        let caller = must_ok_msg(b.finish_checked(), "slot caller builds");

        let mut bodies = guard_vec(cap::Vec::new(), alloc);
        bodies.push((body_id(1), caller));
        bodies.push((body_id(2), callee));
        let mut links = guard_vec(cap::Vec::new(), alloc);
        links.push((body_id(1), target, body_id(2)));
        let bank = LocalBank { bodies, links };
        let guided = must_ok_msg(inline_guided(
            bank.bodies[0].1.view(), body_id(1), &bank, &NoWeights, InlinePolicy::default(), alloc,
        ), "inline slot writer");
        assert_eq!(guided.read[..], [body_id(2)]);
        assert!(!guided.func.ops.contains(&Op::Call.to_byte()));
        assert_eq!(guided.func.ops.contains(&Op::Memcpy.to_byte()), byval);
        must_ok_msg(verify::verify_in(guided.func.view(), alloc), "inlined slot write verifies");
        guided.func
    }

    #[test]
    fn inlined_sret_write_exposes_caller_slot_to_sroa() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let out = inline_slot_write(ParamKind::Sret, alloc);
        let scalar = must_ok_msg(
            crate::simplify::memssa::scalarize_small_memops(out.view(), alloc),
            "scalarization succeeds",
        );
        let scalar = must_some_msg(scalar, "the caller's constant copy length is visible");
        assert!(!scalar.ops.contains(&Op::Memmove.to_byte()));
        let promoted = must_ok_msg(crate::simplify::scalar_replace(scalar.view(), alloc), "SROA succeeds");
        must_ok_msg(verify::verify_in(promoted.view(), alloc), "promoted return verifies");
        assert!(promoted.view().slots.is_empty());
        let outcome = must_ok_msg(run_in(promoted.view(), &[], TEST_FUEL, alloc), "promoted return runs");
        assert!(matches!(outcome, Outcome::Returned(values) if values[..] == [Val::Int(42)]));
    }

    #[test]
    fn inlined_byval_write_mutates_only_a_private_copy() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let out = inline_slot_write(ParamKind::Byval, alloc);
        let outcome = must_ok_msg(run_in(out.view(), &[], TEST_FUEL, alloc), "inlined byval runs");
        // The callee reads 7 from its copy and the caller still reads 7 after the write.
        assert!(matches!(outcome, Outcome::Returned(values) if values[..] == [Val::Int(14)]));
        let scalar = must_ok_msg(
            crate::simplify::memssa::scalarize_small_memops(out.view(), alloc),
            "scalarization succeeds",
        );
        let scalar = must_some_msg(scalar, "both constant copies scalarize");
        assert!(!scalar.ops.contains(&Op::Memcpy.to_byte()));
        assert!(!scalar.ops.contains(&Op::Memmove.to_byte()));
        let promoted = must_ok_msg(crate::simplify::scalar_replace(scalar.view(), alloc), "SROA succeeds");
        must_ok_msg(verify::verify_in(promoted.view(), alloc), "promoted byval verifies");
        assert!(promoted.view().slots.is_empty());
        let after = must_ok_msg(run_in(promoted.view(), &[], TEST_FUEL, alloc), "promoted byval runs");
        assert!(matches!(after, Outcome::Returned(values) if values[..] == [Val::Int(14)]));
    }

    #[test]
    fn memory_arguments_require_compatible_layouts_even_for_always() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        for (kind, size, align, caller_size, expected) in [
            (ParamKind::Sret, 8, 3, 4, false),
            (ParamKind::Byval, 8, 3, 4, false),
            (ParamKind::Byval, 0, 0, 0, false),
            (ParamKind::Byval, 256, 4, 256, true),
            (ParamKind::Byval, 257, 0, 257, false),
            (ParamKind::Byval, 32, 5, 32, false),
        ] {
            let memory = |bytes| Param {
                kind,
                facts: Facts { size: bytes, align, ..Facts::default() },
                ..Param::of(Ty::PTR)
            };
            let mut b = Builder::<_, Full>::new_in(32, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[memory(size)], &[]);
            b.set_signature(sig);
            b.set_attrs(FnAttrs::default().with_inline(Inline::Always));
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let _ptr = b.param(Ty::PTR);
            b.ret(&[]);
            let callee = must_ok_msg(b.finish_checked(), "memory callee builds");

            let mut b = Builder::<_, Full>::new_in(32, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let call_sig = b.sig(Conv::C, Variadic::No, &[memory(caller_size)], &[]);
            let target = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let src = b.param(Ty::PTR);
            let _call = b.call(Flags::NONE, target, call_sig, &[src]);
            b.ret(&[]);
            let caller = must_ok_msg(b.finish_checked(), "memory caller builds");
            let mut bodies = guard_vec(cap::Vec::new(), alloc);
            bodies.push((body_id(1), caller));
            bodies.push((body_id(2), callee));
            let mut links = guard_vec(cap::Vec::new(), alloc);
            links.push((body_id(1), target, body_id(2)));
            let bank = LocalBank { bodies, links };
            let guided = must_ok_msg(inline_guided(
                bank.bodies[0].1.view(), body_id(1), &bank, &NoWeights, InlinePolicy::default(), alloc,
            ), "memory call plan");
            let out = guided.func.view();
            must_ok_msg(verify::verify_in(out, alloc), "memory call verifies");
            assert_eq!(out.ops.contains(&Op::Call.to_byte()), !expected);
            assert_eq!(out.ops.contains(&Op::Memcpy.to_byte()), expected);
            assert_eq!(out.slots.len(), usize::from(expected));
            if expected {
                assert_eq!((out.slots[0].size, out.slots[0].align), (size, align));
            }
        }
    }

    #[test]
    fn inlines_multi_return_wide_ptr_wrapper() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // Callee: `wide_wrap(p: ptr [NONNULL], len: i64) -> (ptr, i64)`
        // returns `(ptr_add(p, 8), sub(len, 1))`, mirroring `slice::iter` / `IntoIterator::into_iter`.
        let wide_wrap = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let p_param = Param {
                facts: Facts { bits: ParamFactsRec::NONNULL, ..Param::of(Ty::PTR).facts },
                ..Param::of(Ty::PTR)
            };
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[p_param, Param::of(Ty::I64)],
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            b.set_attrs(FnAttrs::default().with_inline(Inline::Hint));
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.param(Ty::PTR);
            let len = b.param(Ty::I64);
            let eight = b.iconst(Ty::I64, 8);
            let one = b.iconst(Ty::I64, 1);
            let next_p = b.ptr_add(Flags::INBOUNDS, p, eight);
            let next_len = b.binary(Op::Sub, Flags::NONE, len, one);
            b.ret(&[next_p, next_len]);
            must_ok_msg(b.finish_checked(), "wide_wrap builds")
        };

        // Caller: `caller(x: i64, y: i64, len: i64) -> i64`
        // spills `(x, y)` to a 16B slot, calls `wide_wrap(slot_addr, len)`, projects `(p2, len2)`,
        // loads `*p2` (which is `y`) and returns `y + len2`.
        let caller = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let own_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(own_sig);
            let call_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            );
            let callee_ref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let len = b.param(Ty::I64);
            let buf = b.slot(16, 3, SlotKind::Temp);
            let base = b.slot_addr(buf);
            b.store(Flags::NONE, x, base, 0, MemAttrs::aligned(3));
            b.store(Flags::NONE, y, base, 8, MemAttrs::aligned(3));
            let pair = b.call(Flags::NONE, callee_ref, call_sig, &[base, len]);
            let p2 = b.project(pair, 0);
            let len2 = b.project(pair, 1);
            let loaded_y = b.load(Ty::I64, Flags::NONE, p2, 0, MemAttrs::aligned(3));
            let sum = b.binary(Op::Add, Flags::NONE, loaded_y, len2);
            b.ret(&[sum]);
            must_ok_msg(b.finish_checked(), "caller builds")
        };

        // The inner pair's instruction number is past the end of this root.
        // Looking up its projection uses in the root would index the wrong body.
        let outer = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64); 3], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let target = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let len = b.param(Ty::I64);
            let sum = b.call(Flags::NONE, target, sig, &[x, y, len]);
            b.ret(&[sum]);
            must_ok_msg(b.finish_checked(), "outer wrapper builds")
        };
        let mut bodies = guard_vec(cap::Vec::new(), alloc);
        bodies.push((body_id(1), caller));
        bodies.push((body_id(2), wide_wrap));
        bodies.push((body_id(3), outer));
        let mut links = guard_vec(cap::Vec::new(), alloc);
        links.push((body_id(1), RefId(0), body_id(2)));
        links.push((body_id(3), RefId(0), body_id(1)));
        let bank = LocalBank { bodies, links };

        let nested = must_ok_msg(inline_guided(
            bank.bodies[2].1.view(), body_id(3), &bank, &NoWeights, InlinePolicy::default(), alloc,
        ), "nested multi-return inline");
        let nested_view = nested.func.view();
        must_ok_msg(verify::verify_in(nested_view, alloc), "nested multi-return output verifies");
        assert_eq!(nested.read[..], [body_id(1), body_id(2)]);
        assert!((0..nested_view.len()).all(|i| !matches!(nested_view.op(i), Op::Call | Op::Project)));

        let root_view = bank.bodies[0].1.view();
        let guided = must_ok_msg(inline_guided(
            root_view,
            body_id(1),
            &bank,
            &NoWeights,
            InlinePolicy::default(),
            alloc,
        ), "multi-return inline_guided succeeds");

        let out_view = guided.func.view();
        assert_eq!(guided.read[..], [body_id(2)]);
        assert_eq!((0..out_view.len()).filter(|&i| out_view.op(i) == Op::Call).count(), 0);
        assert_eq!((0..out_view.len()).filter(|&i| out_view.op(i) == Op::Project).count(), 0);
        must_ok_msg(verify::verify_in(out_view, alloc), "inlined multi-return func verifies");

        for (x, y, len) in [(10u128, 42u128, 5u128), (0, 99, 1), (7, 1000, 123)] {
            let args = [Val::Int(x), Val::Int(y), Val::Int(len)];
            let before = must_ok_msg(
                run_calls_in(root_view, body_id(1), &args, TEST_FUEL, &bank, alloc),
                "original runs",
            );
            let after = must_ok_msg(run_in(out_view, &args, TEST_FUEL, alloc), "inlined runs");
            assert_eq!(after, before);
            assert_eq!(must_ok_msg(run_in(nested_view, &args, TEST_FUEL, alloc), "nested runs"), before);
            assert_eq!(after, Outcome::<_>::Returned({
                let mut v = Vec::new_in(alloc);
                v.push(Val::Int(y + (len - 1)));
                v
            }));
        }
    }

    #[test]
    fn inlines_nested_partial_ord_lt_through_min() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // Leaf callee: `lt(&usize, &usize) -> bool (i8 zext)`
        let lt_fn = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let ref_param = Param {
                facts: Facts {
                    bits: ParamFactsRec::NONNULL | ParamFactsRec::READONLY,
                    ..Param::of(Ty::PTR).facts
                },
                ..Param::of(Ty::PTR)
            };
            let bool_ret = Param { ext: Ext::Zext, ..Param::of(Ty::I8) };
            let sig = b.sig(Conv::C, Variadic::No, &[ref_param, ref_param], &[bool_ret]);
            b.set_signature(sig);
            b.set_attrs(FnAttrs::default().with_inline(Inline::Always));
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(Ty::PTR);
            let rhs = b.param(Ty::PTR);
            let va = b.load(Ty::I64, Flags::NONE, a, 0, MemAttrs::aligned(3));
            let vb = b.load(Ty::I64, Flags::NONE, rhs, 0, MemAttrs::aligned(3));
            let cmp = b.icmp(IntCond::Ult, va, vb);
            let byte = b.convert(Op::Zext, Flags::NONE, Ty::I8, cmp);
            b.ret(&[byte]);
            must_ok_msg(b.finish_checked(), "lt builds")
        };

        // Mid callee: `min(self: i64, other: i64) -> i64`
        // spills `other` and `self` into stack slots, calls `lt(&other, &self) -> i8`, selects min.
        let min_fn = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let own_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(own_sig);
            b.set_attrs(FnAttrs::default().with_inline(Inline::Hint));
            let bool_ret = Param { ext: Ext::Zext, ..Param::of(Ty::I8) };
            let lt_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR)],
                &[bool_ret],
            );
            let lt_ref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let self_v = b.param(Ty::I64);
            let other_v = b.param(Ty::I64);
            let s_other = b.slot(8, 3, SlotKind::Temp);
            let s_self = b.slot(8, 3, SlotKind::Temp);
            let p_other = b.slot_addr(s_other);
            let p_self = b.slot_addr(s_self);
            b.store(Flags::NONE, other_v, p_other, 0, MemAttrs::aligned(3));
            b.store(Flags::NONE, self_v, p_self, 0, MemAttrs::aligned(3));
            let is_lt = b.call(Flags::NONE, lt_ref, lt_sig, &[p_other, p_self]);
            let zero = b.iconst(Ty::I8, 0);
            let cond = b.icmp(IntCond::Ne, is_lt, zero);
            let chosen = b.select(Flags::NONE, cond, other_v, self_v);
            b.ret(&[chosen]);
            must_ok_msg(b.finish_checked(), "min builds")
        };

        // Caller: `caller(x: i64, y: i64) -> i64` calls `min(x, y)`.
        let caller = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let min_ref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let m = b.call(Flags::NONE, min_ref, sig, &[x, y]);
            b.ret(&[m]);
            must_ok_msg(b.finish_checked(), "caller builds")
        };

        // Also build an `Op::Invoke` variant of `caller` (e.g. under `panic = unwind` with cleanup pad)
        // calling the unwind-free `min -> lt` chain.
        let invoke_caller = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let min_ref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            let normal = b.create_block(BlockKind::Normal);
            let pad = b.create_block(BlockKind::Cleanup);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let m = b.invoke(Flags::NONE, min_ref, sig, &[x, y], normal, pad);
            b.begin(pad);
            let exn = b.param(Ty::PTR);
            b.resume(exn);
            b.begin(normal);
            b.ret(&[m]);
            must_ok_msg(b.finish_checked(), "invoke_caller builds")
        };

        let mut bodies = guard_vec(cap::Vec::new(), alloc);
        bodies.push((body_id(1), caller));
        bodies.push((body_id(2), min_fn));
        bodies.push((body_id(3), lt_fn));
        bodies.push((body_id(4), invoke_caller));
        let mut links = guard_vec(cap::Vec::new(), alloc);
        links.push((body_id(1), RefId(0), body_id(2)));
        links.push((body_id(2), RefId(0), body_id(3)));
        links.push((body_id(4), RefId(0), body_id(2)));
        let bank = LocalBank { bodies, links };

        // 1. Direct `Op::Call`: both `min` and nested `lt` inline completely.
        let root_view = bank.bodies[0].1.view();
        let guided = must_ok_msg(inline_guided(
            root_view,
            body_id(1),
            &bank,
            &NoWeights,
            InlinePolicy::default(),
            alloc,
        ), "nested inline_guided succeeds");

        let out_view = guided.func.view();
        assert_eq!(guided.read[..], [body_id(2), body_id(3)]);
        assert_eq!((0..out_view.len()).filter(|&i| out_view.op(i) == Op::Call).count(), 0);
        must_ok_msg(verify(out_view), "nested inlined func verifies");

        for (x, y) in [(10u128, 3u128), (3, 10), (7, 7), (0, u128::from(u64::MAX))] {
            let args = [Val::Int(x), Val::Int(y)];
            let before = must_ok_msg(
                run_calls_in(root_view, body_id(1), &args, TEST_FUEL, &bank, alloc),
                "original runs",
            );
            let after = must_ok_msg(run_in(out_view, &args, TEST_FUEL, alloc), "inlined runs");
            assert_eq!(after, before);
            assert_eq!(after, Outcome::<_>::Returned({
                let mut v = Vec::new_in(alloc);
                v.push(Val::Int(x.min(y)));
                v
            }));
        }

        // 2. Unwind-free `Op::Invoke`: both `min` and nested `lt` inline completely with 0 invokes/calls.
        let inv_view = bank.bodies[3].1.view();
        let inv_guided = must_ok_msg(inline_guided(
            inv_view,
            body_id(4),
            &bank,
            &NoWeights,
            InlinePolicy::default(),
            alloc,
        ), "invoke nested inline_guided succeeds");
        let inv_out = inv_guided.func.view();
        assert_eq!(inv_guided.read[..], [body_id(2), body_id(3)]);
        assert_eq!(
            (0..inv_out.len())
                .filter(|&i| matches!(inv_out.op(i), Op::Call | Op::Invoke))
                .count(),
            0
        );
        must_ok_msg(verify(inv_out), "invoke inlined func verifies");
        for (x, y) in [(10u128, 3u128), (3, 10), (7, 7)] {
            let after = must_ok_msg(
                run_in(inv_out, &[Val::Int(x), Val::Int(y)], TEST_FUEL, alloc),
                "invoke inlined runs",
            );
            assert_eq!(after, Outcome::<_>::Returned({
                let mut v = Vec::new_in(alloc);
                v.push(Val::Int(x.min(y)));
                v
            }));
        }
    }

    #[test]
    fn inlines_unwinding_invoke_rewriting_call_and_call_indirect() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // Callee: `helper(x: i64, fn_ptr: ptr) -> i64`: calls opaque extern `ext(x)` and
        // `call_indirect fn_ptr(r)` — both may unwind!
        let helper = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let own_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::PTR)],
                &[Param::of(Ty::I64)],
            );
            let one_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(own_sig);
            b.set_attrs(FnAttrs::default().with_inline(Inline::Hint));
            let ext_ref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let fp = b.param(Ty::PTR);
            let r1 = b.call(Flags::NONE, ext_ref, one_sig, &[x]);
            let r2 = b.call_indirect(Flags::NONE, fp, one_sig, &[r1]);
            let sum = b.binary(Op::Add, Flags::NONE, r1, r2);
            b.ret(&[sum]);
            must_ok_msg(b.finish_checked(), "helper builds")
        };

        // Caller: `invoke helper(x, fp) -> normal, pad(Cleanup)`
        let caller = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::PTR)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let helper_ref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            let normal = b.create_block(BlockKind::Normal);
            let pad = b.create_block(BlockKind::Cleanup);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let fp = b.param(Ty::PTR);
            let res = b.invoke(Flags::NONE, helper_ref, sig, &[x, fp], normal, pad);
            b.begin(normal);
            b.ret(&[res]);
            b.begin(pad);
            let exc = b.param(Ty::PTR);
            b.resume(exc);
            must_ok_msg(b.finish_checked(), "caller builds")
        };

        let mut bodies = guard_vec(cap::Vec::new(), alloc);
        bodies.push((body_id(1), caller));
        bodies.push((body_id(2), helper));
        let mut links = guard_vec(cap::Vec::new(), alloc);
        links.push((body_id(1), RefId(0), body_id(2)));
        let bank = LocalBank { bodies, links };

        let guided = must_ok_msg(inline_guided(
            bank.bodies[0].1.view(),
            body_id(1),
            &bank,
            &NoWeights,
            InlinePolicy::default(),
            alloc,
        ), "unwinding invoke inline succeeds");
        let out = guided.func.view();
        must_ok_msg(verify(out), "rewritten unwinding invoke verifies");
        assert_eq!(guided.read[..], [body_id(2)]);
        assert_eq!((0..out.len()).filter(|&i| matches!(out.op(i), Op::Call | Op::CallIndirect)).count(), 0);
        assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::Invoke).count(), 1);
        assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::InvokeIndirect).count(), 1);
    }

    #[test]
    fn inlines_unwinding_invoke_with_callee_cleanup_and_resume() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // Callee has its own `Op::Invoke` -> `callee_pad(Cleanup)` which calls `drop_callee(p)`
        // (plain `Op::Call` inside cleanup — must NOT be rewritten to `Invoke`!) and then
        // executes `Op::Resume(exc)` (must be rewritten to `Jump(caller_pad_body, [exc])`).
        let callee = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let own_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            let drop_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[]);
            b.set_signature(own_sig);
            b.set_attrs(FnAttrs::default().with_inline(Inline::Hint));
            let may_panic = b.reference(RefKind::Func, 0);
            let drop_fn = b.reference(RefKind::Func, 1);
            let entry = b.create_block(BlockKind::Normal);
            let norm = b.create_block(BlockKind::Normal);
            let pad = b.create_block(BlockKind::Cleanup);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let r = b.invoke(Flags::NONE, may_panic, own_sig, &[x], norm, pad);
            b.begin(norm);
            let one = b.iconst(Ty::I64, 1);
            let r2 = b.binary(Op::Add, Flags::NONE, r, one);
            b.ret(&[r2]);
            b.begin(pad);
            let exc = b.param(Ty::PTR);
            b.call(Flags::NONE, drop_fn, drop_sig, &[x]);
            b.resume(exc);
            must_ok_msg(b.finish_checked(), "callee builds")
        };

        // Caller invokes `callee(x)` with its own `caller_pad(Cleanup)` that runs `drop_caller(x)`
        // and resumes.
        let caller = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let own_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            let drop_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[]);
            b.set_signature(own_sig);
            let callee_ref = b.reference(RefKind::Func, 0);
            let drop_caller = b.reference(RefKind::Func, 1);
            let entry = b.create_block(BlockKind::Normal);
            let norm = b.create_block(BlockKind::Normal);
            let pad = b.create_block(BlockKind::Cleanup);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let r = b.invoke(Flags::NONE, callee_ref, own_sig, &[x], norm, pad);
            b.begin(norm);
            b.ret(&[r]);
            b.begin(pad);
            let exc = b.param(Ty::PTR);
            b.call(Flags::NONE, drop_caller, drop_sig, &[x]);
            b.resume(exc);
            must_ok_msg(b.finish_checked(), "caller builds")
        };

        let mut bodies = guard_vec(cap::Vec::new(), alloc);
        bodies.push((body_id(1), caller));
        bodies.push((body_id(2), callee));
        let mut links = guard_vec(cap::Vec::new(), alloc);
        links.push((body_id(1), RefId(0), body_id(2)));
        let bank = LocalBank { bodies, links };

        let guided = must_ok_msg(inline_guided(
            bank.bodies[0].1.view(),
            body_id(1),
            &bank,
            &NoWeights,
            InlinePolicy::default(),
            alloc,
        ), "callee with cleanup+resume inlines cleanly");
        let out = guided.func.view();
        must_ok_msg(verify(out), "inlined cleanup+resume verifies");
        assert_eq!(guided.read[..], [body_id(2)]);
        // Only caller's final `Op::Resume` remains; callee's `Op::Resume` became `Op::Jump` into
        // caller's split `BlockKind::Cold` cleanup body!
        assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::Resume).count(), 1);
        // Both cleanup drops stay plain `Op::Call` (never rewritten to `Op::Invoke`).
        assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::Call).count(), 2);
        // `may_panic` stays `Op::Invoke` to callee's cleanup pad.
        assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::Invoke).count(), 1);
    }

    #[test]
    fn inlines_three_level_nested_invoke_call_resume_chain() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // Leaf `c`: calls opaque `ext(x)` (plain `Op::Call`) AND invokes `ext2(x)` with cleanup+resume.
        let leaf_c = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            b.set_attrs(FnAttrs::default().with_inline(Inline::Hint));
            let ext1 = b.reference(RefKind::Func, 0);
            let ext2 = b.reference(RefKind::Func, 1);
            let entry = b.create_block(BlockKind::Normal);
            let norm = b.create_block(BlockKind::Normal);
            let pad = b.create_block(BlockKind::Cleanup);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.call(Flags::NONE, ext1, sig, &[x]);
            let z = b.invoke(Flags::NONE, ext2, sig, &[y], norm, pad);
            b.begin(norm);
            b.ret(&[z]);
            b.begin(pad);
            let exc = b.param(Ty::PTR);
            b.resume(exc);
            must_ok_msg(b.finish_checked(), "leaf_c builds")
        };

        // Mid `mid_b`: calls `leaf_c(x)` via plain `Op::Call` (inherits `top_a`'s unwind pad!).
        let mid_b = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            b.set_attrs(FnAttrs::default().with_inline(Inline::Hint));
            let c_ref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let r = b.call(Flags::NONE, c_ref, sig, &[x]);
            b.ret(&[r]);
            must_ok_msg(b.finish_checked(), "mid_b builds")
        };

        // Top `top_a`: invokes `mid_b(x)` with `pad_a(Cleanup)`.
        let top_a = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let b_ref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            let norm = b.create_block(BlockKind::Normal);
            let pad = b.create_block(BlockKind::Cleanup);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let r = b.invoke(Flags::NONE, b_ref, sig, &[x], norm, pad);
            b.begin(norm);
            b.ret(&[r]);
            b.begin(pad);
            let exc = b.param(Ty::PTR);
            b.resume(exc);
            must_ok_msg(b.finish_checked(), "top_a builds")
        };

        let mut bodies = guard_vec(cap::Vec::new(), alloc);
        bodies.push((body_id(1), top_a));
        bodies.push((body_id(2), mid_b));
        bodies.push((body_id(3), leaf_c));
        let mut links = guard_vec(cap::Vec::new(), alloc);
        links.push((body_id(1), RefId(0), body_id(2)));
        links.push((body_id(2), RefId(0), body_id(3)));
        let bank = LocalBank { bodies, links };

        let guided = must_ok_msg(inline_guided(
            bank.bodies[0].1.view(),
            body_id(1),
            &bank,
            &NoWeights,
            InlinePolicy::default(),
            alloc,
        ), "3-level nested invoke/call/resume inlines");
        let out = guided.func.view();
        must_ok_msg(verify(out), "3-level nested unwinding LIR verifies");
        assert_eq!(guided.read[..], [body_id(2), body_id(3)]);
        // `ext1` became `Op::Invoke` to `top_a`'s pad, `ext2` stayed `Op::Invoke` to `leaf_c`'s pad.
        assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::Call).count(), 0);
        assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::Invoke).count(), 2);
        assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::Resume).count(), 1);
    }

    #[test]
    fn always_inline_catch_stays_out_of_cleanup_calls() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        for kind in [BlockKind::Cleanup, BlockKind::Terminate] {
            // An indirect invoke keeps the callee closed, so the trivial inliner
            // cannot reject it merely for having an external function reference.
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            b.set_attrs(FnAttrs::default().with_inline(Inline::Always));
            let entry = b.create_block(BlockKind::Normal);
            let normal = b.create_block(BlockKind::Normal);
            let catch = b.create_block(BlockKind::Catch);
            b.begin(entry);
            let f = b.param(Ty::PTR);
            b.invoke_indirect(Flags::NONE, f, sig, &[f], normal, catch);
            b.begin(normal);
            b.ret(&[]);
            b.begin(catch);
            let _exc = b.param(Ty::PTR);
            b.ret(&[]);
            let callee = must_ok_msg(b.finish_checked(), "closed catch callee");

            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let target = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            let normal = b.create_block(BlockKind::Normal);
            let pad = b.create_block(kind);
            b.begin(entry);
            let f = b.param(Ty::PTR);
            b.invoke_indirect(Flags::NONE, f, sig, &[f], normal, pad);
            b.begin(normal);
            b.call(Flags::NONE, target, sig, &[f]);
            b.ret(&[]);
            b.begin(pad);
            let exc = b.param(Ty::PTR);
            b.call(Flags::NONE, target, sig, &[f]);
            if kind == BlockKind::Cleanup {
                b.resume(exc);
            } else {
                b.trap(0);
            }
            let caller = must_ok_msg(b.finish_checked(), "caller with normal and cleanup calls");

            let mut bodies = guard_vec(cap::Vec::new(), alloc);
            bodies.push((body_id(1), caller));
            bodies.push((body_id(2), callee));
            let mut links = guard_vec(cap::Vec::new(), alloc);
            links.push((body_id(1), target, body_id(2)));
            let bank = LocalBank { bodies, links };
            let root = bank.bodies[0].1.view();
            let trivial = must_ok_msg(inline_trivial(root, body_id(1), &bank, TRIVIAL, alloc), "trivial");
            let guided = must_ok_msg(
                inline_guided(root, body_id(1), &bank, &NoWeights, InlinePolicy::default(), alloc),
                "guided",
            );
            for out in [trivial.func.view(), guided.func.view()] {
                must_ok_msg(verify(out), "cleanup call preserved");
                let mut calls = (0..out.len()).filter(|&i| out.op(i) == Op::Call);
                let at = must_some_msg(calls.next(), "cleanup call remains");
                assert_eq!(out.block_kind(Block(must_some_msg(block_of_inst(out, at), "call block"))), kind);
                assert_eq!(calls.next(), None, "the normal call should inline");
            }
        }
    }

    #[test]
    fn catch_invoke_inlines_plain_calls_but_refuses_inner_eh_shadowing() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // Plain-call callee: safe to inline into `BlockKind::Catch` (Call -> Invoke(..., catch_pad)).
        let plain_callee = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            b.set_attrs(FnAttrs::default().with_inline(Inline::Hint));
            let ext = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let r = b.call(Flags::NONE, ext, sig, &[x]);
            b.ret(&[r]);
            must_ok_msg(b.finish_checked(), "plain_callee builds")
        };

        // Inner-cleanup callee: must NOT inline into `BlockKind::Catch` (would shadow Phase 1 Catch).
        let eh_callee = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            b.set_attrs(FnAttrs::default().with_inline(Inline::Hint));
            let ext = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            let norm = b.create_block(BlockKind::Normal);
            let pad = b.create_block(BlockKind::Cleanup);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let r = b.invoke(Flags::NONE, ext, sig, &[x], norm, pad);
            b.begin(norm);
            b.ret(&[r]);
            b.begin(pad);
            let exc = b.param(Ty::PTR);
            b.resume(exc);
            must_ok_msg(b.finish_checked(), "eh_callee builds")
        };

        let make_catch_caller = || {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let target = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            let norm = b.create_block(BlockKind::Normal);
            let catch = b.create_block(BlockKind::Catch);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let r = b.invoke(Flags::NONE, target, sig, &[x], norm, catch);
            b.begin(norm);
            b.ret(&[r]);
            b.begin(catch);
            let _exc = b.param(Ty::PTR);
            let zero = b.iconst(Ty::I64, 0);
            b.ret(&[zero]);
            must_ok_msg(b.finish_checked(), "catch caller builds")
        };

        let mut bodies = guard_vec(cap::Vec::new(), alloc);
        bodies.push((body_id(1), make_catch_caller()));
        bodies.push((body_id(2), plain_callee));
        bodies.push((body_id(3), make_catch_caller()));
        bodies.push((body_id(4), eh_callee));
        let mut links = guard_vec(cap::Vec::new(), alloc);
        links.push((body_id(1), RefId(0), body_id(2)));
        links.push((body_id(3), RefId(0), body_id(4)));
        let bank = LocalBank { bodies, links };

        let ok_inlined = must_ok_msg(inline_guided(
            bank.bodies[0].1.view(),
            body_id(1),
            &bank,
            &NoWeights,
            InlinePolicy::default(),
            alloc,
        ), "plain callee into catch succeeds");
        must_ok_msg(verify(ok_inlined.func.view()), "plain callee inlined into catch verifies");
        assert_eq!(ok_inlined.read[..], [body_id(2)]);

        let refused_shadow = must_ok_msg(inline_guided(
            bank.bodies[2].1.view(),
            body_id(3),
            &bank,
            &NoWeights,
            InlinePolicy::default(),
            alloc,
        ), "inner-eh callee into catch stays un-inlined cleanly");
        must_ok_msg(verify(refused_shadow.func.view()), "un-inlined catch caller verifies");
        assert!(refused_shadow.read.is_empty());
    }

    #[test]
    fn inlines_multi_return_unwinding_invoke() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // Multi-return callee `(ptr, i64) -> (ptr, i64)` with an un-inlined `Call` that may unwind.
        let callee = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            );
            let check_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            b.set_attrs(FnAttrs::default().with_inline(Inline::Hint));
            let check_fn = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let p = b.param(Ty::PTR);
            let len = b.param(Ty::I64);
            let new_len = b.call(Flags::NONE, check_fn, check_sig, &[len]);
            b.ret(&[p, new_len]);
            must_ok_msg(b.finish_checked(), "multi-ret unwinding callee builds")
        };

        let caller = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let own_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            let call_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
            );
            b.set_signature(own_sig);
            let callee_ref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            let norm = b.create_block(BlockKind::Normal);
            let pad = b.create_block(BlockKind::Cleanup);
            b.begin(entry);
            let p = b.param(Ty::PTR);
            let len = b.param(Ty::I64);
            let pair = b.invoke(Flags::NONE, callee_ref, call_sig, &[p, len], norm, pad);
            b.begin(norm);
            let _p2 = b.project(pair, 0);
            let len2 = b.project(pair, 1);
            b.ret(&[len2]);
            b.begin(pad);
            let exc = b.param(Ty::PTR);
            b.resume(exc);
            must_ok_msg(b.finish_checked(), "multi-ret invoke caller builds")
        };

        let mut bodies = guard_vec(cap::Vec::new(), alloc);
        bodies.push((body_id(1), caller));
        bodies.push((body_id(2), callee));
        let mut links = guard_vec(cap::Vec::new(), alloc);
        links.push((body_id(1), RefId(0), body_id(2)));
        let bank = LocalBank { bodies, links };

        let guided = must_ok_msg(inline_guided(
            bank.bodies[0].1.view(),
            body_id(1),
            &bank,
            &NoWeights,
            InlinePolicy::default(),
            alloc,
        ), "multi-ret unwinding invoke inlines");
        let out = guided.func.view();
        must_ok_msg(verify(out), "multi-ret unwinding invoke verifies");
        assert_eq!(guided.read[..], [body_id(2)]);
        assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::Project).count(), 0);
        assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::Call).count(), 0);
        assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::Invoke).count(), 1);
    }

    #[test]
    fn inlining_variadic_c_call_into_invoke_keeps_plain_call() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // Callee wraps a C-variadic call (like `fcntl(fd, cmd, arg)`).
        let callee = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
            let var_sig = b.sig(Conv::C, Variadic::Yes, &[Param::of(Ty::I32), Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
            b.set_signature(sig);
            b.set_attrs(FnAttrs::default().with_inline(Inline::Hint));
            let ext_fcntl = b.reference(RefKind::Func, 99);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let fd = b.param(Ty::I32);
            let cmd = b.iconst(Ty::I32, 2);
            let arg = b.iconst(Ty::I32, 1);
            let r = b.call(Flags::NONE, ext_fcntl, var_sig, &[fd, cmd, arg]);
            b.ret(&[r]);
            must_ok_msg(b.finish_checked(), "variadic wrapper callee builds")
        };

        // Caller calls `callee` via `Op::Invoke` with a cleanup landing pad.
        let caller = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I32)], &[Param::of(Ty::I32)]);
            b.set_signature(sig);
            let callee_ref = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            let norm = b.create_block(BlockKind::Normal);
            let pad = b.create_block(BlockKind::Cleanup);
            b.begin(entry);
            let fd = b.param(Ty::I32);
            let r = b.invoke(Flags::NONE, callee_ref, sig, &[fd], norm, pad);
            b.begin(norm);
            b.ret(&[r]);
            b.begin(pad);
            let exc = b.param(Ty::PTR);
            b.resume(exc);
            must_ok_msg(b.finish_checked(), "invoke caller builds")
        };

        let mut bodies = guard_vec(cap::Vec::new(), alloc);
        bodies.push((body_id(1), caller));
        bodies.push((body_id(2), callee));
        let mut links = guard_vec(cap::Vec::new(), alloc);
        links.push((body_id(1), RefId(0), body_id(2)));
        let bank = LocalBank { bodies, links };

        let guided = must_ok_msg(inline_guided(
            bank.bodies[0].1.view(),
            body_id(1),
            &bank,
            &NoWeights,
            InlinePolicy::default(),
            alloc,
        ), "variadic wrapper inlines into invoke caller");
        let out = guided.func.view();
        must_ok_msg(verify(out), "inlined variadic call verifies");
        assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::Call).count(), 1, "variadic C call must stay Op::Call");
        assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::Invoke).count(), 0, "variadic C call must never be promoted to Op::Invoke");
    }

    fn unary_body<A: Allocator + Copy>(alloc: A, inline: Inline, adds: usize, calls: &[usize]) -> Func<A> {
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        b.set_attrs(FnAttrs::default().with_inline(inline));
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let mut value = x;
        for _ in 0..adds {
            value = b.binary(Op::Add, Flags::NONE, value, x);
        }
        for (place, &count) in calls.iter().enumerate() {
            let target = b.reference(RefKind::Func, must_ok(u32::try_from(place)));
            for _ in 0..count {
                value = b.call(Flags::NONE, target, sig, &[value]);
            }
        }
        b.ret(&[value]);
        must_ok_msg(b.finish_checked(), "unary body builds")
    }

    #[test]
    fn stale_summary_cannot_move_stack_operations_into_caller() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let caller = unary_body(alloc, Inline::None, 0, &[1]);
        let earlier = unary_body(alloc, Inline::Always, 1, &[]);
        let mut summaries = new_map(&alloc);
        let _previous = summaries.insert(body_id(2), FnSummary::compute(earlier.view(), &alloc));

        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        b.set_attrs(FnAttrs::default().with_inline(Inline::Always));
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let _saved = b.stack_save();
        b.ret(&[x]);
        let mut bodies = guard_vec(cap::Vec::new(), alloc);
        bodies.push((body_id(2), must_ok_msg(b.finish_checked(), "stack save builds")));
        let mut links = guard_vec(cap::Vec::new(), alloc);
        links.push((body_id(1), RefId(0), body_id(2)));
        let bank = LocalBank { bodies, links };
        let guided = must_ok_msg(inline_guided_with_cache(
            caller.view(), body_id(1), &bank, &NoWeights, InlinePolicy::default(), &mut summaries, alloc,
        ), "stale summary must leave the call intact");
        assert!(guided.read.is_empty());
        assert!(guided.func.ops.contains(&Op::Call.to_byte()));
        assert!(!guided.func.ops.contains(&Op::StackSave.to_byte()));
    }

    #[test]
    fn stale_closed_summary_cannot_import_a_residual_call() {
        let alloc = blaze_own::testing::heap().alloc();
        let caller = unary_body(alloc, Inline::None, 0, &[1]);
        let earlier = unary_body(alloc, Inline::Always, 1, &[]);
        let mut summaries = new_map(&alloc);
        let _previous = summaries.insert(body_id(2), FnSummary::compute(earlier.view(), &alloc));
        let mut bodies = guard_vec(cap::Vec::new(), alloc);
        bodies.push((body_id(2), unary_body(alloc, Inline::Always, 0, &[1])));
        let mut links = guard_vec(cap::Vec::new(), alloc);
        links.push((body_id(1), RefId(0), body_id(2)));
        let bank = LocalBank { bodies, links };
        let policy = InlinePolicy { allow_external_refs: false, ..InlinePolicy::default() };
        let guided = must_ok_msg(inline_guided_with_cache(
            caller.view(), body_id(1), &bank, &NoWeights, policy, &mut summaries, alloc,
        ), "prune the open callee before emitting the splice");
        assert!(guided.read.is_empty());
        assert!(guided.func.ops.contains(&Op::Call.to_byte()));
    }

    #[test]
    fn escaping_data_addresses_stay_shared_with_residual_calls() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        for (relocated, repeated) in [(false, false), (false, true), (true, true)] {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
            b.set_signature(sig);
            b.set_attrs(FnAttrs::default().with_inline(if repeated { Inline::None } else { Inline::Always }));
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let plain = b.data(b"same", 0, &[]);
            let data = if relocated {
                let reloc = crate::builder::DataReloc { offset: 0, target: plain, addend: 0 };
                b.data(&[0; 8], 3, &[reloc])
            } else {
                plain
            };
            let ptr = b.data_addr(data);
            let result = if relocated {
                b.load(Ty::PTR, Flags::NONE, ptr, 0, MemAttrs::aligned(3))
            } else {
                ptr
            };
            b.ret(&[result]);
            let callee = must_ok_msg(b.finish_checked(), "data provider builds");

            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I1)]);
            b.set_signature(sig);
            let call_sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
            let target = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let left = b.call(Flags::NONE, target, call_sig, &[]);
            let right = if repeated {
                b.call(Flags::NONE, target, call_sig, &[])
            } else {
                let own = b.data(b"same", 0, &[]);
                b.data_addr(own)
            };
            let equal = b.icmp(IntCond::Eq, left, right);
            b.ret(&[equal]);
            let caller = must_ok_msg(b.finish_checked(), "comparison builds");
            let mut bodies = guard_vec(cap::Vec::new(), alloc);
            bodies.push((body_id(2), callee));
            let mut links = guard_vec(cap::Vec::new(), alloc);
            links.push((body_id(1), target, body_id(2)));
            let bank = LocalBank { bodies, links };
            let before = must_ok_msg(
                run_calls_in(caller.view(), body_id(1), &[], TEST_FUEL, &bank, alloc),
                "original comparison runs",
            );
            // Budget for one copy only. Splicing just the first call would
            // make it compare unequal to the out-of-line second result.
            let policy = InlinePolicy { max_growth: 3, ..InlinePolicy::default() };
            let guided = must_ok_msg(inline_guided(
                caller.view(), body_id(1), &bank, &NoWeights, policy, alloc,
            ), "plan data provider");
            assert!(guided.read.is_empty());
            let after = must_ok_msg(
                run_calls_in(guided.func.view(), body_id(1), &[], TEST_FUEL, &bank, alloc),
                "comparison runs",
            );
            assert_eq!(after, before);
            assert!(matches!(after, Outcome::Returned(values) if values[..] == [Val::Int(u128::from(repeated))]));
        }
    }

    #[test]
    fn private_data_loads_still_inline_and_share_one_copy() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let caller = unary_body(alloc, Inline::None, 0, &[2]);
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let _x = b.param(Ty::I64);
        let data = b.data(&42u64.to_le_bytes(), 3, &[]);
        let ptr = b.data_addr(data);
        let value = b.load(Ty::I64, Flags::NONE, ptr, 0, MemAttrs::aligned(3));
        b.ret(&[value]);
        let mut bodies = guard_vec(cap::Vec::new(), alloc);
        bodies.push((body_id(2), must_ok_msg(b.finish_checked(), "data load builds")));
        let mut links = guard_vec(cap::Vec::new(), alloc);
        links.push((body_id(1), RefId(0), body_id(2)));
        let bank = LocalBank { bodies, links };
        let result = must_ok_msg(inline_trivial(caller.view(), body_id(1), &bank, TRIVIAL, alloc), "inline data loads");
        assert!(!result.func().ops.contains(&Op::Call.to_byte()));
        assert_eq!(result.func().datas.len(), 1);
        let after = must_ok_msg(run_in(result.func().view(), &[Val::Int(0)], TEST_FUEL, alloc), "loads run");
        assert!(matches!(after, Outcome::Returned(values) if values[..] == [Val::Int(42)]));
    }

    #[test]
    fn repeated_copies_respect_profile_heat_and_loop_runs() {
        struct Weight(u64);
        impl SiteWeights for Weight {
            fn weight(&self, _caller: BodyId, _site_inst: u32) -> u64 {
                self.0
            }
        }

        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        enum Shape {
            Straight,
            LoopBlock,
            LoopChain,
            LoopWithExits,
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let policy = InlinePolicy::default();
        let hot = policy.hot_weight_threshold;
        // Each helper has a parameter and return in addition to its adds.
        for (shape, inline, adds, weight, expected_calls) in [
            (Shape::Straight, Inline::None, TINY_INSTS - 1, hot - 1, 3),
            (Shape::Straight, Inline::None, TINY_INSTS - 1, hot, 1),
            (Shape::Straight, Inline::Always, TINY_INSTS - 1, 1, 0),
            (Shape::Straight, Inline::None, TINY_INSTS - 2, 1, 0),
            (Shape::Straight, Inline::Hint, 38, 1, 0),
            (Shape::Straight, Inline::Hint, 39, 1, 3),
            (Shape::LoopBlock, Inline::None, 30, 1, 0),
            (Shape::LoopChain, Inline::None, 30, 1, 0),
            (Shape::LoopWithExits, Inline::None, 30, 1, 3),
        ] {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let target = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            let head = b.create_block(BlockKind::Normal);
            let exit = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let zero = b.iconst(Ty::I64, 0);
            b.jump((head, &[x]));
            b.begin(head);
            let mut value = b.param(Ty::I64);
            for i in 0..5 {
                if i > 0 && shape != Shape::LoopBlock {
                    let next = b.create_block(BlockKind::Normal);
                    if shape == Shape::LoopWithExits {
                        let more = b.icmp(IntCond::Ne, value, zero);
                        b.br(Flags::NONE, more, (next, &[]), (exit, &[value]));
                    } else {
                        b.jump((next, &[]));
                    }
                    b.begin(next);
                }
                value = b.call(Flags::NONE, target, sig, &[value]);
            }
            if shape == Shape::Straight {
                b.jump((exit, &[value]));
            } else {
                let again = b.icmp(IntCond::Ne, value, x);
                b.br(Flags::NONE, again, (head, &[value]), (exit, &[value]));
            }
            b.begin(exit);
            let result = b.param(Ty::I64);
            b.ret(&[result]);
            let mut bodies = guard_vec(cap::Vec::new(), alloc);
            bodies.push((body_id(1), must_ok_msg(b.finish_checked(), "repeated caller builds")));
            bodies.push((body_id(2), unary_body(alloc, inline, adds, &[])));
            let mut links = guard_vec(cap::Vec::new(), alloc);
            links.push((body_id(1), target, body_id(2)));
            let bank = LocalBank { bodies, links };
            let guided = must_ok_msg(inline_guided(
                bank.bodies[0].1.view(), body_id(1), &bank, &Weight(weight), policy, alloc,
            ), "repeated calls inline");
            let out = guided.func.view();
            must_ok_msg(verify::verify_in(out, alloc), "repeated caller verifies");
            assert_eq!(
                (0..out.len()).filter(|&i| out.op(i) == Op::Call).count(),
                expected_calls,
                "{shape:?}, {adds} adds, weight {weight}",
            );
        }
    }

    #[test]
    fn repeated_copy_budget_is_per_callee() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut bodies = guard_vec(cap::Vec::new(), alloc);
        bodies.push((body_id(1), unary_body(alloc, Inline::None, 0, &[3, 3])));
        bodies.push((body_id(2), unary_body(alloc, Inline::None, 30, &[])));
        bodies.push((body_id(3), unary_body(alloc, Inline::None, 31, &[])));
        let mut links = guard_vec(cap::Vec::new(), alloc);
        links.push((body_id(1), RefId(0), body_id(2)));
        links.push((body_id(1), RefId(1), body_id(3)));
        let bank = LocalBank { bodies, links };
        let guided = must_ok_msg(inline_guided(
            bank.bodies[0].1.view(), body_id(1), &bank, &NoWeights, InlinePolicy::default(), alloc,
        ), "both callees inline");
        let out = guided.func.view();
        must_ok_msg(verify::verify_in(out, alloc), "two-callee output verifies");
        assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::Call).count(), 2);
        assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::Add).count(), 2 * (30 + 31));
    }

    #[test]
    fn always_requires_a_subset_of_root_features() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        for (required, available, expected) in [
            ("", "+avx2", true),
            ("+fma,+avx", "+avx,+avx2,+fma", true),
            ("+avx", "+avx2", false),
            ("+avx", "+avx,-avx", false),
            ("-avx", "-avx", true),
            ("-avx", "+avx", false),
            ("+fma", "", false),
        ] {
            let mut caller = unary_body(alloc, Inline::None, 0, &[1]);
            caller.features.extend_from_slice(available.as_bytes());
            let mut leaf = unary_body(alloc, Inline::Always, 1, &[]);
            leaf.features.extend_from_slice(required.as_bytes());
            let mut bodies = guard_vec(cap::Vec::new(), alloc);
            bodies.push((body_id(1), caller));
            bodies.push((body_id(2), leaf));
            let mut links = guard_vec(cap::Vec::new(), alloc);
            links.push((body_id(1), RefId(0), body_id(2)));
            let bank = LocalBank { bodies, links };
            let guided = must_ok_msg(inline_guided(
                bank.bodies[0].1.view(), body_id(1), &bank, &NoWeights, InlinePolicy::default(), alloc,
            ), "feature-aware inlining");
            let out = guided.func.view();
            must_ok_msg(verify::verify_in(out, alloc), "feature-aware output verifies");
            assert_eq!(out.features, available.as_bytes());
            assert_eq!(!guided.read.is_empty(), expected);
            assert_eq!(out.ops.contains(&Op::Call.to_byte()), !expected);
        }
    }

    #[test]
    fn large_caller_inlines_tiny_leaves_and_six_deep_always_chain() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut bodies = guard_vec(cap::Vec::new(), alloc);
        let mut links = guard_vec(cap::Vec::new(), alloc);
        bodies.push((body_id(1), unary_body(alloc, Inline::None, 1000, &[100, 1])));
        bodies.push((body_id(2), unary_body(alloc, Inline::None, 22, &[])));
        assert_eq!(bodies[1].1.view().len(), 24);
        links.push((body_id(1), RefId(0), body_id(2)));
        links.push((body_id(1), RefId(1), body_id(3)));
        for tag in 3..8 {
            bodies.push((body_id(tag), unary_body(alloc, Inline::Always, 0, &[1])));
            links.push((body_id(tag), RefId(0), body_id(tag + 1)));
        }
        // The last body alone exceeds both the normal callee limit and the soft budget.
        bodies.push((body_id(8), unary_body(alloc, Inline::Always, 512, &[])));
        let bank = LocalBank { bodies, links };
        let policy = InlinePolicy { max_callee_insts: 24, max_growth: 512, ..InlinePolicy::default() };
        let guided = must_ok_msg(
            inline_guided(bank.bodies[0].1.view(), body_id(1), &bank, &NoWeights, policy, alloc),
            "large caller inlines",
        );
        let out = guided.func.view();
        must_ok_msg(verify::verify_in(out, alloc), "large caller verifies");
        assert_eq!(guided.read.len(), 7);
        assert!((0..out.len()).all(|i| out.op(i) != Op::Call));
    }

    #[test]
    fn always_calls_stop_before_midopt_block_limit() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut bodies = guard_vec(cap::Vec::new(), alloc);
        bodies.push((body_id(1), unary_body(alloc, Inline::None, 0, &[MAX_CALLER_BLOCKS / 2])));
        bodies.push((body_id(2), unary_body(alloc, Inline::Always, 0, &[])));
        let mut links = guard_vec(cap::Vec::new(), alloc);
        links.push((body_id(1), RefId(0), body_id(2)));
        let bank = LocalBank { bodies, links };
        let guided = must_ok_msg(inline_guided(
            bank.bodies[0].1.view(), body_id(1), &bank, &NoWeights, InlinePolicy::default(), alloc,
        ), "repeated calls inline");
        let out = guided.func.view();
        must_ok_msg(verify::verify_in(out, alloc), "block-bounded output verifies");
        // One original block plus two per splice leaves the last call intact.
        assert_eq!(out.blocks(), MAX_CALLER_BLOCKS - 1);
        assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::Call).count(), 1);
    }

    #[test]
    fn always_fanout_respects_total_caller_ceiling() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut bodies = guard_vec(cap::Vec::new(), alloc);
        let mut links = guard_vec(cap::Vec::new(), alloc);
        // Leave room for a few splices. Each adds a continuation parameter as well as its body.
        bodies.push((body_id(1), unary_body(alloc, Inline::None, MAX_CALLER_INSTS - 67, &[1])));
        for tag in 2..7 {
            bodies.push((body_id(tag), unary_body(alloc, Inline::Always, 0, &[4])));
            links.push((body_id(tag - 1), RefId(0), body_id(tag)));
        }
        bodies.push((body_id(7), unary_body(alloc, Inline::Always, 1, &[])));
        links.push((body_id(6), RefId(0), body_id(7)));
        let bank = LocalBank { bodies, links };
        let root = bank.bodies[0].1.view();
        let guided = must_ok_msg(
            inline_guided(root, body_id(1), &bank, &NoWeights, InlinePolicy::default(), alloc),
            "bounded fanout inlines",
        );
        let out = guided.func.view();
        must_ok_msg(verify::verify_in(out, alloc), "bounded fanout verifies");
        // Equal scores prefer shallower sites. Ten six-instruction splices
        // each replace one call with four before a leaf becomes reachable.
        assert_eq!(out.len(), MAX_CALLER_INSTS - 4);
        assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::Call).count(), 31);
    }

    #[test]
    fn always_stops_at_direct_and_mutual_recursion() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        for direct in [true, false] {
            let mut bodies = guard_vec(cap::Vec::new(), alloc);
            let mut links = guard_vec(cap::Vec::new(), alloc);
            bodies.push((body_id(1), unary_body(alloc, Inline::Always, 0, &[1])));
            bodies.push((body_id(2), unary_body(alloc, Inline::Always, 0, &[1])));
            links.push((body_id(1), RefId(0), body_id(if direct { 1 } else { 2 })));
            links.push((body_id(2), RefId(0), body_id(1)));
            let bank = LocalBank { bodies, links };
            let guided = must_ok_msg(inline_guided(
                bank.bodies[0].1.view(), body_id(1), &bank, &NoWeights, InlinePolicy::default(), alloc,
            ), "recursive plan");
            let out = guided.func.view();
            must_ok_msg(verify::verify_in(out, alloc), "recursive output verifies");
            assert_eq!(out.blocks(), if direct { 1 } else { 3 });
            assert_eq!((0..out.len()).filter(|&i| out.op(i) == Op::Call).count(), 1);
        }
    }
}
