//! Monomorphic region planning for checked generic source bodies.
//!
//! Catches automatically for ANY generic Rust-ABI function (`>= 1` generic parameter):
//! 1. **Root block concrete suffixes** (e.g. after `let p = p.as_ref();` or `let s = s.into();`):
//!    generic prefix stays in the entry thunk, concrete suffix is outlined 1× across all
//!    monomorphizations, and generic params (`p: P`) drop in the thunk *after* the outlined helper
//!    returns (and on unwind cleanup), preserving exact Rust drop order.
//! 2. **Cold / error / panic diverging concrete suffixes** (`!` type inside generic containers /
//!    functions): concrete diverging subtrees touching only concrete `Copy` locals are outlined
//!    1× across all `T`.

use core::alloc::Allocator;

use blaze_own::{Alloc, Erased, cap::Vec as CapVec};
use crate::guarded::{Guarded, guard, scratch as scratch_vec};
use blaze_typeck::{
    AdjustKind, BodyView, Checked, Def, Expr, ExprId, FnPtrHeader, FnSig, ItemKey, List,
    PNode, PTy, PTys, Pat, PatId, PortableTys, StableHasher, Stmt, StructBase,
};

use crate::checked_lookup::{adjustments, expr_def};
use crate::instance::{PtyMap, each_child_cap, type_id_hash};
use crate::{Adts, BuildError, MonoOutlineTarget, Subst, UsingCap, UsingCapList, copy_written};

/// Outlining policy for checked source. Reflection exclusions use stable item keys because
/// no AIR item table exists yet.
#[derive(Clone, Copy, Debug)]
pub struct OutlineOpts<'a> {
    pub generic_param_count: u32,
    pub min_stmts: u32,
    pub min_blocks: u32,
    pub min_cold_stmts: u32,
    pub min_cold_blocks: u32,
    pub max_live_ins: u32,
    pub is_rust_abi: bool,
    pub has_inline_for: bool,
    pub reflection_items: &'a [ItemKey],
}

impl OutlineOpts<'static> {
    pub const fn for_generic(generic_param_count: u32) -> Self {
        Self {
            generic_param_count,
            min_stmts: 12,
            min_blocks: 3,
            min_cold_stmts: 4,
            min_cold_blocks: 2,
            max_live_ins: 16,
            is_rust_abi: true,
            has_inline_for: false,
            reflection_items: &[],
        }
    }
}

const MONO_OUTLINE_DOMAIN_LO: &str = "blaze-build.mono-outline.key.v1.lo";
const MONO_OUTLINE_DOMAIN_HI: &str = "blaze-build.mono-outline.key.v1.hi";
const MAX_TYPE_NODES: usize = 1 << 16;
// Each candidate needs whole-body liveness and drop-order checks. Bound
// retries per kind. Unexamined regions stay in the original function.
const MAX_REGION_PROBES: usize = 16;

/// Proves that the type has no reference to the instance's generic arguments.
fn is_concrete<A: Allocator + Copy>(tys: PTys<'_>, mut ty: PTy, owner: ItemKey, alloc: A) -> bool {
    let erased = blaze_own::Erased::new(alloc);
    let mut pending = scratch_vec(CapVec::new(), erased.handle());
    // A signature can borrow the entire workspace type table. Track only the
    // distinct nodes reached from this root, and allocate nothing for a leaf.
    let mut visited: PtyMap<(), blaze_own::Alloc<'_>> = PtyMap::new_in(erased.handle());
    loop {
        if visited.len() == MAX_TYPE_NODES {
            return false;
        }
        let Ok(node) = tys.node(ty) else {
            return false;
        };
        match node {
            PNode::Param(_)
            | PNode::ConstParam(_)
            | PNode::Alias { .. }
            | PNode::Opaque(..)
            | PNode::Infer
            | PNode::Error
            | PNode::Future(..) => return false,
            PNode::Closure { owner: item, args, .. }
            | PNode::Coroutine { owner: item, args, .. }
                if args.len != 0 || item == owner =>
            {
                return false;
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
            | PNode::Str | PNode::Never | PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_)
            | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..)
            | PNode::Slice(_) | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..)
            | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Coroutine { .. }
            | PNode::ConstValue { .. } | PNode::Dynamic(_) | PNode::ExTrait(..)
            | PNode::ExProj { .. } | PNode::ExAuto(_) | PNode::Foreign(_) => {}
        }
        let start = pending.len();
        let children = with alloc = erased.handle() { each_child_cap(tys, node, &mut pending) };
        if children.is_err()
            || pending.iter().skip(start).any(|child| child.0 >= ty.0)
        {
            return false;
        }
        if pending.is_empty() {
            return true;
        }
        visited.set(ty, ());
        loop {
            let Some(child) = pending.pop() else { return true };
            if visited.get(child).is_none() {
                ty = child;
                break;
            }
        }
    }
}

/// One concrete live-in binding crossing from the generic entry thunk into an outlined helper.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LiveIn {
    /// Binding pattern in the owner's `BodyView`.
    pub pat: PatId,
    /// Concrete local type in `checked.types`.
    pub ty: PTy,
    /// True if `ty` is guaranteed trivially `Copy` (no drop, safe to copy without moving).
    pub is_copy: bool,
}

/// Which syntactic region of `BodyView` is outlined.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MonoRegionKind {
    /// Suffix `stmts[split_stmt..] + tail` of `block` (`block == body.root`).
    BlockSuffix { block: ExprId, split_stmt: usize },
    /// Cold diverging concrete sub-expression (`!`) anywhere in the body.
    ColdExpr { expr: ExprId },
}

/// One planned monomorphic outlined region for a generic function.
pub struct MonoRegion<'a> {
    /// Region ordinal within `body.owner` (`0, 1, ...`).
    pub index: u32,
    /// Deterministic, content-addressed, item-relative synthetic `ItemKey` (zero host paths,
    /// zero generic substs; Rule 21, Rule 25).
    pub key: ItemKey,
    /// Syntactic region boundary in `body`.
    pub kind: MonoRegionKind,
    /// Concrete live-in bindings in deterministic declaration order.
    live_ins: Guarded<'a, CapVec<LiveIn>>,
    /// Concrete return type: if `ret_from_sig` is true, this is `sig.output` in `sig.types`;
    /// otherwise it is a `PTy` in `checked.types`.
    pub ret_ty: PTy,
    /// Whether `ret_ty` lives in `sig.types` (true for `BlockSuffix` on `body.root`) vs
    /// `checked.types` (true for `ColdExpr`).
    pub ret_from_sig: bool,
    /// Number of AST expressions/statements covered by this outlined region.
    pub expr_count: u32,
    /// True if this region is a cold diverging suffix (`!`).
    pub is_cold_suffix: bool,
}

impl MonoRegion<'_> {
    pub fn live_ins(&self) -> &[LiveIn] {
        &self.live_ins.0
    }
}

/// Summary counters for [`plan_mono_outlines`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct MonoOutlineStats {
    pub outlined_regions: u32,
    pub cold_regions: u32,
    pub total_exprs_outlined: u32,
}

/// Planned monomorphic regions for one generic function body.
pub struct MonoOutlinePlan<'a> {
    regions: Guarded<'a, CapVec<MonoRegion<'a>>>,
    pub stats: MonoOutlineStats,
}

impl<'a> MonoOutlinePlan<'a> {
    pub fn empty_in(alloc: Alloc<'a>) -> Self {
        Self { regions: guard(CapVec::new(), alloc), stats: MonoOutlineStats::default() }
    }

    pub fn regions(&self) -> &[MonoRegion<'a>] {
        &self.regions.0
    }

    /// Finds the region index whose `BlockSuffix` covers `block`, if any.
    pub fn block_suffix(&self, block: ExprId) -> Option<usize> {
        self.regions().iter().position(
            |r| matches!(r.kind, MonoRegionKind::BlockSuffix { block: b, .. } if b == block),
        )
    }

    /// Finds the region index whose `ColdExpr` covers `expr`, if any.
    pub fn cold_expr(&self, expr: ExprId) -> Option<usize> {
        self.regions()
            .iter()
            .position(|r| matches!(r.kind, MonoRegionKind::ColdExpr { expr: e } if e == expr))
    }
}

/// Lowers the independently callable body of a planned outline through Stage A.
pub(crate) fn lower_region<A: Allocator + Copy>(
    exec: &blaze_typeck::CheckedExecBody<'_>,
    sig: &FnSig<'_>,
    target: MonoOutlineTarget,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<crate::body_lower::DirectAirLowering<A>, BuildError> {
    let body = &exec.body();
    let checked = exec.checked();
    let malformed = |what| BuildError::Malformed { what };
    if !subst.args.is_empty() {
        return Err(malformed("an outlined helper with generic arguments"));
    }
    if target.owner != body.owner
        || !matches!(target.caps, UsingCapList::EMPTY | UsingCapList::CALLER_LOCATION)
        || (sig.tracks_caller() && !target.caps.tracks_caller())
    {
        return Err(malformed("an outlined helper with a mismatched owner or capability ABI"));
    }
    let generic_count = sig
        .parent_count
        .checked_add(sig.own_count)
        .ok_or_else(|| malformed("an outline owner's generic count past u32"))?;
    let erased = Erased::new(alloc);
    let arena = erased.handle();
    let plan = plan_mono_outlines(exec, sig, &OutlineOpts::for_generic(generic_count), arena)?;
    let region = plan
        .regions()
        .get(usize::try_from(target.region_index).map_err(|_| malformed("an oversized region index"))?)
        .ok_or_else(|| malformed("a monomorphic outlined region index past the plan"))?;
    if region.key != target.region_key {
        return Err(malformed("a monomorphic outlined region with a mismatched key"));
    }
    let (mut params, mut inputs) = with alloc = arena {
        (
            scratch_vec(CapVec::with_capacity(region.live_ins().len()), arena),
            scratch_vec(CapVec::with_capacity(region.live_ins().len()), arena),
        )
    };
    let checked_types = checked.types.view();
    let scratch = subst.scratch;
    let mut signature_types = PortableTys::new_in(scratch);
    for live in region.live_ins() {
        let input = copy_written(
            checked_types,
            live.ty,
            &[],
            body,
            &mut signature_types,
            scratch,
        )?;
        with alloc = arena {
            params.push(live.pat);
            inputs.push(input);
        }
    }
    let output_types = if region.ret_from_sig { sig.types } else { checked_types };
    let output =
        copy_written(output_types, region.ret_ty, &[], body, &mut signature_types, scratch)?;
    let outline_sig = FnSig {
        fn_mode: sig.fn_mode,
        parent_count: 0,
        own_count: 0,
        declared_count: 0,
        self_param: false,
        header: FnPtrHeader::RUST,
        c_variadic: false,
        legacy_const_generics: &[],
        using_params: &[],
        explicit_empty_using: false,
        return_region: None,
        return_regions: &[],
        param_regions: &[],
        param_views: &[],
        inputs: &inputs,
        output,
        types: signature_types.view(),
    };
    let mut suffix_exprs = scratch_vec(CapVec::new(), arena);
    let (root, exprs) = match region.kind {
        MonoRegionKind::ColdExpr { expr } => (expr, body.exprs),
        MonoRegionKind::BlockSuffix { block, split_stmt } => {
            let Some(Expr::Block { stmts, tail, scope }) = body.exprs.get(block.ix()).copied()
            else {
                return Err(malformed("a monomorphic suffix outside its block"));
            };
            let split = u32::try_from(split_stmt)
                .map_err(|_| malformed("an outlined statement index past u32"))?;
            let stmts = List {
                start: stmts
                    .start
                    .checked_add(split)
                    .ok_or_else(|| malformed("an outlined statement start past u32"))?,
                len: stmts
                    .len
                    .checked_sub(split)
                    .ok_or_else(|| malformed("an outlined suffix past its statement list"))?,
            };
            with alloc = arena { suffix_exprs.extend_from_slice(body.exprs); }
            *suffix_exprs.get_mut(block.ix()).ok_or_else(|| malformed("a missing suffix block"))? =
                Expr::Block { stmts, tail, scope };
            (block, suffix_exprs.as_slice())
        }
    };
    let outline = BodyView {
        params: &params,
        root,
        exprs,
        ..*body
    };
    let entry = crate::mono_outline_instance(target, subst.ground)?;
    let helper = crate::exec_body(&outline, checked, scratch)?;
    crate::body_lower::lower_checked_direct(
        &helper,
        &outline_sig,
        subst,
        adts,
        alloc,
        crate::body_lower::LowerEntry::Owned { source_entry: false },
    ).map(|mut air| {
        air.entry = Some(entry);
        air.using_caps = target.caps;
        air
    })
}

/// Whether a projected region can preserve the owner's ABI and region drops.
pub(crate) fn outline_available(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
) -> bool {
    sig.fn_mode == blaze_typeck::FnMode::Exec
        && sig.header.abi == FnPtrHeader::RUST.abi
        && !sig.c_variadic
        && !checked.suspends
        && body.region_stmts.is_empty()
        && body.with_stmts.is_empty()
        && checked.local_region_owners.is_empty()
        && (sig.using_params.is_empty()
            || matches!(sig.using_params, [param] if param.cap() == UsingCap::CallerLocation))
}

/// Analyzes the executable body and plans maximal monomorphic regions to
/// outline from this generic function. Pure, iterative, zero hardcoded trait names.
pub fn plan_mono_outlines<'a>(
    exec: &blaze_typeck::CheckedExecBody<'_>,
    sig: &FnSig<'_>,
    opts: &OutlineOpts<'_>,
    alloc: Alloc<'a>,
) -> Result<MonoOutlinePlan<'a>, BuildError> {
    let body = &exec.body();
    let checked = exec.checked();
    if opts.generic_param_count == 0
        || !opts.is_rust_abi
        || opts.has_inline_for
        || body.coroutine.is_some()
        || !body.super_lets.is_empty()
        || body.exprs.is_empty()
        || !outline_available(body, checked, sig)
    {
        return Ok(MonoOutlinePlan::empty_in(alloc));
    }

    let n_exprs = body.exprs.len();
    let n_pats = body.pats.len();
    let tys = checked.types.view();
    let owner = body.owner;
    let arena = alloc;
    let mut reflection_items = with alloc = arena {
        scratch_vec(CapVec::from_slice(opts.reflection_items), arena)
    };
    reflection_items.as_mut_slice().sort_unstable();

    // 1. Precompute concreteness & trivial-Copy for every `PatId`'s local type.
    let mut pat_concrete = with alloc = arena { scratch_vec(CapVec::from_elem(0u8, n_pats), arena) };
    let mut pat_copy = with alloc = arena { scratch_vec(CapVec::from_elem(0u8, n_pats), arena) };
    let mut pat_simple_bind = with alloc = arena { scratch_vec(CapVec::from_elem(0u8, n_pats), arena) };

    for (i, &pat) in body.pats.iter().enumerate() {
        if checked.pat_ty.get(i).map_or(false, |&ty| is_concrete(tys, ty, owner, alloc)) {
            let Some(flag) = pat_concrete.get_mut(i) else { return Ok(MonoOutlinePlan::empty_in(alloc)) };
            *flag = 1;
        }
        let Pat::Bind { ann, sub: None, .. } = pat else { continue };
        let Some(&lty) = checked.local_ty.get(i) else { continue };
        if ann.by_ref.is_none() && is_concrete(tys, lty, owner, alloc) {
            let copy = crate::body_lower::place::is_copy_pty(tys, lty, None, alloc)?;
            let (Some(simple), Some(is_copy)) = (pat_simple_bind.get_mut(i), pat_copy.get_mut(i)) else {
                return Ok(MonoOutlinePlan::empty_in(alloc));
            };
            *simple = 1;
            *is_copy = u8::from(copy);
        }
    }

    // 2. Build postorder of expressions reachable from `body.root` (iterative, zero recursion).
    let mut visited = with alloc = arena { scratch_vec(CapVec::from_elem(0u8, n_exprs), arena) };
    let mut postorder = with alloc = arena {
        scratch_vec(CapVec::with_capacity(n_exprs), arena)
    };
    let mut stack = scratch_vec(CapVec::<(ExprId, bool)>::new(), arena);
    let mut children = scratch_vec(CapVec::<ExprId>::new(), arena);
    if body.root.ix() < n_exprs {
        with alloc = arena { stack.push((body.root, false)); }
    }
    while let Some((e, expanded)) = stack.pop() {
        let ix = e.ix();
        let (Some(&expr), Some(seen)) = (body.exprs.get(ix), visited.get_mut(ix)) else {
            return Ok(MonoOutlinePlan::empty_in(alloc));
        };
        if expanded {
            with alloc = arena { postorder.push(e); }
            continue;
        }
        if *seen != 0 {
            continue;
        }
        *seen = 1;
        with alloc = arena { stack.push((e, true)); }
        children.clear();
        with alloc = arena { collect_expr_children(body, expr, &mut children); }
        for &c in children.iter().rev() {
            if visited.get(c.ix()) == Some(&0) {
                with alloc = arena { stack.push((c, false)); }
            }
        }
    }

    // 3. Bottom-up pass over `postorder`: compute per-expression concreteness, AST node count,
    //    `has_return`, `has_break_or_continue`, and record `borrowed_pats` / `mutated_pats` /
    //    `moved_in_branch_pats`.
    let mut expr_concrete = with alloc = arena { scratch_vec(CapVec::from_elem(0u8, n_exprs), arena) };
    let mut expr_size = with alloc = arena { scratch_vec(CapVec::from_elem(0u32, n_exprs), arena) };
    let mut expr_has_return = with alloc = arena { scratch_vec(CapVec::from_elem(0u8, n_exprs), arena) };

    let mut pat_borrowed = with alloc = arena { scratch_vec(CapVec::from_elem(0u8, n_pats), arena) };
    let mut pat_mutated = with alloc = arena { scratch_vec(CapVec::from_elem(0u8, n_pats), arena) };
    let mut roots = with alloc = arena { scratch_vec(CapVec::from_elem(None, n_exprs), arena) };

    for &e in postorder.iter() {
        let ix = e.ix();
        let Some(&expr) = body.exprs.get(ix) else { return Ok(MonoOutlinePlan::empty_in(alloc)) };

        // Record address-taken & mutated locals across the body.
        if record_pat_effects(&mut roots, checked, e, expr, &mut pat_borrowed, &mut pat_mutated).is_none() {
            return Ok(MonoOutlinePlan::empty_in(alloc));
        }

        // Compute children stats.
        children.clear();
        with alloc = arena { collect_expr_children(body, expr, &mut children); }
        let mut size = 1u32;
        let mut kids_concrete = true;
        let mut has_ret = matches!(expr, Expr::Return { .. });

        for &c in children.iter() {
            let child = c.ix();
            if let (Some(&count), Some(&concrete), Some(&returns)) =
                (expr_size.get(child), expr_concrete.get(child), expr_has_return.get(child))
            {
                size = size.saturating_add(count);
                kids_concrete &= concrete != 0;
                has_ret |= returns != 0;
            } else {
                kids_concrete = false;
            }
        }
        let (Some(count), Some(returns), Some(concrete)) =
            (expr_size.get_mut(ix), expr_has_return.get_mut(ix), expr_concrete.get_mut(ix))
        else {
            return Ok(MonoOutlinePlan::empty_in(alloc));
        };
        *count = size;
        *returns = u8::from(has_ret);

        if kids_concrete
            && is_expr_own_concrete(
                body,
                checked,
                e,
                expr,
                &pat_concrete,
                &reflection_items,
                alloc,
            )
        {
            *concrete = 1;
        }
    }

    let mut plan = MonoOutlinePlan::empty_in(alloc);
    let mut covered = with alloc = arena { scratch_vec(CapVec::from_elem(0u8, n_exprs), arena) };

    // 4. Candidate 1: Root block concrete suffix (`fn f<P: ...>(p: P, ...) { let x = p.as_ref(); <suffix> }`).
    let sig_output_concrete = is_concrete(sig.types, sig.output, owner, alloc);
    let root_has_adjusts = !adjustments(checked, body.root).is_empty();
    let root_suffix = body.exprs.get(body.root.ix()).and_then(|&root| {
        if !sig_output_concrete || root_has_adjusts {
            return None;
        }
        let Expr::Block { stmts, tail, .. } = root else { return None };
        let stmt_ids = crate::checked_lookup::list(body.stmt_lists, stmts)?;
        // Before 2024 tail temporaries can outlive block locals. A helper
        // would instead drop them before any locals retained by the thunk.
        if tail.is_some() && body.expr_edition(body.root) != blaze_typeck::Edition::E2024 {
            return None;
        }
        // AIR runs the block's defers before dropping its locals. A defer
        // left in the prefix would run after the helper's locals dropped.
        for &sid in stmt_ids {
            let Stmt::Expr { expr, .. } = *body.stmts.get(sid.ix())? else { continue };
            if matches!(body.exprs.get(expr.ix())?, Expr::Defer(_)) {
                return None;
            }
        }
        (!is_break_target(body, body.root)).then_some((stmt_ids, tail))
    });
    if let Some((stmt_ids, tail)) = root_suffix {
        let tail_ok = match tail {
            Some(t) => expr_concrete.get(t.ix()) == Some(&1),
            None => true,
        };
        if tail_ok {
            // Walk backward from the end of `stmt_ids` to find the earliest concrete statement.
            let mut split = stmt_ids.len();
            for &s in stmt_ids.iter().rev() {
                if !stmt_is_concrete(body, checked, s, &expr_concrete, &pat_concrete, alloc) {
                    break;
                }
                split -= 1;
            }

            // Try `split`, advancing forward if live-in or drop-order rules reject an earlier split.
            for split in (split..=stmt_ids.len()).take(MAX_REGION_PROBES) {
                // Must have at least one statement or a non-empty tail, and enough concrete work.
                let (Some(prefix), Some(suffix)) = (stmt_ids.get(..split), stmt_ids.get(split..)) else {
                    return Ok(MonoOutlinePlan::empty_in(alloc));
                };
                let mut suffix_exprs = tail.and_then(|t| expr_size.get(t.ix()).copied()).unwrap_or(0);
                for &sid in suffix {
                    suffix_exprs =
                        suffix_exprs.saturating_add(stmt_expr_size(body, sid, &expr_size));
                }
                if suffix_exprs < opts.min_stmts {
                    break;
                }

                // Ensure any `break`/`continue` in the suffix targets a loop/block INSIDE the suffix.
                let mut suffix_set = with alloc = arena { scratch_vec(CapVec::from_elem(0u8, n_exprs), arena) };
                let mut suffix_declared = with alloc = arena { scratch_vec(CapVec::from_elem(0u8, n_pats), arena) };
                let mut suffix_used = with alloc = arena { scratch_vec(CapVec::from_elem(0u8, n_pats), arena) };
                mark_suffix_sets(
                    body,
                    suffix,
                    tail,
                    &mut suffix_set,
                    &mut suffix_declared,
                    &mut suffix_used,
                    alloc,
                );

                if !targets_contained(body, &suffix_set) {
                    continue;
                }
                if let Some(live_ins) = collect_root_suffix_live_ins(
                    body,
                    checked,
                    prefix,
                    &suffix_set,
                    &suffix_declared,
                    &suffix_used,
                    &pat_simple_bind,
                    &pat_copy,
                    &pat_borrowed,
                    &pat_mutated,
                    opts.max_live_ins,
                    alloc,
                ) {
                    let region_index = plan.stats.outlined_regions;
                    let Some(key) = hash_ast_region_key(
                        owner,
                        region_index,
                        MonoRegionKind::BlockSuffix { block: body.root, split_stmt: split },
                        body,
                        checked,
                        sig,
                        &live_ins.0,
                        sig.output,
                        true,
                        alloc,
                    )? else {
                        continue;
                    };
                    for (flag, &included) in covered.iter_mut().zip(suffix_set.iter()) {
                        *flag |= included;
                    }
                    plan.stats.outlined_regions += 1;
                    plan.stats.total_exprs_outlined += suffix_exprs;
                    with alloc = arena { plan.regions.0.push(MonoRegion {
                        index: region_index,
                        key,
                        kind: MonoRegionKind::BlockSuffix { block: body.root, split_stmt: split },
                        live_ins,
                        ret_ty: sig.output,
                        ret_from_sig: true,
                        expr_count: suffix_exprs,
                        is_cold_suffix: false,
                    }); }
                    break;
                }
            }
        }
    }

    // 5. Candidate 2: Cold diverging concrete sub-expressions (`!` type, e.g. cold panic/error
    //    branches in `Option<T>`, `Result<T, E>`, `Vec<T>`, `HashMap<K, V>`).
    // Walk top-down (reverse postorder) so maximal outer cold branches win over inner ones.
    let mut probes = 0;
    for &e in postorder.iter().rev() {
        let ix = e.ix();
        if covered.get(ix) != Some(&0) || expr_concrete.get(ix) != Some(&1) || e == body.root {
            continue;
        }
        let Some(&expr_count) = expr_size.get(ix) else { return Ok(MonoOutlinePlan::empty_in(alloc)) };
        if expr_count < opts.min_cold_stmts {
            continue;
        }
        // Must have concrete diverging type `!` (`PNode::Never`) and no outer `return`.
        if expr_has_return.get(ix) != Some(&0) {
            continue;
        }
        let Some(&ety) = checked.expr_ty.get(ix) else {
            continue;
        };
        if !matches!(tys.node(ety), Ok(PNode::Never)) {
            continue;
        }
        if probes == MAX_REGION_PROBES {
            break;
        }
        probes += 1;
        // No outer adjustments on `e` (e.g., if `e` has `NeverToAny`, we outline `e` itself and
        // lowering preserves the `NeverToAny` adjustment).
        let mut sub_set = with alloc = arena { scratch_vec(CapVec::from_elem(0u8, n_exprs), arena) };
        let mut sub_declared = with alloc = arena { scratch_vec(CapVec::from_elem(0u8, n_pats), arena) };
        let mut sub_used = with alloc = arena { scratch_vec(CapVec::from_elem(0u8, n_pats), arena) };
        mark_expr_sets(body, e, &mut sub_set, &mut sub_declared, &mut sub_used, alloc);

        if !targets_contained(body, &sub_set) {
            continue;
        }

        // Collect outer `Copy` concrete live-ins (never borrowed outside, never mutated).
        let mut live_ins = guard(CapVec::new(), arena);
        let mut ok = true;
        for (p, &used) in sub_used.iter().enumerate() {
            if used == 0 || sub_declared.get(p) == Some(&1) {
                continue;
            }
            if pat_simple_bind.get(p) != Some(&1)
                || pat_copy.get(p) != Some(&1)
                || pat_borrowed.get(p) != Some(&0)
                || pat_mutated.get(p) != Some(&0)
            {
                ok = false;
                break;
            }
            let (Ok(id), Some(&ty)) = (u32::try_from(p), checked.local_ty.get(p)) else {
                return Ok(MonoOutlinePlan::empty_in(alloc));
            };
            with alloc = arena { live_ins.0.push(LiveIn { pat: PatId(id), ty, is_copy: true }); }
            if !matches!(u32::try_from(live_ins.0.len()), Ok(len) if len <= opts.max_live_ins) {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }

        let region_index = plan.stats.outlined_regions;
        let Some(key) = hash_ast_region_key(
            owner,
            region_index,
            MonoRegionKind::ColdExpr { expr: e },
            body,
            checked,
            sig,
            &live_ins.0,
            ety,
            false,
            alloc,
        )? else {
            continue;
        };
        for (flag, &included) in covered.iter_mut().zip(sub_set.iter()) {
            *flag |= included;
        }
        plan.stats.outlined_regions += 1;
        plan.stats.cold_regions += 1;
        plan.stats.total_exprs_outlined = plan.stats.total_exprs_outlined.saturating_add(expr_count);
        with alloc = arena { plan.regions.0.push(MonoRegion {
            index: region_index,
            key,
            kind: MonoRegionKind::ColdExpr { expr: e },
            live_ins,
            ret_ty: ety,
            ret_from_sig: false,
            expr_count,
            is_cold_suffix: true,
        }); }
    }

    Ok(plan)
}

/// Visit the expressions whose temporaries belong to the enclosing let scope.
/// A visitor returning true ends the search.
pub(crate) fn visit_extended_temps(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    mut expr: ExprId,
    visit: &mut impl FnMut(ExprId) -> bool,
) -> Option<bool> {
    let elems = loop {
        match *body.exprs.get(expr.ix())? {
            Expr::Paren(inner) | Expr::Cast { operand: inner, .. } => expr = inner,
            Expr::Block { stmts, tail: Some(inner), .. } => {
                // A `super let` inside an extending block extends its lifetime to the enclosing
                // `let` scope (RFC 3707, e.g. `core::pin::pin!`). Visit the block itself when it
                // holds a `super let` so both `body_lower` and `mono_outline` preserve its scope.
                let has_super_let = crate::checked_lookup::list(body.stmt_lists, stmts)?
                    .iter()
                    .any(|stmt| body.super_lets.binary_search(stmt).is_ok());
                if has_super_let && visit(expr) {
                    return Some(true);
                }
                expr = inner;
            }
            Expr::Ref { operand, .. } => {
                if visit_extended_place(body, operand, visit)? {
                    return Some(true);
                }
                expr = operand;
            }
            Expr::Tuple { elems } | Expr::Array { elems } => break elems,
            // As in borrow checking's mark_extended, only the result expressions
            // extend, never the condition, scrutinee or guards.
            Expr::If { then, else_, .. } => {
                if visit_extended_temps(body, checked, then, visit)? {
                    return Some(true);
                }
                let Some(otherwise) = else_ else {
                    return Some(false);
                };
                expr = otherwise;
            }
            Expr::Match { arms, .. } => {
                for arm in crate::checked_lookup::list(body.arms, arms)? {
                    if visit_extended_temps(body, checked, arm.body, visit)? {
                        return Some(true);
                    }
                }
                return Some(false);
            }
            Expr::Call { callee, args } => {
                if matches!(expr_def(checked, callee), Some(Def::Ctor { .. })) {
                    break args;
                }
                return Some(false);
            }
            Expr::Struct { fields, .. } | Expr::Record { fields, .. } => {
                for field in crate::checked_lookup::list(body.field_inits, fields)? {
                    if visit_extended_temps(body, checked, field.expr, visit)? {
                        return Some(true);
                    }
                }
                return Some(false);
            }
            // Repeat operands do not extend in Rust. Indexing propagates an
            // already extended scope to the base, but does not start one.
            Expr::Repeat { .. }
            | Expr::Index { .. }
            | Expr::Field { .. }
            | Expr::TupleField { .. }
            | Expr::Unary { .. }
            | Expr::Missing
            | Expr::Lit(_)
            | Expr::Local(_)
            | Expr::Path(_)
            | Expr::Block { tail: None, .. }
            | Expr::Let { .. }
            | Expr::Loop { .. }
            | Expr::Break { .. }
            | Expr::Continue { .. }
            | Expr::Return { .. }
            | Expr::Become { .. }
            | Expr::MethodCall { .. }
            | Expr::Binary { .. }
            | Expr::Assign { .. }
            | Expr::AssignOp { .. }
            | Expr::Closure { .. }
            | Expr::FormatArgs { .. }
            | Expr::Await(_)
            | Expr::Do(_)
            | Expr::Defer(_)
            | Expr::AsyncBlock { .. }
            | Expr::Underscore
            | Expr::OffsetOf { .. }
            | Expr::RawRef { .. }
            | Expr::OutRef { .. }
            | Expr::ConstBlock { .. }
            | Expr::Asm { .. } => return Some(false),
        }
    };
    for &elem in crate::checked_lookup::list(body.expr_lists, elems)? {
        if visit_extended_temps(body, checked, elem, visit)? {
            return Some(true);
        }
    }
    Some(false)
}

pub(crate) fn visit_extended_place(
    body: &BodyView<'_>,
    mut expr: ExprId,
    visit: &mut impl FnMut(ExprId) -> bool,
) -> Option<bool> {
    for _ in 0..body.exprs.len() {
        if visit(expr) {
            return Some(true);
        }
        expr = match *body.exprs.get(expr.ix())? {
            Expr::Paren(inner)
            | Expr::Unary { op: blaze_typeck::UnOp::Deref, operand: inner }
            | Expr::Ref { operand: inner, .. }
            | Expr::Field { base: inner, .. }
            | Expr::TupleField { base: inner, .. }
            | Expr::Index { base: inner, .. } => inner,
            Expr::Unary { op: blaze_typeck::UnOp::Neg | blaze_typeck::UnOp::Not, .. } | Expr::Missing
            | Expr::Lit(_) | Expr::Local(_) | Expr::Path(_) | Expr::Block { .. } | Expr::If { .. }
            | Expr::Let { .. } | Expr::Match { .. } | Expr::Loop { .. } | Expr::Break { .. }
            | Expr::Continue { .. } | Expr::Return { .. } | Expr::Become { .. } | Expr::Call { .. }
            | Expr::MethodCall { .. } | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. }
            | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. }
            | Expr::Struct { .. } | Expr::Record { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. }
            | Expr::Await(_) | Expr::Do(_) | Expr::Defer(_) | Expr::AsyncBlock { .. } | Expr::Underscore
            | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::ConstBlock { .. }
            | Expr::Asm { .. } => return Some(false),
        };
    }
    None
}

fn is_break_target(body: &BodyView<'_>, block: ExprId) -> bool {
    body.exprs.iter().any(|&ex| matches!(ex, Expr::Break { target, .. } if target == block))
}

fn collect_expr_children(body: &BodyView<'_>, expr: Expr, out: &mut CapVec<ExprId>)
using alloc: Alloc<'_> {
    let result = visit_expr_children(body, expr, |child| {
        with alloc = alloc { out.push(child); }
        Ok::<(), core::convert::Infallible>(())
    });
    match result {
        Ok(()) => {}
        Err(never) => match never {},
    }
}

pub(crate) fn visit_expr_children<E>(
    body: &BodyView<'_>, expr: Expr, mut visit: impl FnMut(ExprId) -> Result<(), E>,
) -> Result<(), E> {
    match expr {
        Expr::Missing
        | Expr::Lit(_)
        | Expr::Local(_)
        | Expr::Path(_)
        | Expr::Underscore
        | Expr::Continue { .. } => {}
        Expr::Paren(x)
        | Expr::Field { base: x, .. }
        | Expr::TupleField { base: x, .. }
        | Expr::Unary { operand: x, .. }
        | Expr::Ref { operand: x, .. }
        | Expr::RawRef { operand: x, .. }
        | Expr::OutRef { operand: x }
        | Expr::Cast { operand: x, .. }
        | Expr::Loop { body: x }
        | Expr::Await(x)
        | Expr::Do(x)
        | Expr::Defer(x)
        | Expr::AsyncBlock { body: x, .. }
        | Expr::Become { value: x }
        | Expr::Let { init: x, .. } => visit(x)?,
        Expr::Break { value, .. } | Expr::Return { value } => {
            if let Some(v) = value {
                visit(v)?;
            }
        }
        Expr::Binary { lhs, rhs, .. }
        | Expr::Assign { lhs, rhs }
        | Expr::AssignOp { lhs, rhs, .. }
        | Expr::Index { base: lhs, index: rhs } => {
            visit(lhs)?;
            visit(rhs)?;
        }
        Expr::If { cond, then, else_ } => {
            visit(cond)?;
            visit(then)?;
            if let Some(el) = else_ {
                visit(el)?;
            }
        }
        Expr::Block { stmts, tail, .. } | Expr::ConstBlock { stmts, tail, .. } => {
            if let Some(list) = crate::checked_lookup::list(body.stmt_lists, stmts) {
                for &sid in list {
                    if let Some(&st) = body.stmts.get(sid.ix()) {
                        match st {
                            Stmt::Let { init, else_, .. } => {
                                if let Some(i) = init {
                                    visit(i)?;
                                }
                                if let Some(el) = else_ {
                                    visit(el)?;
                                }
                            }
                            Stmt::Expr { expr, .. } => visit(expr)?,
                            Stmt::Item => {}
                        }
                    }
                }
            }
            if let Some(t) = tail {
                visit(t)?;
            }
        }
        Expr::Match { scrutinee, arms } => {
            visit(scrutinee)?;
            if let Some(list) = crate::checked_lookup::list(body.arms, arms) {
                for arm in list {
                    if let Some(g) = arm.guard {
                        visit(g)?;
                    }
                    visit(arm.body)?;
                }
            }
        }
        Expr::Call { callee, args } => {
            visit(callee)?;
            if let Some(list) = crate::checked_lookup::list(body.expr_lists, args) {
                for &child in list {
                    visit(child)?;
                }
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            visit(receiver)?;
            if let Some(list) = crate::checked_lookup::list(body.expr_lists, args) {
                for &child in list {
                    visit(child)?;
                }
            }
        }
        Expr::Tuple { elems } | Expr::Array { elems } | Expr::FormatArgs { args: elems, .. } => {
            if let Some(list) = crate::checked_lookup::list(body.expr_lists, elems) {
                for &child in list {
                    visit(child)?;
                }
            }
        }
        Expr::Repeat { elem, count, .. } => {
            visit(elem)?;
            if let Some(c) = count {
                visit(c)?;
            }
        }
        Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
            if let Some(list) = crate::checked_lookup::list(body.field_inits, fields) {
                for f in list {
                    visit(f.expr)?;
                }
            }
            if let StructBase::Expr(b) = base {
                visit(b)?;
            }
        }
        Expr::Closure { body: cb, .. } => visit(cb)?,
        Expr::OffsetOf { .. } | Expr::Asm { .. } => {}
    }
    Ok(())
}

fn record_pat_effects(
    roots: &mut [Option<Option<PatId>>],
    checked: &Checked<'_>,
    e: ExprId,
    expr: Expr,
    pat_borrowed: &mut [u8],
    pat_mutated: &mut [u8],
) -> Option<()> {
    // Compute each projection once in postorder. An unset row indicates
    // an invalid edge or cycle, distinct from a known non-local place.
    let root = if let Expr::Local(p) = expr {
        Some(p)
    } else if let Expr::Paren(x) | Expr::Field { base: x, .. }
        | Expr::TupleField { base: x, .. } | Expr::Index { base: x, .. } = expr
    {
        roots.get(x.ix()).copied().flatten()?
    } else {
        None
    };
    *roots.get_mut(e.ix())? = Some(root);
    let mark = |place: ExprId, set: &mut [u8]| {
        if let Some(p) = roots.get(place.ix()).copied().flatten()? {
            *set.get_mut(p.ix())? = 1;
        }
        Some(())
    };
    // Adjustments taking a borrow/raw-borrow of `e` (e.g. method autoref `p.as_ref()`).
    for &kind in adjustments(checked, e).kinds() {
        if matches!(
            kind,
            AdjustKind::Borrow { .. } | AdjustKind::Deref { overloaded: Some(_) }
        ) {
            mark(e, pat_borrowed)?;
        }
        if matches!(
            kind,
            AdjustKind::Borrow { mutbl: blaze_typeck::Mutbl::Mut, .. }
                | AdjustKind::Deref { overloaded: Some(blaze_typeck::Mutbl::Mut) }
        ) {
            mark(e, pat_mutated)?;
        }
    }
    match expr {
        Expr::Ref { mutbl, operand } | Expr::RawRef { mutbl, operand } => {
            mark(operand, pat_borrowed)?;
            if mutbl == blaze_typeck::Mutbl::Mut {
                mark(operand, pat_mutated)?;
            }
        }
        Expr::OutRef { operand } => {
            mark(operand, pat_borrowed)?;
            mark(operand, pat_mutated)?;
        }
        Expr::Assign { lhs, .. } | Expr::AssignOp { lhs, .. } => {
            mark(lhs, pat_mutated)?;
        }
        Expr::Missing | Expr::Lit(_) | Expr::Local(_) | Expr::Path(_) | Expr::Paren(_)
        | Expr::Block { .. } | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. }
        | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. }
        | Expr::Become { .. } | Expr::Call { .. } | Expr::MethodCall { .. } | Expr::Field { .. }
        | Expr::TupleField { .. } | Expr::Unary { .. } | Expr::Binary { .. } | Expr::Cast { .. }
        | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Struct { .. }
        | Expr::Record { .. } | Expr::Index { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. }
        | Expr::Await(_) | Expr::Do(_) | Expr::Defer(_) | Expr::AsyncBlock { .. } | Expr::Underscore
        | Expr::OffsetOf { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => {}
    }
    Some(())
}

fn is_expr_own_concrete<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    e: ExprId,
    expr: Expr,
    pat_concrete: &[u8],
    reflection_items: &[ItemKey],
    alloc: A,
) -> bool {
    let tys = checked.types.view();
    let owner = body.owner;

    // 1. Disallow constructs tied to enclosing frame/owner tables or non-outlineable forms.
    match expr {
        Expr::Closure { .. }
        | Expr::AsyncBlock { .. }
        | Expr::Await(_)
        | Expr::Do(_)
        | Expr::Defer(_)
        | Expr::ConstBlock { .. }
        | Expr::Asm { .. }
        | Expr::FormatArgs { .. }
        | Expr::Become { .. }
        | Expr::Missing => return false,
        Expr::Local(p) => {
            if pat_concrete.get(p.ix()) != Some(&1) {
                return false;
            }
        }
        Expr::Cast { ty, .. } | Expr::OffsetOf { ty, .. } => {
            if !is_concrete(body.types, ty, owner, alloc) {
                return false;
            }
        }
        Expr::Repeat { len, .. } => {
            if !is_concrete(body.types, len, owner, alloc) {
                return false;
            }
        }
        Expr::Let { pat, .. } => {
            if !pat_tree_concrete(body, checked, pat, pat_concrete, alloc) {
                return false;
            }
        }
        Expr::Match { arms, .. } => {
            let Some(list) = crate::checked_lookup::list(body.arms, arms) else {
                return false;
            };
            for arm in list {
                if !pat_tree_concrete(body, checked, arm.pat, pat_concrete, alloc) {
                    return false;
                }
            }
        }
        Expr::Block { stmts, .. } => {
            let Some(list) = crate::checked_lookup::list(body.stmt_lists, stmts) else {
                return false;
            };
            for &sid in list {
                match body.stmts.get(sid.ix()) {
                    Some(&Stmt::Let { pat, .. }) => {
                        if !pat_tree_concrete(body, checked, pat, pat_concrete, alloc) {
                            return false;
                        }
                    }
                    Some(Stmt::Expr { .. }) => {}
                    Some(Stmt::Item) | None => return false,
                }
            }
        }
        Expr::Lit(_) | Expr::Path(_) | Expr::Paren(_) | Expr::If { .. }
        | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. }
        | Expr::Call { .. } | Expr::MethodCall { .. } | Expr::Field { .. } | Expr::TupleField { .. }
        | Expr::Unary { .. } | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. }
        | Expr::Ref { .. } | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Struct { .. }
        | Expr::Record { .. } | Expr::Index { .. } | Expr::Underscore | Expr::RawRef { .. }
        | Expr::OutRef { .. } => {}
    }

    // 2. Promoted borrows and `using` calls depend on owner's tables / outer capability bindings.
    if checked.promoted.binary_search(&e).is_ok() || !checked.call_using_args_of(e).is_empty() {
        return false;
    }

    // 3. Expression's own type & all adjustment target types must be concrete.
    let Some(&ety) = checked.expr_ty.get(e.ix()) else {
        return false;
    };
    if !is_concrete(tys, ety, owner, alloc) {
        return false;
    }
    for (_, aty) in adjustments(checked, e).iter() {
        if !is_concrete(tys, aty, owner, alloc) {
            return false;
        }
    }

    // 4. Callee generic arguments (for MethodCall / overloaded ops) must be concrete and not reflection.
    let callee_exprs = checked.callees.column::<0>();
    let at = callee_exprs.partition_point(|&x| x < e);
    if callee_exprs.get(at) == Some(&e) {
        let Some(&item) = checked.callees.column::<1>().get(at) else { return false };
        if reflection_items.binary_search(&item).is_ok() {
            return false;
        }
        let Some(&args) = checked.callees.column::<2>().get(at) else { return false };
        if !list_concrete(tys, args, owner, alloc) {
            return false;
        }
    }

    // 5. Resolved path `Def` & const generic arguments.
    if let Some(def) = expr_def(checked, e) {
        match def {
            Def::TyParam(_) | Def::SelfTy => return false,
            Def::Fn(k) if reflection_items.binary_search(&k).is_ok() => return false,
            Def::Fn(_) | Def::Const(_) | Def::Static(..) | Def::Ctor { .. } | Def::Adt(_)
            | Def::Trait(_) | Def::Prim(_) | Def::Alias(_) => {}
        }
    }
    if checked.const_args_of(e).is_some() {
        return false;
    }

    true
}

fn list_concrete<A: Allocator + Copy>(
    tys: PTys<'_>,
    list: blaze_typeck::List,
    owner: ItemKey,
    alloc: A,
) -> bool {
    if list.len == 0 {
        return true;
    }
    let Ok(slice) = tys.list(list) else {
        return false;
    };
    for &t in slice {
        if !is_concrete(tys, t, owner, alloc) {
            return false;
        }
    }
    true
}

fn pat_tree_concrete<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    root: PatId,
    pat_concrete: &[u8],
    alloc: A,
) -> bool {
    let erased = Erased::new(alloc);
    let arena = erased.handle();
    let mut stack = scratch_vec(CapVec::<PatId>::new(), arena);
    with alloc = arena { stack.push(root); }
    while let Some(p) = stack.pop() {
        let ix = p.ix();
        if pat_concrete.get(ix) != Some(&1) {
            return false;
        }
        if checked.pat_const_args_of(p).is_some() {
            return false;
        }
        let Some(&pat) = body.pats.get(ix) else { return false };
        match pat {
            Pat::Missing => return false,
            Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Regex { .. } => {}
            Pat::Bind { sub, .. } => {
                if let Some(s) = sub {
                    with alloc = arena { stack.push(s); }
                }
            }
            Pat::Ref { inner, .. } => with alloc = arena { stack.push(inner) },
            Pat::Tuple { elems, .. }
            | Pat::TupleStruct { elems, .. }
            | Pat::Or { alts: elems }
            | Pat::Slice { elems, .. } => {
                let Some(list) = crate::checked_lookup::list(body.pat_lists, elems) else {
                    return false;
                };
                with alloc = arena { stack.extend_from_slice(list); }
            }
            Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                let Some(list) = crate::checked_lookup::list(body.field_pats, fields) else {
                    return false;
                };
                for fp in list {
                    with alloc = arena { stack.push(fp.pat); }
                }
            }
            Pat::Range { lo, hi, .. } => {
                if let Some(l) = lo {
                    with alloc = arena { stack.push(l); }
                }
                if let Some(h) = hi {
                    with alloc = arena { stack.push(h); }
                }
            }
        }
    }
    true
}

fn stmt_is_concrete<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sid: blaze_typeck::StmtId,
    expr_concrete: &[u8],
    pat_concrete: &[u8],
    alloc: A,
) -> bool {
    let Some(&st) = body.stmts.get(sid.ix()) else {
        return false;
    };
    match st {
        Stmt::Item => false,
        Stmt::Expr { expr, .. } => expr_concrete.get(expr.ix()) == Some(&1),
        Stmt::Let { pat, init, else_, .. } => {
            if !pat_tree_concrete(body, checked, pat, pat_concrete, alloc) {
                return false;
            }
            let concrete = |e: ExprId| expr_concrete.get(e.ix()) == Some(&1);
            init.map_or(true, concrete) && else_.map_or(true, concrete)
        }
    }
}

fn stmt_expr_size(body: &BodyView<'_>, sid: blaze_typeck::StmtId, expr_size: &[u32]) -> u32 {
    match body.stmts.get(sid.ix()).copied() {
        Some(Stmt::Expr { expr, .. }) => expr_size.get(expr.ix()).copied().unwrap_or(0),
        Some(Stmt::Let { init, else_, .. }) => {
            let a = init.and_then(|e| expr_size.get(e.ix()).copied()).unwrap_or(0);
            let b = else_.and_then(|e| expr_size.get(e.ix()).copied()).unwrap_or(0);
            1u32.saturating_add(a).saturating_add(b)
        }
        Some(Stmt::Item) | None => 0,
    }
}

fn mark_pat_declared<A: Allocator + Copy>(
    body: &BodyView<'_>,
    root: PatId,
    declared: &mut [u8],
    alloc: A,
) {
    let erased = Erased::new(alloc);
    let arena = erased.handle();
    let mut stack = scratch_vec(CapVec::<PatId>::new(), arena);
    with alloc = arena { stack.push(root); }
    while let Some(p) = stack.pop() {
        let ix = p.ix();
        let Some(&pat) = body.pats.get(ix) else { continue };
        match pat {
            Pat::Bind { sub, .. } => {
                if let Some(flag) = declared.get_mut(ix) {
                    *flag = 1;
                }
                if let Some(s) = sub {
                    with alloc = arena { stack.push(s); }
                }
            }
            Pat::Ref { inner, .. } => with alloc = arena { stack.push(inner) },
            Pat::Tuple { elems, .. }
            | Pat::TupleStruct { elems, .. }
            | Pat::Or { alts: elems }
            | Pat::Slice { elems, .. } => {
                if let Some(list) = crate::checked_lookup::list(body.pat_lists, elems) {
                    with alloc = arena { stack.extend_from_slice(list); }
                }
            }
            Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                if let Some(list) = crate::checked_lookup::list(body.field_pats, fields) {
                    for fp in list {
                        with alloc = arena { stack.push(fp.pat); }
                    }
                }
            }
            Pat::Range { lo, hi, .. } => {
                if let Some(l) = lo {
                    with alloc = arena { stack.push(l); }
                }
                if let Some(h) = hi {
                    with alloc = arena { stack.push(h); }
                }
            }
            Pat::Missing | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Regex { .. } => {}
        }
    }
}

fn mark_expr_sets<A: Allocator + Copy>(
    body: &BodyView<'_>,
    root: ExprId,
    expr_set: &mut [u8],
    declared: &mut [u8],
    used: &mut [u8],
    alloc: A,
) {
    let erased = Erased::new(alloc);
    let arena = erased.handle();
    let mut stack = scratch_vec(CapVec::<ExprId>::new(), arena);
    let mut kids = scratch_vec(CapVec::<ExprId>::new(), arena);
    with alloc = arena { stack.push(root); }
    while let Some(e) = stack.pop() {
        let ix = e.ix();
        let (Some(&expr), Some(flag)) = (body.exprs.get(ix), expr_set.get_mut(ix)) else { continue };
        if *flag != 0 {
            continue;
        }
        *flag = 1;
        match expr {
            Expr::Local(p) => {
                if let Some(flag) = used.get_mut(p.ix()) {
                    *flag = 1;
                }
            }
            Expr::Let { pat, .. } => mark_pat_declared(body, pat, declared, alloc),
            Expr::Match { arms, .. } => {
                if let Some(list) = crate::checked_lookup::list(body.arms, arms) {
                    for arm in list {
                        mark_pat_declared(body, arm.pat, declared, alloc);
                    }
                }
            }
            Expr::Block { stmts, .. } => {
                if let Some(list) = crate::checked_lookup::list(body.stmt_lists, stmts) {
                    for &sid in list {
                        if let Some(&Stmt::Let { pat, .. }) = body.stmts.get(sid.ix()) {
                            mark_pat_declared(body, pat, declared, alloc);
                        }
                    }
                }
            }
            Expr::Missing | Expr::Lit(_) | Expr::Path(_) | Expr::Paren(_) | Expr::If { .. }
            | Expr::Loop { .. } | Expr::Break { .. } | Expr::Continue { .. } | Expr::Return { .. }
            | Expr::Become { .. } | Expr::Call { .. } | Expr::MethodCall { .. } | Expr::Field { .. }
            | Expr::TupleField { .. } | Expr::Unary { .. } | Expr::Binary { .. } | Expr::Assign { .. }
            | Expr::AssignOp { .. } | Expr::Ref { .. } | Expr::Cast { .. } | Expr::Tuple { .. }
            | Expr::Array { .. } | Expr::Repeat { .. } | Expr::Struct { .. } | Expr::Record { .. }
            | Expr::Index { .. } | Expr::Closure { .. } | Expr::FormatArgs { .. } | Expr::Await(_)
            | Expr::Do(_) | Expr::Defer(_) | Expr::AsyncBlock { .. } | Expr::Underscore
            | Expr::OffsetOf { .. } | Expr::RawRef { .. } | Expr::OutRef { .. } | Expr::ConstBlock { .. }
            | Expr::Asm { .. } => {}
        }
        kids.clear();
        with alloc = arena {
            collect_expr_children(body, expr, &mut kids);
            stack.extend_from_slice(&kids);
        }
    }
}

fn mark_suffix_sets<A: Allocator + Copy>(
    body: &BodyView<'_>,
    stmts: &[blaze_typeck::StmtId],
    tail: Option<ExprId>,
    expr_set: &mut [u8],
    declared: &mut [u8],
    used: &mut [u8],
    alloc: A,
) {
    for &sid in stmts {
        if let Some(&st) = body.stmts.get(sid.ix()) {
            match st {
                Stmt::Let { pat, init, else_, .. } => {
                    mark_pat_declared(body, pat, declared, alloc);
                    if let Some(i) = init {
                        mark_expr_sets(body, i, expr_set, declared, used, alloc);
                    }
                    if let Some(el) = else_ {
                        mark_expr_sets(body, el, expr_set, declared, used, alloc);
                    }
                }
                Stmt::Expr { expr, .. } => {
                    mark_expr_sets(body, expr, expr_set, declared, used, alloc)
                }
                Stmt::Item => {}
            }
        }
    }
    if let Some(t) = tail {
        mark_expr_sets(body, t, expr_set, declared, used, alloc);
    }
}

fn targets_contained(body: &BodyView<'_>, expr_set: &[u8]) -> bool {
    for (i, &in_set) in expr_set.iter().enumerate() {
        if in_set == 0 {
            continue;
        }
        let Some(&expr) = body.exprs.get(i) else { return false };
        match expr {
            Expr::Break { target, .. } | Expr::Continue { target } => {
                if expr_set.get(target.ix()) != Some(&1) {
                    return false;
                }
            }
            Expr::Missing | Expr::Lit(_) | Expr::Local(_) | Expr::Path(_) | Expr::Paren(_)
            | Expr::Block { .. } | Expr::If { .. } | Expr::Let { .. } | Expr::Match { .. }
            | Expr::Loop { .. } | Expr::Return { .. } | Expr::Become { .. } | Expr::Call { .. }
            | Expr::MethodCall { .. } | Expr::Field { .. } | Expr::TupleField { .. } | Expr::Unary { .. }
            | Expr::Binary { .. } | Expr::Assign { .. } | Expr::AssignOp { .. } | Expr::Ref { .. }
            | Expr::Cast { .. } | Expr::Tuple { .. } | Expr::Array { .. } | Expr::Repeat { .. }
            | Expr::Struct { .. } | Expr::Record { .. } | Expr::Index { .. } | Expr::Closure { .. }
            | Expr::FormatArgs { .. } | Expr::Await(_) | Expr::Do(_) | Expr::Defer(_)
            | Expr::AsyncBlock { .. } | Expr::Underscore | Expr::OffsetOf { .. } | Expr::RawRef { .. }
            | Expr::OutRef { .. } | Expr::ConstBlock { .. } | Expr::Asm { .. } => {}
        }
    }
    true
}

// Parameters drop in reverse declaration order. The helper returns before
// the thunk drops any retained parameters, including destructured ones.
fn parameter_drops_preserved(params: &[PatId], pat_copy: &[u8], in_live: &[u8]) -> bool {
    let mut moved = false;
    for &param in params {
        if pat_copy.get(param.ix()) == Some(&1) {
            continue;
        }
        if in_live.get(param.ix()) == Some(&1) {
            moved = true;
        } else if moved {
            return false;
        }
    }
    true
}

#[expect(clippy::too_many_arguments, reason = "pure sans-IO live-in & drop-order validator")]
fn collect_root_suffix_live_ins<'a>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    prefix_stmts: &[blaze_typeck::StmtId],
    suffix_set: &[u8],
    suffix_declared: &[u8],
    suffix_used: &[u8],
    pat_simple_bind: &[u8],
    pat_copy: &[u8],
    pat_borrowed: &[u8],
    pat_mutated: &[u8],
    max_live_ins: u32,
    alloc: Alloc<'a>,
) -> Option<Guarded<'a, CapVec<LiveIn>>> {
    // Track declaration order of all outer bindings (params first, then prefix `let` statements).
    let arena = alloc;
    let mut decl_order = scratch_vec(CapVec::<PatId>::new(), arena);
    let mut prefix_stmt_of = with alloc = arena { scratch_vec(CapVec::from_elem(None, body.pats.len()), arena) };

    for &p in body.params {
        if matches!(body.pats.get(p.ix())?, Pat::Bind { sub: None, .. }) {
            with alloc = arena { decl_order.push(p); }
        }
    }
    for (s_idx, &sid) in prefix_stmts.iter().enumerate() {
        // A later assignment may initialize this binding inside the suffix.
        // Never read an uninitialized value to make a helper argument.
        let Some(&Stmt::Let { pat, init: Some(_), .. }) = body.stmts.get(sid.ix()) else { continue };
        if matches!(body.pats.get(pat.ix())?, Pat::Bind { sub: None, .. }) {
            with alloc = arena { decl_order.push(pat); }
            *prefix_stmt_of.get_mut(pat.ix())? = Some(s_idx);
        }
    }

    // Collect live-ins in declaration order.
    let mut live_ins = guard(CapVec::new(), arena);
    let mut in_live = with alloc = arena { scratch_vec(CapVec::from_elem(0u8, body.pats.len()), arena) };
    let mut earliest_non_copy_prefix_stmt: Option<usize> = None;

    for &p in decl_order.iter() {
        let ix = p.ix();
        if *suffix_used.get(ix)? == 0 || *suffix_declared.get(ix)? != 0 {
            continue;
        }
        if *pat_simple_bind.get(ix)? == 0 || *pat_borrowed.get(ix)? != 0 {
            return None;
        }
        let is_copy = *pat_copy.get(ix)? != 0;
        // Reject non-Copy bindings that were mutated before or during the suffix if they could have
        // drop-flag ambiguity; simple immutable owned bindings (like `let s = s.into();`) pass!
        if !is_copy && *pat_mutated.get(ix)? != 0 {
            return None;
        }
        if !is_copy {
            // Non-Copy param declared before prefix statements: moving it into the helper while
            // prefix statements own other locals would drop the param BEFORE prefix locals!
            // Allow non-Copy params ONLY when `prefix_stmts.is_empty()`; allow non-Copy prefix
            // `let` bindings ONLY when no later prefix `let` stays unmoved in the thunk.
            match *prefix_stmt_of.get(ix)? {
                None => {
                    if !prefix_stmts.is_empty() {
                        return None;
                    }
                }
                Some(s_idx) => {
                    earliest_non_copy_prefix_stmt = Some(match earliest_non_copy_prefix_stmt {
                        Some(prev) => prev.min(s_idx),
                        None => s_idx,
                    });
                }
            }
        }
        with alloc = arena { live_ins.0.push(LiveIn { pat: p, ty: *checked.local_ty.get(ix)?, is_copy }); }
        *in_live.get_mut(ix)? = 1;
        if !matches!(u32::try_from(live_ins.0.len()), Ok(len) if len <= max_live_ins) {
            return None;
        }
    }

    // Verify no outer binding referenced in the suffix was missed (e.g. complex destructured param).
    for (ix, &used) in suffix_used.iter().enumerate() {
        if used != 0 && *suffix_declared.get(ix)? == 0 && *in_live.get(ix)? == 0 {
            return None;
        }
    }

    if prefix_stmts.is_empty() && !parameter_drops_preserved(body.params, pat_copy, &in_live) {
        return None;
    }

    // Drop-order guard: if any non-Copy prefix `let` binding at `s_idx` is moved into the helper,
    // no later prefix `let` statement (`> s_idx`) may leave an unmoved non-Copy binding in the
    // thunk (which would otherwise drop AFTER the helper instead of BEFORE `s_idx`).
    if let Some(first_moved) = earliest_non_copy_prefix_stmt {
        // A prefix use can move just one field. Passing the whole binding
        // would then read the moved field and recreate its drop flag.
        for (i, expr) in body.exprs.iter().enumerate() {
            let Expr::Local(p) = expr else { continue };
            if *suffix_set.get(i)? == 0 && *in_live.get(p.ix())? != 0 && *pat_copy.get(p.ix())? == 0 {
                return None;
            }
        }
        for &sid in prefix_stmts.get(first_moved + 1..)? {
            if let Stmt::Let { pat, init, .. } = *body.stmts.get(sid.ix())? {
                let ix = pat.ix();
                if *pat_copy.get(ix)? == 0 && *in_live.get(ix)? == 0 {
                    return None;
                }
                let Some(init) = init else { continue };
                // Extended temporaries stay in the thunk and must drop first.
                if visit_extended_temps(body, checked, init, &mut |_| true)? {
                    return None;
                }
            }
        }
    }

    Some(live_ins)
}

#[expect(
    clippy::too_many_arguments,
    reason = "computes deterministic structural ItemKey for an outlined AST region"
)]
fn hash_ast_region_key<A: Allocator + Copy>(
    owner: ItemKey,
    region_index: u32,
    kind: MonoRegionKind,
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
    live_ins: &[LiveIn],
    ret_ty: PTy,
    ret_from_sig: bool,
    alloc: A,
) -> Result<Option<ItemKey>, BuildError> {
    let erased = blaze_own::Erased::new(alloc);
    let mut lo = StableHasher::new(MONO_OUTLINE_DOMAIN_LO);
    let mut hi = StableHasher::new(MONO_OUTLINE_DOMAIN_HI);
    let tys = checked.types.view();
    for h in [&mut lo, &mut hi] {
        h.u128(owner.0);
        h.u32(region_index);
        match kind {
            MonoRegionKind::BlockSuffix { block, split_stmt } => {
                h.tag(1);
                h.u32(block.0);
                let Ok(split) = u32::try_from(split_stmt) else { return Ok(None) };
                h.u32(split);
            }
            MonoRegionKind::ColdExpr { expr } => {
                h.tag(2);
                h.u32(expr.0);
            }
        }
        let Ok(count) = u32::try_from(live_ins.len()) else { return Ok(None) };
        h.u32(count);
        for li in live_ins {
            h.u32(li.pat.0);
            h.tag(u8::from(li.is_copy));
            let digest = type_id_hash(li.ty, tys, erased.handle())?;
            h.u128(digest);
        }
        let ret_table: PTys<'_> = if ret_from_sig { sig.types } else { tys };
        let digest = type_id_hash(ret_ty, ret_table, erased.handle())?;
        h.u128(digest);
        // Hash structural expression range counts & spans (item-relative, zero host paths).
        match kind {
            MonoRegionKind::BlockSuffix { block, split_stmt } => {
                let Some(&Expr::Block { stmts, tail, .. }) = body.exprs.get(block.ix()) else { return Ok(None) };
                let Some(suffix) = crate::checked_lookup::list(body.stmt_lists, stmts)
                    .and_then(|list| list.get(split_stmt..)) else { return Ok(None) };
                let Ok(count) = u32::try_from(suffix.len()) else { return Ok(None) };
                h.u32(count);
                for &sid in suffix {
                    h.u32(sid.0);
                }
                if let Some(t) = tail {
                    h.u32(t.0);
                    if let Some(r) = body.expr_ranges.get(t.ix()) {
                        h.u32(r.start);
                        h.u32(r.end);
                    }
                }
            }
            MonoRegionKind::ColdExpr { expr } => {
                if let Some(r) = body.expr_ranges.get(expr.ix()) {
                    h.u32(r.start);
                    h.u32(r.end);
                }
            }
        }
    }
    Ok(Some(ItemKey(u128::from(lo.finish()) | (u128::from(hi.finish()) << 64))))
}

#[cfg(test)]
mod tests {
    use super::{
        ItemKey, List, PNode, PTy, PatId, PortableTys, is_concrete, parameter_drops_preserved,
    };

    #[test]
    fn moving_a_parameter_cannot_reverse_two_drops() {
        let params = [PatId(1), PatId(0)];
        assert!(!parameter_drops_preserved(&params, &[0, 0], &[0, 1]));
        assert!(parameter_drops_preserved(&params, &[0, 0], &[1, 0]));
        assert!(parameter_drops_preserved(&params, &[0, 0], &[1, 1]));
        assert!(parameter_drops_preserved(&params, &[1, 0], &[0, 1]));
    }

    /// A shared DAG with 41 nodes has more paths than MAX_TYPE_NODES. Only
    /// distinct reachable nodes should consume the budget or scratch storage.
    fn concrete_scratch(unrelated: u64) -> usize {
        let heap = blaze_own::testing::heap();
        let mut tys = PortableTys::new_in(heap.alloc());
        for n in 0..unrelated {
            if let Err(err) = tys.usize_value(n) {
                panic!("unrelated constant: {err:?}");
            }
        }
        let owner = ItemKey(1);
        let scratch = blaze_own::HeapArena::new();
        let mut ty = match tys.intern(PNode::Bool) {
            Ok(ty) => ty,
            Err(err) => panic!("bool: {err:?}"),
        };
        assert!(is_concrete(tys.view(), ty, owner, scratch.alloc()));
        assert_eq!(scratch.used(), 0);
        for _ in 0..40 {
            let pair = match tys.intern_list(&[ty, ty]) {
                Ok(pair) => pair,
                Err(err) => panic!("pair: {err:?}"),
            };
            ty = match tys.intern(PNode::Tuple(pair)) {
                Ok(tuple) => tuple,
                Err(err) => panic!("tuple: {err:?}"),
            };
        }
        assert!(is_concrete(tys.view(), ty, owner, scratch.alloc()));
        let bytes = scratch.used();
        let param = match tys.intern(PNode::Param(0)) {
            Ok(param) => param,
            Err(err) => panic!("T: {err:?}"),
        };
        let mixed = match tys.intern_list(&[param, ty]) {
            Ok(mixed) => mixed,
            Err(err) => panic!("mixed pair: {err:?}"),
        };
        let generic = match tys.intern(PNode::Tuple(mixed)) {
            Ok(generic) => generic,
            Err(err) => panic!("(T, tuple): {err:?}"),
        };
        assert!(!is_concrete(tys.view(), generic, owner, scratch.alloc()));
        assert!(!is_concrete(tys.view(), PTy(u32::MAX), owner, scratch.alloc()));
        bytes
    }

    #[test]
    fn concreteness_scratch_is_independent_of_the_signature_table() {
        assert_eq!(concrete_scratch(0), concrete_scratch(4096));
    }

    #[test]
    fn unresolved_or_owner_dependent_fields_prevent_outlining() -> Result<(), blaze_typeck::CheckError> {
        let heap = blaze_own::testing::heap();
        let mut tys = PortableTys::new_in(heap.alloc());
        let scratch = blaze_own::HeapArena::new();
        let owner = ItemKey(1);
        let unrelated = ItemKey(2);
        let concrete = tys.intern(PNode::Bool)?;
        let len = tys.intern(PNode::ConstParam(0))?;
        for node in [
            PNode::Opaque(unrelated, List::EMPTY),
            PNode::Closure { owner, ordinal: 0, args: List::EMPTY },
            PNode::Coroutine { owner, ordinal: 0, args: List::EMPTY },
            PNode::Param(0),
            PNode::Array(concrete, len),
        ] {
            let field = tys.intern(node)?;
            let fields = tys.intern_list(&[concrete, field])?;
            let aggregate = tys.intern(PNode::Tuple(fields))?;
            assert!(!is_concrete(tys.view(), aggregate, owner, scratch.alloc()));
        }
        Ok(())
    }
}
