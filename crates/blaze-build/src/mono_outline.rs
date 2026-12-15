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

use blaze_own::Vec;
use blaze_typeck::{
    AdjustKind, BodyView, Checked, Def, Expr, ExprId, FnPtrHeader, FnSig, ItemKey, List,
    PNode, PTy, PTys, Pat, PatId, PortableTys, StableHasher, Stmt, StructBase,
};

use crate::checked_lookup::{adjustments, expr_def};
use crate::instance::{PtyMap, each_child, type_id_hash};
use crate::shape_mono::{CanonicalShapeId, QuotientKey, Refusal, ShapeDeduper, TargetAbi};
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

/// Whole-body counterpart to the source region planner. The driver owns the
/// address-escape scan and source evidence. Require both before sharing even
/// two byte-identical bodies. The declaration query returns the owner and
/// whether the input is a non-null reference for a single-parameter pointer
/// identity function. A generic signature without the body is insufficient.
impl<A: Allocator + Copy> ShapeDeduper<'static, A> {
    pub fn push_pointer_outline<'v>(
        &mut self,
        abi: TargetAbi,
        body: blaze_lir::Verified<'v>,
        declaration: impl FnOnce() -> Result<(ItemKey, bool), Refusal>,
        representative: impl FnOnce(usize) -> Option<blaze_lir::Verified<'v>>,
    ) -> CanonicalShapeId {
        use blaze_lir::func::{Conv, Ext, ParamKind};
        use blaze_lir::{Op, Ty};
        let view = body.view();
        if !view.refs.is_empty() || !view.datas.is_empty() || !view.data_bytes.is_empty()
            || !view.data_relocs.is_empty() || !view.data_positions.is_empty()
            || !view.asms.is_empty() || !view.asm_operands.is_empty() || !view.intrinsics.is_empty()
            || view.head.ptr_bits != 64 || view.len() > 64
            || view.head.attrs & blaze_lir::func::FnAttrs::NAKED != 0
        {
            return self.push(Err(Refusal::UnknownBody));
        }
        let sig = view.sig(blaze_lir::func::SigId(view.head.sig));
        let ([arg], [ret]) = (sig.params, sig.rets) else {
            return self.push(Err(Refusal::UnknownLayout));
        };
        if arg.ty != Ty::PTR.0 || ret.ty != Ty::PTR.0 || sig.bits != 0
            || sig.conv != Conv::C as u8
            || arg.kind != ParamKind::Value as u8 || ret.kind != ParamKind::Value as u8
            || arg.ext != Ext::None as u8 || ret.ext != Ext::None as u8
            || !(0..view.len()).all(|at| matches!(view.op(at),
                Op::Param | Op::SlotAddr | Op::Load | Op::Store | Op::Jump | Op::Return))
        {
            return self.push(Err(Refusal::UnknownBody));
        }
        let key = declaration().and_then(|(owner, nonnull)| QuotientKey::pointer(owner, abi, nonnull));
        // Includes the entire signature, extension and aliasing facts, calling
        // convention, instruction operands, attributes and source positions.
        self.push_checked(key, |first| representative(first).is_some_and(|f| f.view() == view))
    }
}

/// Proves that the type has no reference to the instance's generic arguments.
fn is_concrete<A: Allocator + Copy>(tys: PTys<'_>, mut ty: PTy, owner: ItemKey, alloc: A) -> bool {
    let erased = blaze_own::Erased::new(alloc);
    let mut pending = Vec::new_in(erased.handle());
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
        if each_child(tys, node, &mut pending).is_err() {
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
pub struct MonoRegion<A: Allocator> {
    /// Region ordinal within `body.owner` (`0, 1, ...`).
    pub index: u32,
    /// Deterministic, content-addressed, item-relative synthetic `ItemKey` (zero host paths,
    /// zero generic substs; Rule 21, Rule 25).
    pub key: ItemKey,
    /// Syntactic region boundary in `body`.
    pub kind: MonoRegionKind,
    /// Concrete live-in bindings in deterministic declaration order.
    pub live_ins: Vec<LiveIn, A>,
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

/// Summary counters for [`plan_mono_outlines`].
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct MonoOutlineStats {
    pub outlined_regions: u32,
    pub cold_regions: u32,
    pub total_exprs_outlined: u32,
}

/// Planned monomorphic regions for one generic function body.
pub struct MonoOutlinePlan<A: Allocator> {
    pub regions: Vec<MonoRegion<A>, A>,
    pub stats: MonoOutlineStats,
}

impl<A: Allocator> MonoOutlinePlan<A> {
    pub fn empty_in(alloc: A) -> Self {
        Self { regions: Vec::new_in(alloc), stats: MonoOutlineStats::default() }
    }

    /// Finds the region index whose `BlockSuffix` covers `block`, if any.
    pub fn block_suffix(&self, block: ExprId) -> Option<usize> {
        self.regions.iter().position(
            |r| matches!(r.kind, MonoRegionKind::BlockSuffix { block: b, .. } if b == block),
        )
    }

    /// Finds the region index whose `ColdExpr` covers `expr`, if any.
    pub fn cold_expr(&self, expr: ExprId) -> Option<usize> {
        self.regions
            .iter()
            .position(|r| matches!(r.kind, MonoRegionKind::ColdExpr { expr: e } if e == expr))
    }
}

/// Lowers the independently callable body of a planned outline through Stage A.
pub(crate) fn lower_region<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
    target: MonoOutlineTarget,
    subst: &mut Subst<'_, '_>,
    adts: &dyn Adts,
    alloc: A,
) -> Result<crate::body_lower::DirectAirLowering<A>, BuildError> {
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
    let plan =
        plan_mono_outlines(body, checked, sig, &OutlineOpts::for_generic(generic_count), alloc);
    let region = plan
        .regions
        .get(target.region_index as usize)
        .ok_or_else(|| malformed("a monomorphic outlined region index past the plan"))?;
    if region.key != target.region_key {
        return Err(malformed("a monomorphic outlined region with a mismatched key"));
    }
    let mut params = Vec::with_capacity_in(region.live_ins.len(), alloc);
    let mut inputs = Vec::with_capacity_in(region.live_ins.len(), alloc);
    let checked_types = checked.types.view();
    let scratch = subst.scratch;
    let mut signature_types = PortableTys::new_in(scratch);
    for live in &region.live_ins {
        params.push(live.pat);
        inputs.push(copy_written(
            checked_types,
            live.ty,
            &[],
            body,
            &mut signature_types,
            scratch,
        )?);
    }
    let output_types = if region.ret_from_sig { sig.types } else { checked_types };
    let output =
        copy_written(output_types, region.ret_ty, &[], body, &mut signature_types, scratch)?;
    let outline_sig = FnSig {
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
    let mut suffix_exprs = Vec::new_in(alloc);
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
            suffix_exprs.extend_from_slice(body.exprs);
            suffix_exprs[block.ix()] = Expr::Block { stmts, tail, scope };
            (block, suffix_exprs.as_slice())
        }
    };
    let outline = BodyView {
        params: &params,
        root,
        exprs,
        requires: &[],
        ensures: &[],
        ensures_ret: None,
        ..*body
    };
    let entry = crate::mono_outline_instance(target, subst.ground)?;
    let mut air = crate::body_lower::lower_checked_direct(
        &outline,
        checked,
        &outline_sig,
        subst,
        adts,
        alloc,
        crate::body_lower::LowerEntry::Owned { source_entry: false },
        crate::ContractAssumeMode::VerifiedOnly,
        false,
    )?;
    air.entry = Some(entry);
    air.using_caps = target.caps;
    Ok(air)
}

/// Whether moving source into a helper can preserve the owner's contracts and region drops.
pub(crate) fn outline_available(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
) -> bool {
    sig.header.abi == FnPtrHeader::RUST.abi
        && !sig.c_variadic
        && !checked.suspends
        && body.requires.is_empty()
        && body.ensures.is_empty()
        && body.region_stmts.is_empty()
        && body.with_stmts.is_empty()
        && checked.local_region_owners.is_empty()
        && (sig.using_params.is_empty()
            || matches!(sig.using_params, [param] if param.cap() == UsingCap::CallerLocation))
}

/// Analyzes `(body, checked, sig)` and plans maximal monomorphic regions to
/// outline from this generic function. Pure, iterative, zero hardcoded trait names.
pub fn plan_mono_outlines<A: Allocator + Copy>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    sig: &FnSig<'_>,
    opts: &OutlineOpts<'_>,
    alloc: A,
) -> MonoOutlinePlan<A> {
    if opts.generic_param_count == 0
        || !opts.is_rust_abi
        || opts.has_inline_for
        || body.coroutine.is_some()
        || !body.super_lets.is_empty()
        || body.exprs.is_empty()
        || !outline_available(body, checked, sig)
    {
        return MonoOutlinePlan::empty_in(alloc);
    }

    let n_exprs = body.exprs.len();
    let n_pats = body.pats.len();
    let tys = checked.types.view();
    let owner = body.owner;
    let mut reflection_items = Vec::from_slice_in(opts.reflection_items, alloc);
    reflection_items.as_mut_slice().sort_unstable();

    // 1. Precompute concreteness & trivial-Copy for every `PatId`'s local type.
    let mut pat_concrete: Vec<u8, A> = Vec::new_in(alloc);
    let mut pat_copy: Vec<u8, A> = Vec::new_in(alloc);
    let mut pat_simple_bind: Vec<u8, A> = Vec::new_in(alloc);
    pat_concrete.resize(n_pats, 0);
    pat_copy.resize(n_pats, 0);
    pat_simple_bind.resize(n_pats, 0);

    for i in 0..n_pats {
        if checked.pat_ty.get(i).is_some_and(|&ty| is_concrete(tys, ty, owner, alloc)) {
            pat_concrete[i] = 1;
        }
        let Pat::Bind { ann, sub: None, .. } = body.pats[i] else { continue };
        let Some(&lty) = checked.local_ty.get(i) else { continue };
        if ann.by_ref.is_none() && is_concrete(tys, lty, owner, alloc) {
            let Ok(copy) = crate::body_lower::place::is_copy_pty(tys, lty, None, alloc) else {
                return MonoOutlinePlan::empty_in(alloc);
            };
            pat_simple_bind[i] = 1;
            pat_copy[i] = u8::from(copy);
        }
    }

    // 2. Build postorder of expressions reachable from `body.root` (iterative, zero recursion).
    let mut visited: Vec<u8, A> = Vec::new_in(alloc);
    visited.resize(n_exprs, 0);
    let mut postorder: Vec<ExprId, A> = Vec::with_capacity_in(n_exprs, alloc);
    let mut stack: Vec<(ExprId, bool), A> = Vec::new_in(alloc);
    let mut children: Vec<ExprId, A> = Vec::new_in(alloc);
    if body.root.ix() < n_exprs {
        stack.push((body.root, false));
    }
    while let Some((e, expanded)) = stack.pop() {
        let ix = e.ix();
        if ix >= n_exprs {
            continue;
        }
        if expanded {
            postorder.push(e);
            continue;
        }
        if visited[ix] != 0 {
            continue;
        }
        visited[ix] = 1;
        stack.push((e, true));
        children.clear();
        collect_expr_children(body, e, &mut children);
        for &c in children.iter().rev() {
            if c.ix() < n_exprs && visited[c.ix()] == 0 {
                stack.push((c, false));
            }
        }
    }

    // 3. Bottom-up pass over `postorder`: compute per-expression concreteness, AST node count,
    //    `has_return`, `has_break_or_continue`, and record `borrowed_pats` / `mutated_pats` /
    //    `moved_in_branch_pats`.
    let mut expr_concrete: Vec<u8, A> = Vec::new_in(alloc);
    let mut expr_size: Vec<u32, A> = Vec::new_in(alloc);
    let mut expr_has_return: Vec<u8, A> = Vec::new_in(alloc);
    expr_concrete.resize(n_exprs, 0);
    expr_size.resize(n_exprs, 0);
    expr_has_return.resize(n_exprs, 0);

    let mut pat_borrowed: Vec<u8, A> = Vec::new_in(alloc);
    let mut pat_mutated: Vec<u8, A> = Vec::new_in(alloc);
    pat_borrowed.resize(n_pats, 0);
    pat_mutated.resize(n_pats, 0);
    let mut roots = Vec::new_in(alloc);
    roots.resize(n_exprs, None);

    for &e in postorder.iter() {
        let ix = e.ix();
        let expr = body.exprs[ix];

        // Record address-taken & mutated locals across the body.
        if record_pat_effects(&mut roots, checked, e, expr, &mut pat_borrowed, &mut pat_mutated).is_none() {
            return MonoOutlinePlan::empty_in(alloc);
        }

        // Compute children stats.
        children.clear();
        collect_expr_children(body, e, &mut children);
        let mut size = 1u32;
        let mut kids_concrete = true;
        let mut has_ret = matches!(expr, Expr::Return { .. });

        for &c in children.iter() {
            if c.ix() < n_exprs {
                size = size.saturating_add(expr_size[c.ix()]);
                if expr_concrete[c.ix()] == 0 {
                    kids_concrete = false;
                }
                if expr_has_return[c.ix()] != 0 {
                    has_ret = true;
                }
            } else {
                kids_concrete = false;
            }
        }
        expr_size[ix] = size;
        expr_has_return[ix] = u8::from(has_ret);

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
            expr_concrete[ix] = 1;
        }
    }

    let mut plan = MonoOutlinePlan::empty_in(alloc);
    let mut covered: Vec<u8, A> = Vec::new_in(alloc);
    covered.resize(n_exprs, 0);

    // 4. Candidate 1: Root block concrete suffix (`fn f<P: ...>(p: P, ...) { let x = p.as_ref(); <suffix> }`).
    let sig_output_concrete = is_concrete(sig.types, sig.output, owner, alloc);
    let root_has_adjusts = !adjustments(checked, body.root).is_empty();
    let root_suffix = body.exprs.get(body.root.ix()).and_then(|&root| {
        if !sig_output_concrete || root_has_adjusts {
            return None;
        }
        let Expr::Block { stmts, tail, .. } = root else { return None };
        let stmt_ids = body.stmt_lists.get(stmts.range())?;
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
            Some(t) => t.ix() < n_exprs && expr_concrete[t.ix()] != 0,
            None => true,
        };
        if tail_ok {
            // Walk backward from the end of `stmt_ids` to find the earliest concrete statement.
            let mut split = stmt_ids.len();
            while split > 0 {
                let s = stmt_ids[split - 1];
                if !stmt_is_concrete(body, checked, s, &expr_concrete, &pat_concrete, alloc) {
                    break;
                }
                split -= 1;
            }

            // Try `split`, advancing forward if live-in or drop-order rules reject an earlier split.
            for split in (split..=stmt_ids.len()).take(MAX_REGION_PROBES) {
                // Must have at least one statement or a non-empty tail, and enough concrete work.
                let mut suffix_exprs = tail.map_or(0, |t| expr_size[t.ix()]);
                for &sid in &stmt_ids[split..] {
                    suffix_exprs =
                        suffix_exprs.saturating_add(stmt_expr_size(body, sid, &expr_size));
                }
                if suffix_exprs < opts.min_stmts {
                    break;
                }

                // Ensure any `break`/`continue` in the suffix targets a loop/block INSIDE the suffix.
                let mut suffix_set: Vec<u8, A> = Vec::new_in(alloc);
                suffix_set.resize(n_exprs, 0);
                let mut suffix_declared: Vec<u8, A> = Vec::new_in(alloc);
                suffix_declared.resize(n_pats, 0);
                let mut suffix_used: Vec<u8, A> = Vec::new_in(alloc);
                suffix_used.resize(n_pats, 0);
                mark_suffix_sets(
                    body,
                    &stmt_ids[split..],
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
                    &stmt_ids[..split],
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
                    let region_index = plan.regions.len() as u32;
                    let Some(key) = hash_ast_region_key(
                        owner,
                        region_index,
                        MonoRegionKind::BlockSuffix { block: body.root, split_stmt: split },
                        body,
                        checked,
                        sig,
                        &live_ins,
                        sig.output,
                        true,
                        alloc,
                    ) else {
                        continue;
                    };
                    for i in 0..n_exprs {
                        if suffix_set[i] != 0 {
                            covered[i] = 1;
                        }
                    }
                    plan.stats.outlined_regions += 1;
                    plan.stats.total_exprs_outlined += suffix_exprs;
                    plan.regions.push(MonoRegion {
                        index: region_index,
                        key,
                        kind: MonoRegionKind::BlockSuffix { block: body.root, split_stmt: split },
                        live_ins,
                        ret_ty: sig.output,
                        ret_from_sig: true,
                        expr_count: suffix_exprs,
                        is_cold_suffix: false,
                    });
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
        if covered[ix] != 0 || expr_concrete[ix] == 0 || e == body.root {
            continue;
        }
        if expr_size[ix] < opts.min_cold_stmts {
            continue;
        }
        // Must have concrete diverging type `!` (`PNode::Never`) and no outer `return`.
        if expr_has_return[ix] != 0 {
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
        let mut sub_set: Vec<u8, A> = Vec::new_in(alloc);
        sub_set.resize(n_exprs, 0);
        let mut sub_declared: Vec<u8, A> = Vec::new_in(alloc);
        sub_declared.resize(n_pats, 0);
        let mut sub_used: Vec<u8, A> = Vec::new_in(alloc);
        sub_used.resize(n_pats, 0);
        mark_expr_sets(body, e, &mut sub_set, &mut sub_declared, &mut sub_used, alloc);

        if !targets_contained(body, &sub_set) {
            continue;
        }

        // Collect outer `Copy` concrete live-ins (never borrowed outside, never mutated).
        let mut live_ins: Vec<LiveIn, A> = Vec::new_in(alloc);
        let mut ok = true;
        for p in 0..n_pats {
            if sub_used[p] == 0 || sub_declared[p] != 0 {
                continue;
            }
            if pat_simple_bind[p] == 0
                || pat_copy[p] == 0
                || pat_borrowed[p] != 0
                || pat_mutated[p] != 0
            {
                ok = false;
                break;
            }
            live_ins.push(LiveIn { pat: PatId(p as u32), ty: checked.local_ty[p], is_copy: true });
            if live_ins.len() as u32 > opts.max_live_ins {
                ok = false;
                break;
            }
        }
        if !ok {
            continue;
        }

        let region_index = plan.regions.len() as u32;
        let Some(key) = hash_ast_region_key(
            owner,
            region_index,
            MonoRegionKind::ColdExpr { expr: e },
            body,
            checked,
            sig,
            &live_ins,
            ety,
            false,
            alloc,
        ) else {
            continue;
        };
        for i in 0..n_exprs {
            if sub_set[i] != 0 {
                covered[i] = 1;
            }
        }
        plan.stats.outlined_regions += 1;
        plan.stats.cold_regions += 1;
        plan.stats.total_exprs_outlined += expr_size[ix];
        plan.regions.push(MonoRegion {
            index: region_index,
            key,
            kind: MonoRegionKind::ColdExpr { expr: e },
            live_ins,
            ret_ty: ety,
            ret_from_sig: false,
            expr_count: expr_size[ix],
            is_cold_suffix: true,
        });
    }

    plan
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
                let has_super_let = body
                    .stmt_lists
                    .get(stmts.range())?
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
                for arm in body.arms.get(arms.range())? {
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
                for field in body.field_inits.get(fields.range())? {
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
    for &elem in body.expr_lists.get(elems.range())? {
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

fn collect_expr_children<A: Allocator>(body: &BodyView<'_>, e: ExprId, out: &mut Vec<ExprId, A>) {
    match body.exprs[e.ix()] {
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
        | Expr::Let { init: x, .. } => out.push(x),
        Expr::Break { value, .. } | Expr::Return { value } => {
            if let Some(v) = value {
                out.push(v);
            }
        }
        Expr::Binary { lhs, rhs, .. }
        | Expr::Assign { lhs, rhs }
        | Expr::AssignOp { lhs, rhs, .. }
        | Expr::Index { base: lhs, index: rhs } => {
            out.push(lhs);
            out.push(rhs);
        }
        Expr::If { cond, then, else_ } => {
            out.push(cond);
            out.push(then);
            if let Some(el) = else_ {
                out.push(el);
            }
        }
        Expr::Block { stmts, tail, .. } | Expr::ConstBlock { stmts, tail, .. } => {
            if let Some(list) = body.stmt_lists.get(stmts.range()) {
                for &sid in list {
                    if let Some(&st) = body.stmts.get(sid.ix()) {
                        match st {
                            Stmt::Let { init, else_, .. } => {
                                if let Some(i) = init {
                                    out.push(i);
                                }
                                if let Some(el) = else_ {
                                    out.push(el);
                                }
                            }
                            Stmt::Expr { expr, .. } => out.push(expr),
                            Stmt::Item => {}
                        }
                    }
                }
            }
            if let Some(t) = tail {
                out.push(t);
            }
        }
        Expr::Match { scrutinee, arms } => {
            out.push(scrutinee);
            if let Some(list) = body.arms.get(arms.range()) {
                for arm in list {
                    if let Some(g) = arm.guard {
                        out.push(g);
                    }
                    out.push(arm.body);
                }
            }
        }
        Expr::Call { callee, args } => {
            out.push(callee);
            if let Some(list) = body.expr_lists.get(args.range()) {
                out.extend_from_slice(list);
            }
        }
        Expr::MethodCall { receiver, args, .. } => {
            out.push(receiver);
            if let Some(list) = body.expr_lists.get(args.range()) {
                out.extend_from_slice(list);
            }
        }
        Expr::Tuple { elems } | Expr::Array { elems } | Expr::FormatArgs { args: elems, .. } => {
            if let Some(list) = body.expr_lists.get(elems.range()) {
                out.extend_from_slice(list);
            }
        }
        Expr::Repeat { elem, count, .. } => {
            out.push(elem);
            if let Some(c) = count {
                out.push(c);
            }
        }
        Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
            if let Some(list) = body.field_inits.get(fields.range()) {
                for f in list {
                    out.push(f.expr);
                }
            }
            if let StructBase::Expr(b) = base {
                out.push(b);
            }
        }
        Expr::Closure { body: cb, .. } => out.push(cb),
        Expr::OffsetOf { .. } | Expr::Asm { .. } => {}
    }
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
    roots[e.ix()] = Some(root);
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
            if p.ix() >= pat_concrete.len() || pat_concrete[p.ix()] == 0 {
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
            let Some(list) = body.arms.get(arms.range()) else {
                return false;
            };
            for arm in list {
                if !pat_tree_concrete(body, checked, arm.pat, pat_concrete, alloc) {
                    return false;
                }
            }
        }
        Expr::Block { stmts, .. } => {
            let Some(list) = body.stmt_lists.get(stmts.range()) else {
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
        let item = checked.callees.column::<1>()[at];
        if reflection_items.binary_search(&item).is_ok() {
            return false;
        }
        let args = checked.callees.column::<2>()[at];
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
    let mut stack: Vec<PatId, A> = Vec::new_in(alloc);
    stack.push(root);
    while let Some(p) = stack.pop() {
        let ix = p.ix();
        if ix >= body.pats.len() || pat_concrete[ix] == 0 {
            return false;
        }
        if checked.pat_const_args_of(p).is_some() {
            return false;
        }
        match body.pats[ix] {
            Pat::Missing => return false,
            Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Path(_) | Pat::Regex { .. } => {}
            Pat::Bind { sub, .. } => {
                if let Some(s) = sub {
                    stack.push(s);
                }
            }
            Pat::Ref { inner, .. } => stack.push(inner),
            Pat::Tuple { elems, .. }
            | Pat::TupleStruct { elems, .. }
            | Pat::Or { alts: elems }
            | Pat::Slice { elems, .. } => {
                let Some(list) = body.pat_lists.get(elems.range()) else {
                    return false;
                };
                stack.extend_from_slice(list);
            }
            Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                let Some(list) = body.field_pats.get(fields.range()) else {
                    return false;
                };
                for fp in list {
                    stack.push(fp.pat);
                }
            }
            Pat::Range { lo, hi, .. } => {
                if let Some(l) = lo {
                    stack.push(l);
                }
                if let Some(h) = hi {
                    stack.push(h);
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
        Stmt::Expr { expr, .. } => expr.ix() < expr_concrete.len() && expr_concrete[expr.ix()] != 0,
        Stmt::Let { pat, init, else_, .. } => {
            if !pat_tree_concrete(body, checked, pat, pat_concrete, alloc) {
                return false;
            }
            let concrete = |e: ExprId| expr_concrete.get(e.ix()).is_some_and(|&flag| flag != 0);
            init.is_none_or(concrete) && else_.is_none_or(concrete)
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
    let mut stack: Vec<PatId, A> = Vec::new_in(alloc);
    stack.push(root);
    while let Some(p) = stack.pop() {
        let ix = p.ix();
        if ix >= body.pats.len() {
            continue;
        }
        match body.pats[ix] {
            Pat::Bind { sub, .. } => {
                declared[ix] = 1;
                if let Some(s) = sub {
                    stack.push(s);
                }
            }
            Pat::Ref { inner, .. } => stack.push(inner),
            Pat::Tuple { elems, .. }
            | Pat::TupleStruct { elems, .. }
            | Pat::Or { alts: elems }
            | Pat::Slice { elems, .. } => {
                if let Some(list) = body.pat_lists.get(elems.range()) {
                    stack.extend_from_slice(list);
                }
            }
            Pat::Struct { fields, .. } | Pat::Record { fields, .. } => {
                if let Some(list) = body.field_pats.get(fields.range()) {
                    for fp in list {
                        stack.push(fp.pat);
                    }
                }
            }
            Pat::Range { lo, hi, .. } => {
                if let Some(l) = lo {
                    stack.push(l);
                }
                if let Some(h) = hi {
                    stack.push(h);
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
    let mut stack: Vec<ExprId, A> = Vec::new_in(alloc);
    let mut kids: Vec<ExprId, A> = Vec::new_in(alloc);
    stack.push(root);
    while let Some(e) = stack.pop() {
        let ix = e.ix();
        if ix >= body.exprs.len() || expr_set[ix] != 0 {
            continue;
        }
        expr_set[ix] = 1;
        match body.exprs[ix] {
            Expr::Local(p) => {
                if p.ix() < used.len() {
                    used[p.ix()] = 1;
                }
            }
            Expr::Let { pat, .. } => mark_pat_declared(body, pat, declared, alloc),
            Expr::Match { arms, .. } => {
                if let Some(list) = body.arms.get(arms.range()) {
                    for arm in list {
                        mark_pat_declared(body, arm.pat, declared, alloc);
                    }
                }
            }
            Expr::Block { stmts, .. } => {
                if let Some(list) = body.stmt_lists.get(stmts.range()) {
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
        collect_expr_children(body, e, &mut kids);
        stack.extend_from_slice(&kids);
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
        match body.exprs[i] {
            Expr::Break { target, .. } | Expr::Continue { target } => {
                if target.ix() >= expr_set.len() || expr_set[target.ix()] == 0 {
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
fn collect_root_suffix_live_ins<A: Allocator + Copy>(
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
    alloc: A,
) -> Option<Vec<LiveIn, A>> {
    // Track declaration order of all outer bindings (params first, then prefix `let` statements).
    let mut decl_order: Vec<PatId, A> = Vec::new_in(alloc);
    let mut prefix_stmt_of: Vec<Option<usize>, A> = Vec::new_in(alloc);
    prefix_stmt_of.resize(body.pats.len(), None);

    for &p in body.params {
        if matches!(body.pats.get(p.ix())?, Pat::Bind { sub: None, .. }) {
            decl_order.push(p);
        }
    }
    for (s_idx, &sid) in prefix_stmts.iter().enumerate() {
        // A later assignment may initialize this binding inside the suffix.
        // Never read an uninitialized value to make a helper argument.
        let Some(&Stmt::Let { pat, init: Some(_), .. }) = body.stmts.get(sid.ix()) else { continue };
        if matches!(body.pats.get(pat.ix())?, Pat::Bind { sub: None, .. }) {
            decl_order.push(pat);
            prefix_stmt_of[pat.ix()] = Some(s_idx);
        }
    }

    // Collect live-ins in declaration order.
    let mut live_ins: Vec<LiveIn, A> = Vec::new_in(alloc);
    let mut in_live: Vec<u8, A> = Vec::new_in(alloc);
    in_live.resize(body.pats.len(), 0);
    let mut earliest_non_copy_prefix_stmt: Option<usize> = None;

    for &p in decl_order.iter() {
        let ix = p.ix();
        if suffix_used[ix] == 0 || suffix_declared[ix] != 0 {
            continue;
        }
        if pat_simple_bind[ix] == 0 || pat_borrowed[ix] != 0 {
            return None;
        }
        let is_copy = pat_copy[ix] != 0;
        // Reject non-Copy bindings that were mutated before or during the suffix if they could have
        // drop-flag ambiguity; simple immutable owned bindings (like `let s = s.into();`) pass!
        if !is_copy && pat_mutated[ix] != 0 {
            return None;
        }
        if !is_copy {
            // Non-Copy param declared before prefix statements: moving it into the helper while
            // prefix statements own other locals would drop the param BEFORE prefix locals!
            // Allow non-Copy params ONLY when `prefix_stmts.is_empty()`; allow non-Copy prefix
            // `let` bindings ONLY when no later prefix `let` stays unmoved in the thunk.
            match prefix_stmt_of[ix] {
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
        live_ins.push(LiveIn { pat: p, ty: checked.local_ty[ix], is_copy });
        in_live[ix] = 1;
        if live_ins.len() as u32 > max_live_ins {
            return None;
        }
    }

    // Verify no outer binding referenced in the suffix was missed (e.g. complex destructured param).
    for (ix, &used) in suffix_used.iter().enumerate() {
        if used != 0 && suffix_declared[ix] == 0 && in_live[ix] == 0 {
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
            if suffix_set[i] == 0 && *in_live.get(p.ix())? != 0 && pat_copy[p.ix()] == 0 {
                return None;
            }
        }
        for &sid in &prefix_stmts[first_moved + 1..] {
            if let Stmt::Let { pat, init, .. } = *body.stmts.get(sid.ix())? {
                let ix = pat.ix();
                if *pat_copy.get(ix)? == 0 && in_live[ix] == 0 {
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
) -> Option<ItemKey> {
    let erased = blaze_own::Erased::new(alloc);
    let mut lo = StableHasher::new(MONO_OUTLINE_DOMAIN_LO);
    let mut hi = StableHasher::new(MONO_OUTLINE_DOMAIN_HI);
    let tys = checked.types.view();
    for h in [&mut lo, &mut hi] {
        h.u64(owner.0 as u64);
        h.u64((owner.0 >> 64) as u64);
        h.u32(region_index);
        match kind {
            MonoRegionKind::BlockSuffix { block, split_stmt } => {
                h.tag(1);
                h.u32(block.0);
                h.u32(split_stmt as u32);
            }
            MonoRegionKind::ColdExpr { expr } => {
                h.tag(2);
                h.u32(expr.0);
            }
        }
        h.u32(live_ins.len() as u32);
        for li in live_ins {
            h.u32(li.pat.0);
            h.tag(u8::from(li.is_copy));
            let digest = type_id_hash(li.ty, tys, erased.handle()).ok()?;
            h.u64(digest as u64);
            h.u64((digest >> 64) as u64);
        }
        let ret_table: PTys<'_> = if ret_from_sig { sig.types } else { tys };
        let digest = type_id_hash(ret_ty, ret_table, erased.handle()).ok()?;
        h.u64(digest as u64);
        h.u64((digest >> 64) as u64);
        // Hash structural expression range counts & spans (item-relative, zero host paths).
        match kind {
            MonoRegionKind::BlockSuffix { block, split_stmt } => {
                if let Some(Expr::Block { stmts, tail, .. }) = body.exprs.get(block.ix()).copied() {
                    if let Some(list) = body.stmt_lists.get(stmts.range()) {
                        h.u32((list.len() - split_stmt) as u32);
                        for &sid in &list[split_stmt..] {
                            h.u32(sid.0);
                        }
                    }
                    if let Some(t) = tail {
                        h.u32(t.0);
                        if let Some(r) = body.expr_ranges.get(t.ix()) {
                            h.u32(r.start);
                            h.u32(r.end);
                        }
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
    Some(ItemKey(u128::from(lo.finish()) | (u128::from(hi.finish()) << 64)))
}

#[cfg(test)]
mod tests {
    use super::*;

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
            tys.usize_value(n).expect("unrelated constant");
        }
        let owner = ItemKey(1);
        let scratch = blaze_own::HeapArena::new();
        let mut ty = tys.intern(PNode::Bool).expect("bool");
        assert!(is_concrete(tys.view(), ty, owner, scratch.alloc()));
        assert_eq!(scratch.used(), 0);
        for _ in 0..40 {
            let pair = tys.intern_list(&[ty, ty]).expect("pair");
            ty = tys.intern(PNode::Tuple(pair)).expect("tuple");
        }
        assert!(is_concrete(tys.view(), ty, owner, scratch.alloc()));
        let bytes = scratch.used();
        let param = tys.intern(PNode::Param(0)).expect("T");
        let mixed = tys.intern_list(&[param, ty]).expect("mixed pair");
        let generic = tys.intern(PNode::Tuple(mixed)).expect("(T, tuple)");
        assert!(!is_concrete(tys.view(), generic, owner, scratch.alloc()));
        assert!(!is_concrete(tys.view(), PTy(u32::MAX), owner, scratch.alloc()));
        bytes
    }

    #[test]
    fn concreteness_scratch_is_independent_of_the_signature_table() {
        assert_eq!(concrete_scratch(0), concrete_scratch(4096));
    }

    #[test]
    fn unresolved_or_owner_dependent_fields_prevent_outlining() {
        let heap = blaze_own::testing::heap();
        let mut tys = PortableTys::new_in(heap.alloc());
        let scratch = blaze_own::HeapArena::new();
        let owner = ItemKey(1);
        let unrelated = ItemKey(2);
        let concrete = tys.intern(PNode::Bool).unwrap();
        let len = tys.intern(PNode::ConstParam(0)).unwrap();
        for node in [
            PNode::Opaque(unrelated, List::EMPTY),
            PNode::Closure { owner, ordinal: 0, args: List::EMPTY },
            PNode::Coroutine { owner, ordinal: 0, args: List::EMPTY },
            PNode::Param(0),
            PNode::Array(concrete, len),
        ] {
            let field = tys.intern(node).unwrap();
            let fields = tys.intern_list(&[concrete, field]).unwrap();
            let aggregate = tys.intern(PNode::Tuple(fields)).unwrap();
            assert!(!is_concrete(tys.view(), aggregate, owner, scratch.alloc()));
        }
    }
}
