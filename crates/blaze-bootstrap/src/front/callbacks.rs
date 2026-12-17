//! Portable FnPtrHeader has no effect field. For bounded signatures, check the
//! resolved body with pointer types produced by typeck's own reification.
//! Joining distinct items with equal signatures and rows invokes
//! reify_fn_item -> with_fn_effects without widening. These witnesses exist
//! only during inference. Execution always uses the original expressions.

use blaze_own::{Alloc, DropWith};
use blaze_ty::effect_ty::{EffectRow, EffectSet};
use blaze_typeck::{
    BindAnn, BodyView, CallArgSpec, CheckError, CheckExtras, CheckExtrasReport, Checked,
    Def, DiagCode, Expr, ExprId, InferCtx, ItemKey, Limit, List, Lit, Malformed, Name, Needs,
    Outcome, PNode, PTy, Pat, PatId, PortableTys, Range, ScopeId, Stmt, StmtId, UnOp, UsingPassMode,
};

use super::{BootstrapWorld, LoweredFnSig};
use crate::error::{BootstrapError, fmt_msg};
use crate::guarded::Buffer;

mod patterns;

// Portable signatures carry only ABI, safety and arity. Resolve shapes and
// substitutions first. Dropping any non-host bit requires an exact replay,
// even when the destination turns out to be an unbounded pointer.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Phase {
    Exact,
    Shape,
    NeedsExact,
}

pub(super) fn row(phase: &core::cell::Cell<Phase>, row: EffectRow) -> EffectRow {
    if phase.get() != Phase::Exact {
        if let EffectRow::Concrete(set) = row {
            if !set.is_subset_of(EffectSet::HOST_ALL) {
                phase.set(Phase::NeedsExact);
                return EffectRow::concrete(set.intersection(EffectSet::HOST_ALL));
            }
        }
    }
    row
}

#[derive(Clone, Copy)]
enum Source {
    Value(usize),
    Binding(PatId),
}

/// Signature slots include the receiver and trailing capabilities. Binding
/// plans index only written arguments, including any legacy const positions.
fn argument(
    sig: &LoweredFnSig<'_>,
    checked: &Checked<'_>,
    report: Option<&CheckExtrasReport>,
    call: ExprId,
    has_receiver: bool,
    args: List,
    slot: u32,
) -> Option<Source> {
    if let Some(ordinal) = sig.using_params.iter().position(|p| p.param_index == slot) {
        let row = checked.call_using_args_of(call).iter().find(|r| crate::index(r.ordinal) == ordinal)?;
        return Some(Source::Binding(row.binding));
    }
    let receiver = usize::from(has_receiver);
    let mut param = crate::index(slot).checked_sub(receiver)?;
    let explicit = sig.inputs.len().checked_sub(sig.using_params.len())?.checked_sub(receiver)?;
    if args.range().len() > explicit && !sig.legacy_const_generics.is_empty() {
        param = (0..args.range().len()).filter(|&i| {
            !sig.legacy_const_generics.iter().any(|&pos| crate::index(pos) == i)
        }).nth(param)?;
    }
    let source = report.map_or(param, |r| r.param_to_source(call, param));
    args.range().nth(source).map(Source::Value)
}

struct Projection<'a> {
    exprs: Buffer<'a, Expr>,
    ranges: Buffer<'a, Range>,
    args: Buffer<'a, ExprId>,
    formals: Buffer<'a, PatId>,
    pats: Buffer<'a, Pat>,
    pat_ranges: Buffer<'a, Range>,
    stmts: Buffer<'a, Stmt>,
    lists: Buffer<'a, StmtId>,
    items: Buffer<'a, ItemKey>,
    witnesses: Buffer<'a, PatId>,
}

fn index(n: usize) -> Result<u32, CheckError> {
    u32::try_from(n).map_err(|_| CheckError::Limit(Limit::Table))
}

impl Projection<'_> {
    fn expr(&mut self, expr: Expr, at: Range) -> Result<ExprId, CheckError> {
        let id = ExprId(index(self.exprs.len())?);
        self.exprs.push(expr);
        self.ranges.push(at);
        Ok(id)
    }

    fn stmt(&mut self, stmt: Stmt) -> Result<(), CheckError> {
        self.lists.push(StmtId(index(self.stmts.len())?));
        self.stmts.push(stmt);
        Ok(())
    }

    fn bind(&mut self, ty: Option<PTy>, init: Option<ExprId>, at: Range) -> Result<PatId, CheckError> {
        let pat = PatId(index(self.pats.len())?);
        self.pats.push(Pat::Bind {
            ann: BindAnn { by_ref: None, mutable: init.is_some() },
            name: Name::of_index(pat.0), sub: None, ty: None,
        });
        self.pat_ranges.push(at);
        self.stmt(Stmt::Let { pat, ty, init, else_: None })?;
        Ok(pat)
    }

    fn block_expr(&self, start: u32, tail: ExprId) -> Result<Expr, CheckError> {
        let len = index(self.lists.len())?.checked_sub(start).ok_or(CheckError::Limit(Limit::Table))?;
        Ok(Expr::Block { stmts: List { start, len }, tail: Some(tail), scope: ScopeId(0) })
    }

    fn block(&mut self, start: u32, tail: ExprId, at: Range) -> Result<ExprId, CheckError> {
        self.expr(self.block_expr(start, tail)?, at)
    }

    fn pointer(
        &mut self, world: &mut BootstrapWorld<'_, '_>, types: &mut PortableTys<'_>,
        ty: PTy, bound: EffectSet, at: Range,
    ) -> Result<PatId, CheckError> {
        let PNode::FnPtr(args, header) = types.view().node(ty)? else {
            return Err(CheckError::Malformed(Malformed::HoleInAnswer));
        };
        // The generic signature belongs to the world. Its actual inputs and
        // output are local to this body, including any owner parameters.
        let count = args.len.checked_sub(1).ok_or(CheckError::Malformed(Malformed::HoleInAnswer))?;
        let output = world.tys.intern(PNode::Param(count))?;
        let mut item = || {
            let mut key = self.items.last().copied().unwrap_or(ItemKey(u128::MAX));
            while world.fn_sigs.contains_key(&key) || world.items.contains_key(&key) {
                key.0 = key.0.checked_sub(1).ok_or(CheckError::Limit(Limit::Table))?;
            }
            let mut sig = LoweredFnSig::value(output, None, false, world.alloc);
            sig.effects = EffectRow::concrete(bound);
            sig.header = header;
            sig.c_variadic = header.c_variadic.then_some(count);
            sig.own_count = args.len;
            sig.declared_count = args.len;
            for i in 0..count {
                sig.inputs.push(world.tys.intern(PNode::Param(i))?);
            }
            let def = types.intern(PNode::FnDef(key, args))?;
            self.items.push(key);
            world.fn_sigs.insert(key, sig);
            let pat = self.bind(Some(def), None, at)?;
            self.expr(Expr::Local(pat), at)
        };
        let then = item()?;
        let other = item()?;
        let cond = self.expr(Expr::Lit(Lit::Bool(true)), at)?;
        let init = self.expr(Expr::If { cond, then, else_: Some(other) }, at)?;
        let ptr = self.bind(None, Some(init), at)?;
        self.witnesses.push(ptr);
        Ok(ptr)
    }

    // Coerce the value to its marked target first. For device pointers only
    // the structural type can cross the unmarked outer call/return boundary.
    fn coerce(
        &mut self, world: &mut BootstrapWorld<'_, '_>, types: &mut PortableTys<'_>,
        rhs: ExprId, ty: PTy, bound: EffectSet,
    ) -> Result<ExprId, CheckError> {
        let at = *self.ranges.get(rhs.ix()).ok_or(CheckError::Malformed(Malformed::Expr(rhs)))?;
        let start = index(self.lists.len())?;
        let ptr = self.pointer(world, types, ty, bound, at)?;
        let lhs = self.expr(Expr::Local(ptr), at)?;
        let assign = self.expr(Expr::Assign { lhs, rhs }, at)?;
        self.stmt(Stmt::Expr { expr: assign, semi: true })?;
        let result = if bound.is_subset_of(EffectSet::HOST_ALL) {
            ptr
        } else {
            self.bind(Some(ty), None, at)?
        };
        let tail = self.expr(Expr::Local(result), at)?;
        self.block(start, tail, at)
    }
}

pub(super) fn check<'n>(
    world: &mut BootstrapWorld<'_, 'n>, body: &BodyView<'_>, base: &PortableTys<'_>,
    checked: &mut Checked<'_>, specs: &[CallArgSpec], report: Option<&CheckExtrasReport>,
    phase: Option<Phase>, scratch: Alloc<'_>,
) -> Result<(), BootstrapError<'n>> {
    let Some(phase) = phase else { return Ok(()) };
    if checked.diags.iter().any(|d| d.code != DiagCode::EffectRowViolation) {
        return Ok(());
    }
    let bounds = |key: &ItemKey| world.fn_sigs.get(key)
        .is_some_and(|s| !s.fn_ptr_effects.is_empty() || s.output_pointer_bound.is_some());
    // Indirect calls have no callee key. Reject the committed conversion,
    // including coercions reached through a local binding or a branch join.
    for (&id, &kind) in checked.adjusts.column::<0>().iter().zip(checked.adjusts.column::<1>()) {
        if kind != blaze_typeck::AdjustKind::ReifyFnPointer { continue; }
        let source = checked.expr_ty.get(id.ix()).and_then(|&ty| checked.types.view().get(ty)).copied()
            .ok_or_else(|| BootstrapError::Typeck(fmt_msg(
                format_args!("missing reification source at {id:?} in {:?}", body.owner), world.alloc,
            )))?;
        let PNode::FnDef(key, _) = source else {
            return Err(BootstrapError::Typeck(fmt_msg(
                format_args!("unknown reification source {source:?} at {id:?} in {:?}", body.owner), world.alloc,
            )));
        };
        if bounds(&key) {
            return Err(BootstrapError::Typeck(fmt_msg(
                format_args!("cannot erase callback bounds of {key:?} at {id:?} in {:?}", body.owner), world.alloc,
            )));
        }
    }
    // A constant or static read carries its initializer's contract without a call edge.
    let mut results = Buffer::new_in(scratch);
    for (&id, &def) in checked.expr_defs.column::<0>().iter().zip(checked.expr_defs.column::<1>()) {
        if let Def::Const(key) | Def::Static(key, _) = def {
            if let Some(bound) = world.fn_sigs.get(&key).and_then(|sig| sig.output_pointer_bound) {
                results.push((id, bound));
            }
        }
    }
    if results.is_empty() && phase != Phase::NeedsExact && !bounds(&body.owner)
        && !checked.callees.column::<1>().iter().any(bounds)
    {
        return Ok(());
    }
    let mut p = Projection {
        exprs: Buffer::from_slice_in(body.exprs, scratch),
        ranges: Buffer::from_slice_in(body.expr_ranges, scratch),
        args: Buffer::from_slice_in(body.expr_lists, scratch),
        formals: Buffer::from_slice_in(body.params, scratch),
        pats: Buffer::from_slice_in(body.pats, scratch),
        pat_ranges: Buffer::from_slice_in(body.pat_ranges, scratch),
        stmts: Buffer::from_slice_in(body.stmts, scratch),
        lists: Buffer::from_slice_in(body.stmt_lists, scratch),
        items: Buffer::new_in(scratch),
        witnesses: Buffer::new_in(scratch),
    };
    let result = (|| {
        let mut types = PortableTys::over(base, scratch)?;
        let prefix = index(p.lists.len())?;
        let mut params = Buffer::new_in(scratch);
        if let Some(owner) = world.fn_sigs.get(&body.owner) {
            params.extend_from_slice(&owner.fn_ptr_effects);
        }
        for &(slot, bound) in params.iter() {
            let formal = p.formals.get(crate::index(slot)).ok_or(CheckError::Malformed(
                Malformed::List { column: "callback parameters", start: slot, len: 1 },
            ))?;
            let pat = *formal;
            let bad = CheckError::Malformed(Malformed::Pat(pat));
            let Pat::Bind { ann, name, .. } = *body.pats.get(pat.ix()).ok_or(bad)? else { continue };
            let at = *body.pat_ranges.get(pat.ix()).ok_or(bad)?;
            let ty = *checked.pat_ty.get(pat.ix()).ok_or(bad)?;
            let ty = types.copy_from(checked.types.view(), ty, None)?;
            let ptr = p.pointer(world, &mut types, ty, bound, at)?;
            // Keep a formal for signature and capability lookup. Let typeck
            // destructure the marked value under the original binding IDs,
            // including any @ subpatterns and ref binding modes.
            *p.formals.get_mut(crate::index(slot)).ok_or(bad)? = PatId(index(p.pats.len())?);
            p.pats.push(Pat::Bind { ann, name, sub: None, ty: None });
            p.pat_ranges.push(at);
            let init = p.expr(Expr::Local(ptr), at)?;
            p.stmt(Stmt::Let { pat, ty: None, init: Some(init), else_: None })?;
        }
        let mut targets = Buffer::new_in(scratch);
        for (&call, key) in checked.callees.column::<0>().iter().zip(checked.callees.column::<1>()) {
            let Some(sig) = world.fn_sigs.get(key) else { continue };
            let Some(expr) = body.exprs.get(call.ix()) else {
                return Err(CheckError::Malformed(Malformed::Expr(call)));
            };
            let (Expr::Call { args, .. } | Expr::MethodCall { args, .. }) = *expr else { continue };
            if let Some(bound) = sig.output_pointer_bound {
                // Calling an async function produces its future.
                let output = *checked.expr_ty.get(call.ix()).ok_or(CheckError::Malformed(Malformed::Expr(call)))?;
                if matches!(checked.types.view().node(output)?, PNode::FnPtr(..)) {
                    results.push((call, bound));
                }
            }
            let receiver = matches!(expr, Expr::MethodCall { .. });
            for &(slot, bound) in sig.fn_ptr_effects.iter() {
                let source = argument(sig, checked, report, call, receiver, args, slot)
                    .ok_or(CheckError::Malformed(Malformed::Expr(call)))?;
                targets.push((source, bound));
            }
        }
        let bad = CheckError::Malformed(Malformed::Expr(body.root));
        for &(source, bound) in targets.iter() {
            if let Source::Binding(pat) = source {
                let at = *body.pat_ranges.get(pat.ix()).ok_or(bad)?;
                let ty = *checked.local_ty.get(pat.ix()).ok_or(bad)?;
                let ty = types.copy_from(checked.types.view(), ty, None)?;
                let ptr = p.pointer(world, &mut types, ty, bound, at)?;
                let lhs = p.expr(Expr::Local(ptr), at)?;
                let rhs = p.expr(Expr::Local(pat), at)?;
                let expr = p.expr(Expr::Assign { lhs, rhs }, at)?;
                p.stmt(Stmt::Expr { expr, semi: true })?;
            }
        }
        // Keep an async fn's root future intact. Its inner block is the
        // return site for the written output, just as in typeck::start_body.
        let async_root = if let (Some(_), Some(Expr::AsyncBlock { body: inner, capture })) =
            (body.coroutine, body.exprs.get(body.root.ix()))
        {
            Some((*inner, *capture))
        } else {
            None
        };
        let site = async_root.map_or(body.root, |(inner, _)| inner);
        let mut root = if p.items.is_empty() { site } else {
            p.block(prefix, site, *body.expr_ranges.get(site.ix()).ok_or(bad)?)?
        };
        if let Some(owner) = world.fn_sigs.get(&body.owner) {
            if let Some(bound) = owner.output_pointer_bound {
                let ty = match body.coroutine {
                    Some(blaze_typeck::CoroutineKind::Async { output }) => output,
                    None => types.copy_from(world.tys.view(), owner.output, None)?,
                };
                for &(id, value) in owner_returns(body, site, scratch)?.iter() {
                    let value = p.coerce(world, &mut types, value, ty, bound)?;
                    *p.exprs.get_mut(id.ix()).ok_or(bad)? = Expr::Return { value: Some(value) };
                }
                root = p.coerce(world, &mut types, root, ty, bound)?;
            }
        }
        if let Some((_, capture)) = async_root {
            *p.exprs.get_mut(body.root.ix()).ok_or(bad)? = Expr::AsyncBlock { body: root, capture };
            root = body.root;
        }
        // Preserve the original call or read and its inferred substitutions,
        // then expose the promised row to consumers of its result.
        for &(id, bound) in results.iter() {
            let original = *p.exprs.get(id.ix()).ok_or(bad)?;
            let at = *p.ranges.get(id.ix()).ok_or(bad)?;
            let output = *checked.expr_ty.get(id.ix()).ok_or(bad)?;
            let ty = types.copy_from(checked.types.view(), output, None)?;
            let start = index(p.lists.len())?;
            let inner = p.expr(original, at)?;
            p.bind(Some(ty), Some(inner), at)?;
            let ptr = p.pointer(world, &mut types, ty, bound, at)?;
            let tail = p.expr(Expr::Local(ptr), at)?;
            let block = p.block_expr(start, tail)?;
            *p.exprs.get_mut(id.ix()).ok_or(bad)? = block;
        }
        let mut replacements = Buffer::new_in(scratch);
        if !specs.is_empty() {
            replacements.resize(body.exprs.len(), None);
        }
        for &(source, bound) in targets.iter() {
            let Source::Value(i) = source else { continue };
            let rhs = *body.expr_lists.get(i).ok_or(bad)?;
            let ty = super::arguments::adjusted_type(checked, rhs).map_err(|_| bad)?;
            let ty = types.copy_from(checked.types.view(), ty, None)?;
            let block = p.coerce(world, &mut types, rhs, ty, bound)?;
            *p.args.get_mut(i).ok_or(bad)? = block;
            if !specs.is_empty() {
                *replacements.get_mut(rhs.ix()).ok_or(bad)? = Some(block);
            }
        }
        let mut labels = Buffer::from_slice_in(specs, scratch);
        for spec in labels.iter_mut() {
            if let Some(block) = *replacements.get(spec.expr.ix()).ok_or(bad)? {
                spec.expr = block;
            }
        }
        let view = BodyView {
            root, exprs: &p.exprs, expr_ranges: &p.ranges, expr_lists: &p.args,
            pats: &p.pats, pat_ranges: &p.pat_ranges, stmts: &p.stmts, stmt_lists: &p.lists,
            params: &p.formals, types: types.view(), ..*body
        };
        let mut infer = InferCtx::analysis_in(scratch);
        let extras = CheckExtras { named_specs: Some(&labels), ..CheckExtras::default() };
        let (outcome, extra) = blaze_typeck::check_with_extras(
            &view, world, &mut infer, &Needs::new_in(scratch), extras, scratch,
        )?;
        extra.drop_with(scratch);
        Ok(outcome)
    })();
    for key in p.items.iter() {
        world.fn_sigs.remove(key);
    }
    let outcome = result.map_err(|why| BootstrapError::Typeck(fmt_msg(
        format_args!("instantiating callback contracts in {:?}: {why:?}", body.owner), world.alloc,
    )))?;
    let Outcome::Done(proof) = outcome else {
        return Err(BootstrapError::Typeck(fmt_msg(
            format_args!("missing facts for callback contracts in {:?}", body.owner), world.alloc,
        )));
    };
    if let Some(first) = proof.diags.first() {
        return Err(BootstrapError::Typeck(fmt_msg(
            format_args!("first {:?} at {}..{} in {:?} checking callback contracts",
                first.code, first.at.start, first.at.end, body.owner), world.alloc,
        )));
    }
    legacy_destinations(world, body, &p, &proof, scratch)?;
    // Only provisional unmarked-pointer row diagnostics can reach this point.
    checked.diags.clear();
    Ok(())
}

// Lowering refuses nested pointer bounds. Only replay witnesses introduce
// them here. Check escapes even when the closure lives entirely in a callee.
fn legacy_destinations<'n>(
    world: &BootstrapWorld<'_, 'n>, body: &BodyView<'_>, replay: &Projection<'_>,
    proof: &Checked<'_>, scratch: Alloc<'_>,
) -> Result<(), BootstrapError<'n>> {
    if replay.witnesses.is_empty()
        || body.blaze_edition.is_some_and(blaze_typeck::BlazeEdition::is_blaze_safe_by_default)
    {
        return Ok(());
    }
    let violation = legacy_flow(world, replay, body, proof, scratch).map_err(|why| BootstrapError::Typeck(fmt_msg(
        format_args!("checking legacy callback destinations in {:?}: {why:?}", body.owner), world.alloc,
    )))?;
    if let Some(reason) = violation {
        return Err(BootstrapError::Typeck(fmt_msg(
            format_args!("{reason} while checking callback contracts in {:?}", body.owner), world.alloc,
        )));
    }
    Ok(())
}

// A closure conversion and a witness reaching the same slot violate the
// contract in either order. Copies are directional: passing x to a bounded
// parameter never bounds x. Only aliases share writes.
#[derive(Clone, Copy, PartialEq)]
enum Fact {
    Bounded,
    Closure,
    External,
    Address(usize),
    Field(Option<Name>, usize),
}

struct Value<'a> {
    facts: Buffer<'a, Fact>,
    outputs: Buffer<'a, usize>,
    load: Option<usize>,
    depth: usize,
}

struct Flow<'a> {
    scratch: Alloc<'a>,
    exprs: usize,
    pats: usize,
    values: Buffer<'a, Value<'a>>,
    edges: Buffer<'a, (usize, usize)>,
    pending: Buffer<'a, (usize, Fact)>,
    escapes: Buffer<'a, usize>,
}

impl Flow<'_> {
    fn binding(&self, pat: PatId) -> Result<usize, CheckError> {
        self.exprs.checked_add(pat.ix()).filter(|_| pat.ix() < self.pats)
            .ok_or(CheckError::Malformed(Malformed::Pat(pat)))
    }

    fn node(&mut self, depth: usize) -> Result<usize, CheckError> {
        if depth > self.exprs.saturating_add(self.pats) {
            return Err(CheckError::Limit(Limit::Steps));
        }
        let id = self.values.len();
        self.values.push(Value {
            facts: Buffer::new_in(self.scratch), outputs: Buffer::new_in(self.scratch),
            load: None, depth,
        });
        Ok(id)
    }

    fn copy(&mut self, from: usize, to: usize) {
        self.edges.push((from, to));
    }

    fn alias(&mut self, a: usize, b: usize) {
        self.copy(a, b);
        self.copy(b, a);
    }

    fn borrow(&mut self, place: usize, dest: usize) {
        self.pending.push((dest, Fact::Address(place)));
    }

    fn escape_borrow(&mut self, place: usize) -> Result<(), CheckError> {
        let reference = self.node(0)?;
        self.borrow(place, reference);
        self.escapes.push(reference);
        Ok(())
    }

    // Register dereferences before resolving addresses. Reborrowing the
    // resulting place then works exactly like borrowing a local.
    fn deref(&mut self, ptr: usize) -> Result<usize, CheckError> {
        let bad = CheckError::Malformed(Malformed::HoleInAnswer);
        if let Some(place) = self.values.get(ptr).ok_or(bad)?.load {
            return Ok(place);
        }
        let place = self.node(0)?;
        self.values.get_mut(ptr).ok_or(bad)?.load = Some(place);
        Ok(place)
    }

    fn peel_refs(&mut self, mut base: usize, mut ty: PTy, proof: &Checked<'_>) -> Result<(usize, PTy), CheckError> {
        while let PNode::Ref(_, inner) = proof.types.view().node(ty)? {
            if inner >= ty { return Err(CheckError::Malformed(Malformed::HoleInAnswer)); }
            base = self.deref(base)?;
            ty = inner;
        }
        Ok((base, ty))
    }

    fn peel(&mut self, base: usize, ty: PTy, proof: &Checked<'_>) -> Result<usize, CheckError> {
        let (place, ty) = self.peel_refs(base, ty, proof)?;
        // Slice patterns bind every element through slot zero, including suffixes after a rest.
        if matches!(proof.types.view().node(ty)?, PNode::Array(..) | PNode::Slice(_)) {
            self.slot(place, None)?;
        }
        Ok(place)
    }

    // Materialize only fields actually constructed or observed. A copied
    // aggregate gets distinct slots, while copied references retain addresses.
    fn field(&mut self, base: usize, name: Name) -> Result<usize, CheckError> {
        self.slot(base, Some(name))
    }

    fn slot(&mut self, base: usize, name: Option<Name>) -> Result<usize, CheckError> {
        let bad = CheckError::Malformed(Malformed::HoleInAnswer);
        let value = self.values.get(base).ok_or(bad)?;
        let mut shared = None;
        for &fact in value.facts.iter() {
            if let Fact::Field(key, child) = fact {
                if key == name { return Ok(child); }
                if key.is_none() { shared = Some(child); }
            }
        }
        let depth = value.depth.checked_add(1).ok_or(CheckError::Limit(Limit::Steps))?;
        let child = self.node(depth)?;
        if let Some(other) = shared {
            self.alias(child, other);
        }
        let value = self.values.get_mut(base).ok_or(bad)?;
        // An unknown index aliases every element, including ones discovered by later copies.
        if name.is_none() {
            for &fact in value.facts.iter() {
                if let Fact::Field(_, other) = fact {
                    self.edges.push((child, other));
                    self.edges.push((other, child));
                }
            }
        }
        let fact = Fact::Field(name, child);
        value.facts.push(fact);
        self.pending.extend(value.outputs.iter().map(|&to| (to, fact)));
        if value.facts.contains(&Fact::External) {
            self.pending.push((child, Fact::External));
        }
        Ok(child)
    }

    fn resolve(&mut self) -> Result<Option<&'static str>, CheckError> {
        let bad = CheckError::Malformed(Malformed::HoleInAnswer);
        loop {
            // Late edges must receive facts discovered before installation.
            while let Some((from, to)) = self.edges.pop() {
                let value = self.values.get_mut(from).ok_or(bad)?;
                if !value.outputs.contains(&to) {
                    value.outputs.push(to);
                    self.pending.extend(value.facts.iter().map(|&fact| (to, fact)));
                }
            }
            let Some((id, fact)) = self.pending.pop() else { break };
            if let Fact::Field(name, source) = fact {
                let slot = self.slot(id, name)?;
                self.copy(source, slot);
                continue;
            }
            let value = self.values.get_mut(id).ok_or(bad)?;
            if value.facts.contains(&fact) { continue; }
            value.facts.push(fact);
            self.pending.extend(value.outputs.iter().map(|&to| (to, fact)));
            if value.facts.contains(&Fact::Bounded) && value.facts.contains(&Fact::Closure) {
                return Ok(Some("cannot verify legacy closure conversion"));
            }
            // External pointers carry no bounds. A reference written through
            // one can still escape into storage outside the graph.
            if fact == Fact::External {
                for &part in value.facts.iter() {
                    if let Fact::Field(_, child) = part {
                        self.pending.push((child, fact));
                    }
                }
                if let Some(load) = value.load {
                    self.escapes.push(load);
                    self.pending.push((load, fact));
                }
            }
            if let (Fact::Address(place), Some(load)) = (fact, value.load) {
                self.alias(place, load);
            }
        }

        // Crossing an address on the way to a bounded slot gives the
        // receiver access to storage. By-value callbacks remain legal.
        let mut seen = Buffer::from_elem_in([false; 2], self.values.len(), self.scratch);
        let mut work = Buffer::new_in(self.scratch);
        work.extend(self.escapes.iter().map(|&id| (id, false)));
        while let Some((id, borrowed)) = work.pop() {
            let visited = seen.get_mut(id).and_then(|row| row.get_mut(usize::from(borrowed))).ok_or(bad)?;
            if *visited { continue; }
            *visited = true;
            for &fact in self.values.get(id).ok_or(bad)?.facts.iter() {
                match fact {
                    Fact::Address(place) => work.push((place, true)),
                    Fact::Field(_, child) => work.push((child, borrowed)),
                    Fact::Bounded if borrowed => return Ok(Some("bounded callback reference escapes")),
                    Fact::Bounded | Fact::Closure | Fact::External => {}
                }
            }
        }
        Ok(None)
    }
}

fn legacy_flow(
    world: &BootstrapWorld<'_, '_>, p: &Projection<'_>, body: &BodyView<'_>,
    proof: &Checked<'_>, scratch: Alloc<'_>,
) -> Result<Option<&'static str>, CheckError> {
    let mut flow = Flow {
        scratch, exprs: p.exprs.len(), pats: p.pats.len(),
        values: Buffer::new_in(scratch), edges: Buffer::new_in(scratch),
        pending: Buffer::new_in(scratch), escapes: Buffer::new_in(scratch),
    };
    let count = flow.exprs.checked_add(flow.pats).ok_or(CheckError::Limit(Limit::Table))?;
    flow.values.reserve(count);
    for _ in 0..count {
        flow.node(0)?;
    }
    let ty = |id: ExprId| proof.expr_ty.get(id.ix()).copied().ok_or(CheckError::Malformed(Malformed::Expr(id)));
    let bind = |flow: &mut Flow<'_>, pat: PatId, init: ExprId| {
        flow.bind(world, body, proof, &p.pats, pat, init.ix(), ty(init)?)
    };
    for &pat in p.witnesses.iter() {
        let dest = flow.binding(pat)?;
        flow.pending.push((dest, Fact::Bounded));
    }
    let parameter = |flow: &mut Flow<'_>, pat: PatId| -> Result<(), CheckError> {
        let ty = *proof.pat_ty.get(pat.ix()).ok_or(CheckError::Malformed(Malformed::Pat(pat)))?;
        let source = flow.node(0)?;
        // Give repeated accesses through the same incoming reference a
        // shared, initially unbounded place, including after a local copy.
        if let PNode::Ref(..) | PNode::Ptr(..) | PNode::OutRef(_) = proof.types.view().node(ty)? {
            let place = flow.node(0)?;
            flow.borrow(place, source);
            flow.escapes.push(place);
            flow.pending.push((place, Fact::External));
        } else {
            flow.pending.push((source, Fact::External));
        }
        flow.bind(world, body, proof, &p.pats, pat, source, ty)
    };
    for &pat in p.formals.iter() {
        // Replay already binds these parameters from the witness lets.
        if pat.ix() < body.pats.len() {
            parameter(&mut flow, pat)?;
        }
    }
    for &stmt in p.stmts.iter() {
        if let Stmt::Let { pat, init: Some(init), .. } = stmt {
            bind(&mut flow, pat, init)?;
        }
    }
    let mut constructors = Buffer::from_elem_in(false, flow.exprs, scratch);
    for (&id, &def) in proof.expr_defs.column::<0>().iter().zip(proof.expr_defs.column::<1>()) {
        if let Def::Ctor { .. } = def {
            *constructors.get_mut(id.ix()).ok_or(CheckError::Malformed(Malformed::Expr(id)))? = true;
        }
    }
    let mut auto_borrow = Buffer::from_elem_in(false, flow.exprs, scratch);
    for (&id, &kind) in proof.adjusts.column::<0>().iter().zip(proof.adjusts.column::<1>()) {
        if kind == blaze_typeck::AdjustKind::ClosureFnPointer {
            flow.pending.push((id.ix(), Fact::Closure));
        } else if let blaze_typeck::AdjustKind::Borrow { mutbl: blaze_typeck::Mutbl::Mut, .. } = kind {
            *auto_borrow.get_mut(id.ix()).ok_or(CheckError::Malformed(Malformed::Expr(id)))? = true;
        }
    }
    // A closure can carry a pointer out even without an explicit argument.
    for (i, &id) in proof.captures.column::<0>().iter().enumerate() {
        let bad = CheckError::Malformed(Malformed::Expr(id));
        let pat = *proof.captures.column::<1>().get(i).ok_or(bad)?;
        let binding = flow.binding(pat)?;
        let slot = flow.field(id.ix(), Name::of_index(index(i)?))?;
        match *proof.captures.column::<2>().get(i).ok_or(bad)? {
            blaze_typeck::CaptureKind::ByValue => flow.copy(binding, slot),
            blaze_typeck::CaptureKind::ByRef | blaze_typeck::CaptureKind::ByMutRef => flow.borrow(binding, slot),
        }
    }
    flow.escapes.push(body.root.ix());
    for (id, &expr) in p.exprs.iter().enumerate() {
        let bad = CheckError::Malformed(Malformed::Expr(ExprId(index(id)?)));
        if let Expr::Local(pat) = expr {
            flow.alias(flow.binding(pat)?, id);
        } else if let Expr::Paren(inner) = expr {
            flow.alias(inner.ix(), id);
        } else if let Expr::Cast { operand: inner, .. }
            | Expr::Block { tail: Some(inner), .. } | Expr::ConstBlock { tail: Some(inner), .. } = expr
        {
            flow.copy(inner.ix(), id);
        } else if let Expr::If { then, else_, .. } = expr {
            flow.copy(then.ix(), id);
            if let Some(other) = else_ {
                flow.copy(other.ix(), id);
            }
        } else if let Expr::Match { scrutinee, arms } = expr {
            for arm in body.arms.get(arms.range()).ok_or(bad)? {
                bind(&mut flow, arm.pat, scrutinee)?;
                flow.copy(arm.body.ix(), id);
            }
        } else if let Expr::Break { target, value: Some(value) } = expr {
            // The target names the loop or labelled block, never its body.
            flow.copy(value.ix(), target.ix());
        } else if let Expr::Let { pat, init } = expr {
            bind(&mut flow, pat, init)?;
        } else if let Expr::Assign { lhs, rhs } = expr {
            // Flow-insensitive assignments retain every possible pointee for soundness.
            flow.copy(rhs.ix(), lhs.ix());
        } else if let Expr::Ref { operand, .. } | Expr::RawRef { operand, .. } | Expr::OutRef { operand } = expr {
            flow.borrow(operand.ix(), id);
        } else if let Expr::Unary { op: UnOp::Deref, operand } = expr {
            let place = flow.deref(operand.ix())?;
            flow.alias(place, id);
        } else if let Expr::Field { base, .. } | Expr::TupleField { base, .. } | Expr::Index { base, .. } = expr {
            let name = if let Expr::Field { name, .. } = expr {
                Some(name)
            } else if let Expr::TupleField { index, .. } = expr {
                Some(Name::of_index(index))
            } else if let Expr::Index { index: mut key, .. } = expr {
                let mut remaining = p.exprs.len();
                while let Expr::Paren(inner) = *p.exprs.get(key.ix()).ok_or(bad)? {
                    remaining = remaining.checked_sub(1).ok_or(CheckError::Limit(Limit::Steps))?;
                    key = inner;
                }
                // ZIR lowering records every integer literal in this sorted column.
                let row = body.call_arg_ints.partition_point(|&(e, _)| e < key);
                if let Some(&(_, value)) = body.call_arg_ints.get(row).filter(|&&(e, _)| e == key) {
                    Some(Name::of_index(u32::try_from(value).map_err(|_| CheckError::Limit(Limit::Table))?))
                } else {
                    None
                }
            } else {
                return Err(bad);
            };
            let (base, _) = flow.peel_refs(base.ix(), ty(base)?, proof)?;
            let slot = flow.slot(base, name)?;
            flow.alias(slot, id);
        } else if let Expr::Repeat { elem, .. } = expr {
            let slot = flow.slot(id, None)?;
            flow.copy(elem.ix(), slot);
        } else if let Expr::Struct { fields, base, .. } | Expr::Record { fields, base } = expr {
            if let Some(base) = base.expr() {
                // FRU indices name unwritten fields in the base declaration or schema.
                let inherited = proof.fru_fields_of(ExprId(index(id)?)).0;
                let types = proof.types.view();
                let shape = types.node(ty(base)?)?;
                let mut inherit = |name: Name| -> Result<(), CheckError> {
                    let source = flow.field(base.ix(), name)?;
                    let dest = flow.field(id, name)?;
                    flow.copy(source, dest);
                    Ok(())
                };
                if let PNode::Adt(key, _) = shape {
                    let def = world.adt_view(key).ok_or(bad)?;
                    let variant = def.variants.first().ok_or(bad)?;
                    let declared = def.fields.get(variant.fields.range()).ok_or(bad)?;
                    for &i in inherited {
                        inherit(declared.get(crate::index(i)).ok_or(bad)?.name)?;
                    }
                } else if let PNode::Record(schema, _) = shape {
                    let names = types.record_names(schema).ok_or(bad)?;
                    for &i in inherited {
                        inherit(*names.get(crate::index(i)).ok_or(bad)?)?;
                    }
                } else {
                    return Err(bad);
                }
            }
            for field in body.field_inits.get(fields.range()).ok_or(bad)? {
                let slot = flow.field(id, field.name)?;
                flow.copy(field.expr.ix(), slot);
            }
        } else if let Expr::Tuple { elems } | Expr::Array { elems }
            | Expr::Call { args: elems, .. } | Expr::MethodCall { args: elems, .. } = expr
        {
            let aggregate = if let Expr::Call { callee, .. } = expr {
                *constructors.get(callee.ix()).ok_or(bad)?
            } else if let Expr::MethodCall { receiver, .. } = expr {
                if *auto_borrow.get(receiver.ix()).ok_or(bad)? {
                    flow.escape_borrow(receiver.ix())?;
                } else {
                    flow.escapes.push(receiver.ix());
                }
                false
            } else {
                true
            };
            for (i, arg) in p.args.get(elems.range()).ok_or(bad)?.iter().enumerate() {
                if aggregate {
                    let slot = flow.field(id, Name::of_index(index(i)?))?;
                    flow.copy(arg.ix(), slot);
                } else {
                    flow.escapes.push(arg.ix());
                }
            }
            if !aggregate {
                for arg in proof.call_using_args_of(ExprId(index(id)?)) {
                    if matches!(arg.pass, UsingPassMode::CanonicalDefault { .. }) { continue; }
                    let binding = flow.binding(arg.binding)?;
                    if matches!(arg.pass, UsingPassMode::Borrow { .. }
                        | UsingPassMode::Convert { reborrow: false, .. }
                        | UsingPassMode::Unsize { reborrow: false })
                    {
                        flow.escape_borrow(binding)?;
                    } else {
                        flow.escapes.push(binding);
                    }
                }
                flow.pending.push((id, Fact::External));
            }
        } else if let Expr::Path(_) = expr {
            flow.pending.push((id, Fact::External));
            flow.escapes.push(id);
        } else if let Expr::Return { value: Some(value) } | Expr::Become { value } = expr {
            flow.escapes.push(value.ix());
        } else if let Expr::Closure { params, body: inner, .. } = expr {
            flow.escapes.push(inner.ix());
            for &pat in body.pat_lists.get(params.range()).ok_or(bad)? {
                parameter(&mut flow, pat)?;
            }
        } else if let Expr::AsyncBlock { body: inner, .. } = expr {
            flow.escapes.push(inner.ix());
        }
    }
    flow.resolve()
}

/// Walk live evaluation edges only. Nested bodies own their return sites,
/// and macro expansion can give unrelated expressions the same source span.
fn owner_returns<'a>(
    body: &BodyView<'_>, site: ExprId, scratch: Alloc<'a>,
) -> Result<Buffer<'a, (ExprId, ExprId)>, CheckError> {
    let mut returns = Buffer::new_in(scratch);
    let mut seen = Buffer::from_elem_in(false, body.exprs.len(), scratch);
    let mut work = Buffer::from_slice_in(&[site], scratch);
    while let Some(id) = work.pop() {
        let bad = CheckError::Malformed(Malformed::Expr(id));
        let visited = seen.get_mut(id.ix()).ok_or(bad)?;
        if *visited { continue; }
        *visited = true;
        match *body.exprs.get(id.ix()).ok_or(bad)? {
            Expr::Return { value: Some(value) } | Expr::Become { value } => {
                returns.push((id, value));
                work.push(value);
            }
            Expr::Closure { .. } | Expr::AsyncBlock { .. } | Expr::ConstBlock { .. }
            | Expr::Missing | Expr::Lit(_) | Expr::Local(_) | Expr::Path(_) | Expr::Continue { .. }
            | Expr::Underscore | Expr::OffsetOf { .. } | Expr::Return { value: None } => {}
            Expr::Paren(x) | Expr::Await(x) | Expr::Do(x) | Expr::Defer(x) | Expr::Loop { body: x }
            | Expr::Field { base: x, .. } | Expr::TupleField { base: x, .. } | Expr::Unary { operand: x, .. }
            | Expr::Ref { operand: x, .. } | Expr::RawRef { operand: x, .. } | Expr::OutRef { operand: x }
            | Expr::Cast { operand: x, .. } | Expr::Let { init: x, .. } | Expr::Repeat { elem: x, .. } => work.push(x),
            Expr::Block { stmts, tail, .. } => {
                work.extend(tail);
                for &s in body.stmt_lists.get(stmts.range()).ok_or(bad)? {
                    match *body.stmts.get(s.ix()).ok_or(CheckError::Malformed(Malformed::Stmt(s)))? {
                        Stmt::Let { init, else_, .. } => work.extend(init.into_iter().chain(else_)),
                        Stmt::Expr { expr, .. } => work.push(expr),
                        Stmt::Item => {}
                    }
                }
            }
            Expr::If { cond, then, else_ } => work.extend([cond, then].into_iter().chain(else_)),
            Expr::Match { scrutinee, arms } => {
                work.push(scrutinee);
                for arm in body.arms.get(arms.range()).ok_or(bad)? {
                    work.extend(arm.guard);
                    work.push(arm.body);
                }
            }
            Expr::Break { value, .. } => work.extend(value),
            Expr::Call { callee, args } | Expr::MethodCall { receiver: callee, args, .. } => {
                work.push(callee);
                work.extend_from_slice(body.expr_lists.get(args.range()).ok_or(bad)?);
            }
            Expr::Binary { lhs, rhs, .. } | Expr::Assign { lhs, rhs } | Expr::AssignOp { lhs, rhs, .. }
            | Expr::Index { base: lhs, index: rhs } => work.extend_from_slice(&[lhs, rhs]),
            Expr::Tuple { elems } | Expr::Array { elems } | Expr::FormatArgs { args: elems, .. } => {
                work.extend_from_slice(body.expr_lists.get(elems.range()).ok_or(bad)?);
            }
            Expr::Asm { operands, .. } => {
                for op in body.asm_operands.get(operands.range()).ok_or(bad)? {
                    work.push(op.expr);
                    work.extend(op.out_expr);
                }
            }
            Expr::Struct { fields, base, .. } | Expr::Record { fields, base } => {
                work.extend(base.expr());
                for field in body.field_inits.get(fields.range()).ok_or(bad)? {
                    work.push(field.expr);
                }
            }
        }
    }
    Ok(returns)
}
