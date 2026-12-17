//! Rebuild sparse rows from their runtime owners. A placeholder has a type, but none
//! of the operations, adjustments or place information of the erased block.

use blaze_own::{Alloc, Soa, Vec};

use super::Remap;
use crate::body::{BodyView, Expr};
use crate::columns::{Checked, SigFrom, SupertraitOrigin, UsingPassMode};
use crate::coroutine_id::CLOSURE_BASE;
use crate::diag::{Because, Node, UnmetGoal};
use crate::error::{CheckError, Limit, Malformed};
use crate::ids::{ExprId, ItemKey, List, PatId};
use crate::portable::{PNode, PTy, PTys, PortableTys};
use crate::selected::Selected;
use crate::world::{Needs, ReadList};

fn signature(map: &Remap<'_>, mut from: SigFrom) -> Result<SigFrom, CheckError> {
    match &mut from {
        SigFrom::Clause { expr, .. }
        | SigFrom::Supertrait { origin: SupertraitOrigin::Clause { expr, .. }, .. }
        | SigFrom::Supertrait { origin: SupertraitOrigin::Object { expr }, .. } => {
            *expr = map.operation(*expr)?.ok_or(CheckError::Malformed(Malformed::Expr(*expr)))?;
        }
        SigFrom::Supertrait { origin: SupertraitOrigin::Other, .. }
        | SigFrom::Written | SigFrom::Inferred | SigFrom::Object | SigFrom::FnPtr => {}
    }
    Ok(from)
}

/// A body's portable types are a DAG. Import only nodes reached from surviving rows,
/// memoizing across all roots. Local closure and coroutine identities also live inside
/// types (including nested generic arguments and hidden return types).
struct Types<'a, 's> {
    owner: ItemKey,
    exprs: &'s [Option<ExprId>],
    closures: Vec<Option<u32>, Alloc<'a>>,
    blocks: Vec<Option<u32>, Alloc<'a>>,
    src: PTys<'s>,
    dst: PortableTys<'a>,
    mapped: Vec<Option<PTy>, Alloc<'a>>,
    stack: Vec<(PTy, bool), Alloc<'a>>,
    children: Vec<PTy, Alloc<'a>>,
    args: Vec<PTy, Alloc<'a>>,
}

impl Types<'_, '_> {
    fn ty(&mut self, root: PTy) -> Result<PTy, CheckError> {
        self.stack.push((root, false));
        while let Some((at, expanded)) = self.stack.pop() {
            let mut node = self.src.node(at)?;
            if self.mapped.get(at.0 as usize).ok_or(CheckError::Malformed(
                Malformed::UnseenBodyType { node: at.0 },
            ))?.is_none() {
                self.children.clear();
                self.src.children_of(node, &mut self.children)?;
                if !expanded && !self.children.is_empty() {
                    self.stack.push((at, true));
                    for &child in self.children.iter().rev() {
                        if child.0 >= at.0 {
                            return Err(CheckError::Malformed(Malformed::TypeOrder { node: at.0, child: child.0 }));
                        }
                        self.stack.push((child, false));
                    }
                } else {
                    for child in self.children.iter_mut() {
                        *child = self.mapped.get(child.0 as usize).copied().flatten().ok_or(CheckError::Malformed(
                            Malformed::TypeOrder { node: at.0, child: child.0 },
                        ))?;
                    }
                    if let PNode::Record(schema, _) = node {
                        if let Some(names) = self.src.record_names(schema) {
                            self.dst.register_record_schema(schema, names)
                                .map_err(|_| CheckError::Limit(Limit::Table))?;
                        }
                    }
                    if let PNode::Future(ref mut block, ..) = node {
                        *block = self.exprs.get(block.ix()).copied().flatten()
                            .ok_or(CheckError::Malformed(Malformed::Expr(*block)))?;
                    }
                    if let PNode::Closure { owner, ref mut ordinal, .. } = node {
                        if owner == self.owner {
                            *ordinal = self.closures.get(*ordinal as usize).copied().flatten()
                                .ok_or(CheckError::Malformed(Malformed::UnseenBodyType { node: at.0 }))?;
                        }
                    }
                    if let PNode::Coroutine { owner, ref mut ordinal, .. } = node {
                        if owner == self.owner {
                            let new = if *ordinal >= CLOSURE_BASE {
                                self.closures.get((*ordinal - CLOSURE_BASE) as usize).copied().flatten()
                                    .and_then(|n: u32| CLOSURE_BASE.checked_add(n))
                            } else {
                                self.blocks.get(*ordinal as usize).copied().flatten()
                            };
                            *ordinal = new.ok_or(CheckError::Malformed(Malformed::UnseenBodyType { node: at.0 }))?;
                        }
                    }
                    let tag = self.src.record_defaults_tag(at);
                    let ty = self.dst.rebuild(node, &self.children, tag)?;
                    *self.mapped.get_mut(at.0 as usize).ok_or(CheckError::Malformed(
                        Malformed::UnseenBodyType { node: at.0 },
                    ))? = Some(ty);
                }
            }
        }
        self.mapped.get(root.0 as usize).copied().flatten()
            .ok_or(CheckError::Malformed(Malformed::UnseenBodyType { node: root.0 }))
    }

    fn list(&mut self, old: List) -> Result<List, CheckError> {
        self.args.clear();
        let src = self.src;
        for &ty in src.list(old)? {
            let new = self.ty(ty)?;
            self.args.push(new);
        }
        self.dst.intern_list(&self.args)
    }

    fn goal(&mut self, goal: &mut UnmetGoal) -> Result<(), CheckError> {
        match goal {
            UnmetGoal::Trait { args, .. } => *args = self.list(*args)?,
            UnmetGoal::Projection { args, term, .. } => {
                *args = self.list(*args)?;
                *term = self.ty(*term)?;
            }
        }
        Ok(())
    }
}

pub(super) fn compact<'a>(
    body: &BodyView<'_>,
    checked: &Checked<'_>,
    map: &Remap<'_>,
) -> Result<Checked<'a>, CheckError> using alloc: Alloc<'a> {
    let mut types: Types<'a, '_> = Types {
        owner: body.owner,
        exprs: &map.exprs,
        closures: Vec::new_in(alloc),
        blocks: Vec::new_in(alloc),
        src: checked.types.view(),
        dst: PortableTys::new_in(alloc),
        mapped: Vec::from_elem_in(None, checked.types.len(), alloc),
        stack: Vec::new_in(alloc),
        children: Vec::new_in(alloc),
        args: Vec::new_in(alloc),
    };
    let mut closures = 0u32;
    let mut blocks = 0u32;
    let mut suspends = false;
    for (expr, mapped) in body.exprs.iter().zip(map.exprs.iter()) {
        let kept = mapped.is_some();
        if matches!(expr, Expr::Closure { .. }) {
            types.closures.push(kept.then_some(closures));
            closures += u32::from(kept);
        }
        if matches!(expr, Expr::AsyncBlock { .. }) {
            types.blocks.push(kept.then_some(blocks));
            blocks += u32::from(kept);
        }
        suspends |= kept && matches!(expr, Expr::Do(_));
    }
    // Diagnostics and check dependency records stay on VerificationBody. In particular,
    // no read of a verification-only callee becomes a runtime dependency.
    let mut out: Checked<'a> = Checked {
        types: PortableTys::new_in(alloc),
        expr_ty: Vec::new_in(alloc),
        pat_ty: Vec::new_in(alloc),
        local_ty: Vec::new_in(alloc),
        adjusts: Soa::new_in(alloc),
        callees: Soa::new_in(alloc),
        expr_defs: Soa::new_in(alloc),
        const_args: Soa::new_in(alloc),
        pat_const_args: Soa::new_in(alloc),
        pat_defs: Soa::new_in(alloc),
        union_pats: Soa::new_in(alloc),
        fields: Soa::new_in(alloc),
        captures: Soa::new_in(alloc),
        capture_places: Soa::new_in(alloc),
        capture_projs: Soa::new_in(alloc),
        closures: Soa::new_in(alloc),
        diags: Vec::new_in(alloc),
        why: Vec::new_in(alloc),
        reads: ReadList { rows: Soa::new_in(alloc) },
        needs: Needs::new_in(alloc),
        suggests: crate::rules::suggest::Suggests::new_in(alloc),
        hidden: Vec::new_in(alloc),
        promoted: Vec::new_in(alloc),
        stalled: Vec::new_in(alloc),
        coroutine_witnesses: Vec::new_in(alloc),
        awaited: Vec::new_in(alloc),
        selected: Vec::new_in(alloc),
        fru_fields: Soa::new_in(alloc),
        default_fields: Soa::new_in(alloc),
        index_mut: Vec::new_in(alloc),
        bounds_elided: Vec::new_in(alloc),
        call_using_args: Vec::new_in(alloc),
        local_region_owners: Vec::new_in(alloc),
        // These are source-range diagnostics, independent of runtime numbering.
        // Owned publication must not silence lints or unresolved safety checks.
        findings: Vec::from_slice_in(&checked.findings, alloc),
        undecided: Vec::from_slice_in(&checked.undecided, alloc),
        inferred_output: checked.inferred_output.map(|t: PTy| types.ty(t)).transpose()?,
        suspends,
    };
    for (i, expr) in map.exprs.iter().enumerate() {
        if expr.is_some() {
            let old = ExprId(i as u32);
            let ty = if map.units.binary_search(&old).is_ok() {
                types.dst.intern(PNode::Tuple(List::EMPTY))?
            } else {
                types.ty(*checked.expr_ty.get(i).ok_or(CheckError::Malformed(Malformed::Expr(old)))?)?
            };
            out.expr_ty.push(ty);
        }
    }
    for (i, pat) in map.pats.iter().enumerate() {
        if pat.is_some() {
            let old = PatId(i as u32);
            out.pat_ty.push(types.ty(*checked.pat_ty.get(i).ok_or(CheckError::Malformed(Malformed::Pat(old)))?)?);
            out.local_ty.push(types.ty(*checked.local_ty.get(i).ok_or(CheckError::Malformed(Malformed::Pat(old)))?)?);
        }
    }
    for (&old, &kind, &ty) in checked.adjusts.iter() {
        if let Some(e) = map.operation(old)? {
            out.adjusts.push((e, kind, types.ty(ty)?));
        }
    }
    for (&old, &key, &args) in checked.callees.iter() {
        if let Some(e) = map.operation(old)? {
            out.callees.push((e, key, types.list(args)?));
        }
    }
    for (&old, &def) in checked.expr_defs.iter() {
        if let Some(e) = map.operation(old)? {
            out.expr_defs.push((e, def));
        }
    }
    for (&old, &args) in checked.const_args.iter() {
        if let Some(e) = map.operation(old)? {
            out.const_args.push((e, types.list(args)?));
        }
    }
    for (&old, &args) in checked.pat_const_args.iter() {
        if let Some(p) = map.pat(old)? {
            out.pat_const_args.push((p, types.list(args)?));
        }
    }
    for (&old, &def) in checked.pat_defs.iter() {
        if let Some(p) = map.pat(old)? {
            out.pat_defs.push((p, def));
        }
    }
    for (&old, &kind) in checked.union_pats.iter() {
        if let Some(p) = map.pat(old)? {
            out.union_pats.push((p, kind));
        }
    }
    for (&old, &variant, &index) in checked.fields.iter() {
        if let Some(e) = map.operation(old)? {
            out.fields.push((e, variant, index));
        }
    }
    for (&old, &binding, &kind) in checked.captures.iter() {
        if let (Some(e), Some(p)) = (map.operation(old)?, map.pat(binding)?) {
            out.captures.push((e, p, kind));
        }
    }
    for (&old, &binding, &start, &len, &kind, &ty) in checked.capture_places.iter() {
        if let (Some(e), Some(p)) = (map.operation(old)?, map.pat(binding)?) {
            let new_start = u32::try_from(out.capture_projs.len()).map_err(|_| CheckError::Limit(Limit::Table))?;
            new_start.checked_add(len).ok_or(CheckError::Limit(Limit::Table))?;
            let bad = CheckError::Malformed(Malformed::List { column: "capture_projs", start, len });
            let end = start.checked_add(len).ok_or(bad)?;
            for i in start..end {
                let (&proj, &variant, &field, &after) = checked.capture_projs.get(i as usize).ok_or(bad)?;
                out.capture_projs.push((proj, variant, field, types.ty(after)?));
            }
            out.capture_places.push((e, p, new_start, len, kind, types.ty(ty)?));
        }
    }
    for (&old, &kind, &sig, &env, &from) in checked.closures.iter() {
        if let Some(e) = map.operation(old)? {
            let env = env.map(|t: PTy| types.ty(t)).transpose()?;
            out.closures.push((e, kind, types.ty(sig)?, env, signature(map, from)?));
        }
    }
    for &(key, ty) in checked.hidden.iter() {
        out.hidden.push((key, types.ty(ty)?));
    }
    for &old in checked.promoted.iter() {
        if let Some(e) = map.operation(old)? {
            out.promoted.push(e);
        }
    }
    for mut row in checked.stalled.iter().copied() {
        let keep = match row.diag.node {
            Some(Node::Expr(old)) => {
                row.diag.node = map.operation(old)?.map(Node::Expr);
                row.diag.node.is_some()
            }
            Some(Node::Pat(old)) => {
                row.diag.node = map.pat(old)?.map(Node::Pat);
                row.diag.node.is_some()
            }
            None => true,
        };
        if keep {
            row.ty = types.ty(row.ty)?;
            row.diag.expected = row.diag.expected.map(|t: PTy| types.ty(t)).transpose()?;
            row.diag.found = row.diag.found.map(|t: PTy| types.ty(t)).transpose()?;
            if let Some(Because::Unmet { goal, leaf }) = &mut row.diag.because {
                types.goal(goal)?;
                if let Some(term) = leaf {
                    types.goal(term)?;
                }
            }
            out.stalled.push(row);
        }
    }
    for &(old, witness) in checked.coroutine_witnesses.iter() {
        if let Some(e) = map.operation(old)? {
            out.coroutine_witnesses.push((e, witness));
        }
    }
    for &(old, ty) in checked.awaited.iter() {
        if let Some(e) = map.operation(old)? {
            out.awaited.push((e, types.ty(ty)?));
        }
    }
    for mut row in checked.selected.iter().copied() {
        if let Some(e) = map.operation(row.expr)? {
            row.expr = e;
            row.args = types.list(row.args)?;
            if let Selected::Impl { args, .. } = &mut row.selected {
                *args = types.list(*args)?;
            }
            out.selected.push(row);
        }
    }
    for (&old, &field, &ty) in checked.fru_fields.iter() {
        if let Some(e) = map.operation(old)? {
            out.fru_fields.push((e, field, types.ty(ty)?));
        }
    }
    for (&old, &field, &key) in checked.default_fields.iter() {
        if let Some(e) = map.operation(old)? {
            out.default_fields.push((e, field, key));
        }
    }
    for &old in checked.index_mut.iter() {
        if let Some(e) = map.operation(old)? {
            out.index_mut.push(e);
        }
    }
    for &old in checked.bounds_elided.iter() {
        if let Some(e) = map.operation(old)? {
            out.bounds_elided.push(e);
        }
    }
    for mut arg in checked.call_using_args.iter().copied() {
        if let Some(e) = map.operation(arg.call)? {
            arg.call = e;
            if !matches!(arg.pass, UsingPassMode::CanonicalDefault { .. }) {
                arg.binding = map.pat(arg.binding)?.ok_or(CheckError::Malformed(Malformed::Pat(arg.binding)))?;
            }
            arg.target_ty = types.ty(arg.target_ty)?;
            out.call_using_args.push(arg);
        }
    }
    for &(value, region) in checked.local_region_owners.iter() {
        if let (Some(v), Some(r)) = (map.pat(value)?, map.pat(region)?) {
            out.local_region_owners.push((v, r));
        }
    }
    out.types = types.dst;
    Ok(out)
}

#[cfg(test)]
#[test]
fn erased_closure_does_not_occupy_a_runtime_ordinal_or_capture_slot() {
    use crate::fixture::{Bb, Fx};
    use crate::{FnMode, InferCtx, LangItem, Outcome, check, project_exec};

    let alloc = blaze_own::testing::heap().alloc();
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Default::default(), &[]);
    fx.lang(LangItem::Sized, sized);
    let copy = fx.tr("Copy", 1, Default::default(), &[]);
    fx.lang(LangItem::Copy, copy);
    let boolean = fx.ty(PNode::Bool);
    fx.imp("impl Copy for bool", 0, boolean, Some((copy, &[])), &[], Default::default());
    let unit = fx.unit();
    let pair = fx.tuple(&[boolean, boolean]);
    let owner = fx.func("owner", 0, &[pair], unit, Default::default());
    fx.finish();

    let mut b = Bb::new();
    let x = b.param("x");
    let base = b.local(x);
    let first = b.e(Expr::TupleField { base, index: 0 });
    let erased = b.closure(&[], first);
    let ghost = b.bind("snapshot");
    let ghost_let = b.let_(ghost, None, erased);
    let base = b.local(x);
    let second = b.e(Expr::TupleField { base, index: 1 });
    let live = b.closure(&[], second);
    let keep = b.semi(live);
    let root = b.block(&[ghost_let, keep], None);
    let body = BodyView { ghost_lets: &[ghost_let], ..b.view(owner, root) };
    let mut cx = InferCtx::new_in(alloc);
    let checked = match check(&body, &fx, &mut cx, &Needs::new_in(alloc), alloc).expect("check") {
        Outcome::Done(c) => c,
        Outcome::Need(n) => panic!("unexpected needs {n:?}"),
    };
    assert!(checked.diags.is_empty(), "{:?}", checked.diags);
    assert_eq!(checked.closures.len(), 2);
    let projected = with alloc = alloc { project_exec(&body, &checked) };
    let exec = projected.expect("project").expect("exec");
    assert_eq!(exec.expr(erased), None);
    let runtime = exec.expr(live).expect("retained closure");
    let rows = exec.checked();
    assert_eq!(rows.closures.column::<0>(), &[runtime]);
    assert_eq!(rows.captures.column::<0>(), &[runtime]);
    assert_eq!(rows.captures.column::<1>(), &[PatId(0)]);
    assert_eq!(rows.capture_places.column::<0>(), &[runtime]);
    assert_eq!(rows.capture_places.column::<2>(), &[0]);
    assert_eq!(rows.capture_places.column::<3>(), &[1]);
    assert_eq!(rows.capture_projs.column::<2>(), &[1]);
    assert_eq!(rows.local_ty.len(), 1);
    let types = rows.types.view();
    assert_eq!(types.node(rows.expr_ty[runtime.ix()]), Ok(PNode::Closure { owner, ordinal: 0, args: List::EMPTY }));
    assert!(!types.nodes().any(|n: &PNode| matches!(n, PNode::Closure { ordinal: 1, .. })));
    assert_eq!(exec.verification().checked.closures.column::<0>(), &[erased, live]);
    for fn_mode in [FnMode::Spec, FnMode::Proof] {
        let logical = BodyView { fn_mode, ..body };
        let projected = with alloc = alloc { project_exec(&logical, &checked) };
        assert!(projected.expect("logical").is_none());
    }
}
