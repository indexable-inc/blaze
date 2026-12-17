//! Late diagnostics over settled portable types, independent of lint registration.
//! Pass the same body and world snapshot that produced the checked columns.

use blaze_own::{Alloc, LinearGuard, cap::Vec};
use crate::error::table_alloc;
use crate::{
    Adt, AdtKind, BodyView, CheckError, Checked, Def, Expr, ExprId, FnSig,
    ItemKey, LangItem, Limit, Malformed, Name, PClause, PNode, PTy, PTys, Pat, PatId, Question,
    Range, Reads, Shape, Stop, World, u32_to_usize,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SemanticLintKind {
    LossyMapErrPayloadDiscard,
    CapabilityGenericShouldUseUsingOrDyn,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ErrorPayloadShape {
    ZeroFieldUnit,
    AllocFailureUnit,
    Payload,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GenericParamRole {
    ValueOrLayout,
    RuntimeCapability,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SemanticLintDetail {
    /// A generic target can have unknown shape even when the source carries data.
    MapErr { source: ErrorPayloadShape, target: Option<ErrorPayloadShape> },
    /// Prefer an ambient `using` capability, or a borrowed `dyn` witness
    /// when the bound supports dynamic dispatch.
    Capability { param_index: u32, trait_bound: ItemKey, role: GenericParamRole },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SemanticLintFinding {
    pub kind: SemanticLintKind,
    pub at: Range,
    pub detail: SemanticLintDetail,
}

/// A selected constructor describes one produced value. For an incoming error
/// the discriminant alone carries information if multiple variants are possible.
pub fn classify_error_payload_shape(
    node: PNode, definition: Option<Adt<'_>>, selected_variant: Option<u32>,
) -> Result<Option<ErrorPayloadShape>, CheckError> {
    use ErrorPayloadShape::{AllocFailureUnit, Payload, ZeroFieldUnit};
    if let PNode::Adt(..) = node {
        let Some(adt) = definition else { return Ok(None) };
        let variant = if let Some(index) = selected_variant {
            adt.variants.get(u32_to_usize(index)).ok_or(CheckError::Malformed(
                Malformed::List { column: "variants", start: index, len: 1 },
            ))?
        } else if let [only] = adt.variants {
            only
        } else {
            return Ok(Some(Payload));
        };
        if !adt.checked_fields(variant)?.is_empty() {
            return Ok(Some(Payload));
        }
        return Ok(Some(if variant.name == Name::of("AllocFailure") {
            AllocFailureUnit
        } else {
            ZeroFieldUnit
        }));
    }
    if matches!(
        node,
        PNode::Param(_) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Dynamic(_)
        | PNode::Foreign(_) | PNode::Infer | PNode::Error | PNode::Never
    ) {
        return Ok(None);
    }
    if let PNode::Tuple(list) | PNode::Record(_, list) = node {
        if list.len == 0 {
            return Ok(Some(ZeroFieldUnit));
        }
    }
    Ok(Some(Payload))
}

pub fn is_lossy_map_err_conversion(
    src_err_shape: ErrorPayloadShape,
    _dst_err_shape: impl Into<Option<ErrorPayloadShape>>,
    closure_discards_param: bool,
) -> bool {
    // Constructing a fresh payload cannot restore a discarded source payload.
    closure_discards_param && src_err_shape == ErrorPayloadShape::Payload
}

fn error_shape<W: World>(
    reads: &mut Reads<'_, '_, W>, types: PTys<'_>, ty: PTy, ctor: Option<Def>,
) -> Result<Option<ErrorPayloadShape>, Stop> {
    let node = types.node(ty)?;
    let mut selected = None;
    let mut definition = None;
    if let PNode::Adt(key, _) = node {
        definition = Some(reads.adt(key)?.ok_or(CheckError::Malformed(
            Malformed::NoRecord(Question::Adt(key)),
        ))?);
        if let Some(Def::Ctor { adt, variant, .. }) = ctor {
            if adt == key {
                selected = Some(variant);
            }
        }
    }
    Ok(classify_error_payload_shape(node, definition, selected)?)
}

// Result has no dedicated LangItem. Check its declaration, including the
// parameter each variant stores, before interpreting argument 1 as the error.
fn is_result(adt: Adt<'_>) -> Result<bool, CheckError> {
    if adt.kind != AdtKind::Enum || adt.generics != 2 || adt.variants.len() != 2 {
        return Ok(false);
    }
    for (name, index) in [(Name::of("Ok"), 0), (Name::of("Err"), 1)] {
        let Some(v) = adt.variants.iter().find(|v| v.name == name) else { return Ok(false) };
        let [field] = adt.checked_fields(v)? else { return Ok(false) };
        if adt.types.node(field.ty)? != PNode::Param(index) {
            return Ok(false);
        }
    }
    Ok(true)
}

fn expr_node(checked: &Checked<'_>, id: ExprId) -> Result<PNode, CheckError> {
    let ty = checked.expr_ty.get(id.ix()).ok_or(CheckError::Malformed(Malformed::Expr(id)))?;
    checked.types.view().node(*ty)
}

fn tail(body: &BodyView<'_>, mut id: ExprId) -> Result<ExprId, CheckError> {
    for _ in 0..body.exprs.len() {
        if let Expr::Paren(inner) | Expr::Block { tail: Some(inner), .. } = body.expr(id)? {
            id = inner;
        } else {
            return Ok(id);
        }
    }
    Err(CheckError::Limit(Limit::Steps))
}

/// Append proven discards at resolved method calls. The binding identity is
/// body-local and unique even when the same name is shadowed in a nested block.
pub fn check_typed_map_err_sites<W: World>(
    body: &BodyView<'_>, checked: &Checked<'_>, reads: &mut Reads<'_, '_, W>,
    out: &mut Vec<SemanticLintFinding>, alloc: Alloc<'_>,
) -> Result<(), Stop> {
    let types = checked.types.view();
    let mut used = crate::zir::Guarded::new(blaze_hash::cap::Set::<PatId>::new(), alloc);
    let mut locals = body.exprs.iter();
    let method = Name::of("map_err");
    for (&call, &item, _) in checked.callees.iter() {
        let expr = body.expr(call)?;
        let (receiver, closure) = if let Expr::MethodCall { receiver, name, args, .. } = expr {
            if name != method {
                continue;
            }
            let [closure] = body.expr_list(args)? else { continue };
            (receiver, *closure)
        } else if let Expr::Call { callee, args } = expr {
            let [receiver, closure] = body.expr_list(args)? else { continue };
            if !matches!(expr_node(checked, callee)?, PNode::FnDef(key, _) if key == item) {
                continue;
            }
            (*receiver, *closure)
        } else {
            continue;
        };
        let Expr::Closure { params, body: result, is_async: false, .. } =
            body.expr(tail(body, closure)?)? else { continue };
        let [param] = body.pat_list(params)? else { continue };
        let pat = body.pat(*param)?;
        // Only scan for named uses if needed, once for all closures.
        let discards = if matches!(pat, Pat::Bind { sub: None, .. }) {
            for expr in locals.by_ref() {
                if let Expr::Local(id) = expr {
                    with alloc = alloc { used.value_mut().try_insert(*id) }
                        .map_err(|r| table_alloc(r.why))?;
                }
            }
            !used.contains(param)
        } else {
            matches!(pat, Pat::Wild)
        };
        if !discards {
            continue;
        }
        let PNode::Adt(src, from) = expr_node(checked, receiver)? else { continue };
        let PNode::Adt(dst, to) = expr_node(checked, call)? else { continue };
        if src != dst || !reads.inherent(Shape::Adt(src), method)?.iter().any(|m| m.item == item) {
            continue;
        }
        let adt = reads.adt(src)?.ok_or(CheckError::Malformed(Malformed::NoRecord(Question::Adt(src))))?;
        if !is_result(adt)? {
            continue;
        }
        let [_, source_ty] = types.list(from)? else { continue };
        let [_, target_ty] = types.list(to)? else { continue };
        let result = tail(body, result)?;
        let ctor = match checked.expr_defs.column::<0>().binary_search(&result) {
            Ok(i) => checked.expr_defs.column::<1>().get(i).copied(),
            Err(_) => None,
        };
        let Some(source) = error_shape(reads, types, *source_ty, None)? else { continue };
        let target = error_shape(reads, types, *target_ty, ctor)?;
        if is_lossy_map_err_conversion(source, target, discards) {
            let finding = SemanticLintFinding {
                kind: SemanticLintKind::LossyMapErrPayloadDiscard,
                at: body.method_name_range(call).map_or_else(|| body.expr_range(call), |at| at),
                detail: SemanticLintDetail::MapErr { source, target },
            };
            with alloc = alloc { out.try_push(finding) }.map_err(|r| table_alloc(r.why))?;
        }
    }
    Ok(())
}

/// A reference alone is insufficient evidence (consider `swap<T>`).
/// A value use anywhere wins over a runtime bound.
pub fn classify_generic_param_role(
    capability_bound: Option<ItemKey>, borrowed_input: bool, value_or_layout_use: bool,
) -> GenericParamRole {
    if capability_bound.is_some() && borrowed_input && !value_or_layout_use {
        GenericParamRole::RuntimeCapability
    } else {
        GenericParamRole::ValueOrLayout
    }
}

type ParamSet = blaze_hash::cap::Set<u32>;

// Visit only nodes reachable from the supplied roots. A PTy index is local to
// its table, so only the owner's parameter indices may cross table boundaries.
fn mark_layout(
    types: PTys<'_>, roots: impl Iterator<Item = PTy>, output: Option<PTy>,
    layout: &mut ParamSet, alloc: Alloc<'_>,
) -> Result<(), CheckError> {
    let mut seen = crate::zir::Guarded::new(blaze_hash::cap::Set::<PTy>::new(), alloc);
    let mut work = crate::scratch_vec(alloc);
    for root in output.into_iter().chain(roots) {
        // The entire return type escapes, even when an input shares its root.
        if Some(root) != output {
            let node = types.node(root)?;
            if let PNode::Ref(_, inner) = node {
                if matches!(types.node(inner)?, PNode::Param(_)) {
                    continue;
                }
            }
            // A local closure's identity includes every parameter in scope.
            if matches!(node, PNode::Closure { .. } | PNode::Coroutine { .. }) {
                continue;
            }
        }
        with alloc = alloc { work.try_push(root) }.map_err(|r| table_alloc(r.why))?;
        while let Some(ty) = work.pop() {
            let fresh = with alloc = alloc { seen.value_mut().try_insert(ty) }
                .map_err(|r| table_alloc(r.why))?;
            if fresh {
                let node = types.node(ty)?;
                if let PNode::Param(index) = node {
                    with alloc = alloc { layout.try_insert(index) }.map_err(|r| table_alloc(r.why))?;
                }
                with alloc = alloc { types.collect_children(node, &mut work) }?;
            }
        }
    }
    Ok(())
}

fn borrowed_input(sig: &FnSig<'_>, index: u32) -> Result<Option<usize>, CheckError> {
    for (slot, &ty) in sig.inputs.iter().take(sig.explicit_input_count()).enumerate() {
        if let PNode::Ref(_, inner) = sig.types.node(ty)? {
            if sig.types.node(inner)? == PNode::Param(index) {
                return Ok(Some(slot));
            }
        }
    }
    Ok(None)
}

/// `capability_traits` supplies resolved keys for unannotated runtime traits
/// (Clock, Reader, Store, etc.). World trait keys are opaque, never spellings.
pub fn check_generic_capability_params<W: World>(
    body: &BodyView<'_>, checked: &Checked<'_>, reads: &mut Reads<'_, '_, W>,
    capability_traits: &[ItemKey], out: &mut Vec<SemanticLintFinding>, alloc: Alloc<'_>,
) -> Result<(), Stop> {
    let Some(sig) = reads.fn_sig(body.owner)? else { return Ok(()) };
    if sig.declared_count == 0 {
        return Ok(());
    }
    let predicates = reads.predicates(body.owner)?;
    if predicates.clauses.is_empty() {
        return Ok(());
    }
    let mut bounds = crate::scratch_vec(alloc);
    let mut layout = crate::zir::Guarded::new(ParamSet::new(), alloc);
    let copy = reads.lang_item(LangItem::Copy)?;
    // A bounded scan stays linear when either side of the lookup is small.
    let scan = capability_traits.len().min(predicates.clauses.len()) <= 8;
    let mut capabilities = crate::zir::Guarded::new(blaze_hash::cap::Set::new(), alloc);
    for &clause in predicates.clauses {
        let PClause::Trait { trait_, args } = clause else { continue };
        let Some(&self_ty) = predicates.types.list(args)?.first() else { continue };
        let PNode::Param(index) = predicates.types.node(self_ty)? else { continue };
        if !index.checked_sub(sig.parent_count).is_some_and(|i| i < sig.declared_count) {
            continue;
        }
        if Some(trait_) == copy {
            with alloc = alloc { layout.value_mut().try_insert(index) }.map_err(|r| table_alloc(r.why))?;
            continue;
        }
        let listed = if scan {
            capability_traits.contains(&trait_)
        } else {
            if capabilities.is_empty() {
                for &key in capability_traits {
                    with alloc = alloc { capabilities.value_mut().try_insert(key) }.map_err(|r| table_alloc(r.why))?;
                }
            }
            capabilities.contains(&trait_)
        };
        if listed || reads.attrs(trait_)?.is_capability() {
            with alloc = alloc { bounds.try_push((index, trait_)) }.map_err(|r| table_alloc(r.why))?;
        }
    }
    if bounds.is_empty() {
        return Ok(());
    }
    mark_layout(sig.types, sig.inputs.iter().copied(), Some(sig.output), layout.value_mut(), alloc)?;
    // FnDef arguments cover size_of/align_of and comptime instantiations even
    // when the call's result has erased all mention of the type argument.
    mark_layout(checked.types.view(), checked.expr_ty.iter().chain(checked.pat_ty.iter()).copied(),
        None, layout.value_mut(), alloc)?;
    mark_layout(body.types, body.type_lists.iter().copied(), None, layout.value_mut(), alloc)?;
    for &(index, trait_bound) in bounds.iter() {
        let Some(slot) = borrowed_input(&sig, index)? else { continue };
        let role = classify_generic_param_role(Some(trait_bound), true, layout.contains(&index));
        if role == GenericParamRole::RuntimeCapability {
            let at = body.params.get(slot).map_or_else(|| body.expr_range(body.root), |&p| body.pat_range(p));
            let finding = SemanticLintFinding {
                kind: SemanticLintKind::CapabilityGenericShouldUseUsingOrDyn,
                at,
                detail: SemanticLintDetail::Capability { param_index: index, trait_bound, role },
            };
            with alloc = alloc { out.try_push(finding) }.map_err(|r| table_alloc(r.why))?;
            // Additional bounds on the same parameter need no second finding.
            with alloc = alloc { layout.value_mut().try_insert(index) }.map_err(|r| table_alloc(r.why))?;
        }
    }
    Ok(())
}

/// Standalone check. Release successful rows with `drop_with(alloc)`.
pub fn check_body_semantic_lints<'a, W: World>(
    body: &BodyView<'_>, checked: &Checked<'_>, world: &W, capability_traits: &[ItemKey],
    alloc: Alloc<'a>,
) -> Result<Vec<SemanticLintFinding>, Stop> {
    let mut reads = Reads::new_in(world, alloc);
    check_body_semantic_lints_with_reads(body, checked, &mut reads, capability_traits, alloc)
}

/// Append both passes' dependencies to the caller's recorder. A hole anywhere
/// in the recorder prevents publishing partial findings. Release successful
/// rows with `drop_with(alloc)`.
pub fn check_body_semantic_lints_with_reads<W: World>(
    body: &BodyView<'_>, checked: &Checked<'_>, reads: &mut Reads<'_, '_, W>,
    capability_traits: &[ItemKey], alloc: Alloc<'_>,
) -> Result<Vec<SemanticLintFinding>, Stop> {
    let mut out = crate::scratch_vec(alloc);
    let result = check_typed_map_err_sites(body, checked, reads, &mut out, alloc)
        .and_then(|()| check_generic_capability_params(
            body, checked, reads, capability_traits, &mut out, alloc,
        ));
    if let Some(question) = reads.first_hole() {
        return Err(Stop::Need(question));
    }
    result?;
    Ok(LinearGuard::dismiss(out))
}

#[cfg(test)]
mod tests {
    use super::{
        ErrorPayloadShape, GenericParamRole, SemanticLintDetail, SemanticLintFinding, SemanticLintKind,
        check_body_semantic_lints, check_body_semantic_lints_with_reads,
        classify_error_payload_shape, classify_generic_param_role,
        is_lossy_map_err_conversion,
    };
    use crate::fixture::{Bb, Fx};
    use crate::{
        CheckError, ExprId, FnPtrHeader, ItemKey, Malformed, Mutbl, Needs, Outcome, PNode, Question,
        Reads, Stop, TypeAttrs,
    };
    use blaze_own::DropWith;
    use std::vec;

    fn findings(
        fx: &Fx, bb: &Bb, owner: ItemKey, root: ExprId,
    ) -> Result<std::vec::Vec<SemanticLintFinding>, &'static str> {
        let alloc = blaze_own::testing::heap().alloc();
        let body = bb.view(owner, root);
        let Outcome::Done(checked) = crate::check_body(&body, fx, &Needs::new_in(alloc), alloc)
            .map_err(|_| "body check failed")? else { return Err("missing fixture fact") };
        assert!(checked.diags.is_empty(), "{:?}", checked.diags);
        let mut reads = Reads::new_in(fx, alloc);
        let rows = check_body_semantic_lints_with_reads(&body, &checked, &mut reads, &[], alloc)
            .map_err(|_| "incomplete semantic evidence")?;
        let findings = rows.iter().copied().collect();
        rows.drop_with(alloc);
        assert!(reads.finish(alloc).0.holds(&Question::FnSig(owner)));
        Ok(findings)
    }

    #[test]
    fn lints_report_missing_signature() -> Result<(), &'static str> {
        let mut fx = Fx::new();
        let unit = fx.unit();
        let owner = fx.func("work", 0, &[], unit, vec![]);
        fx.finish();
        let mut bb = Bb::new();
        let root = bb.tuple(&[]);
        let body = bb.view(owner, root);
        let alloc = blaze_own::testing::heap().alloc();
        let Outcome::Done(checked) = crate::check_body(&body, &fx, &Needs::new_in(alloc), alloc)
            .map_err(|_| "body check failed")? else { return Err("missing fixture fact") };
        let question = Question::FnSig(owner);
        fx.withhold(question);
        match check_body_semantic_lints(&body, &checked, &fx, &[], alloc) {
            Err(Stop::Need(q)) if q == question => Ok(()),
            Err(_) => Err("unexpected stop"),
            Ok(rows) => {
                rows.drop_with(alloc);
                Err("accepted an incomplete world")
            }
        }
    }

    #[test]
    fn generic_error_can_instantiate_to_unit() {
        assert_eq!(classify_error_payload_shape(PNode::Param(0), None, None), Ok(None));
    }

    #[test]
    fn malformed_field_range_is_a_check_error() -> Result<(), &'static str> {
        let mut fx = Fx::new();
        let code = fx.u32();
        let item = fx.strukt("Fault", 0, &[("code", code)]);
        let ty = fx.adt(item, &[]);
        fx.finish();
        let mut adt = fx.adt_of(item).ok_or("missing Fault definition")?;
        adt.fields = &[];
        let node = fx.t.view().node(ty).map_err(|_| "missing Fault type")?;
        assert!(matches!(
            classify_error_payload_shape(node, Some(adt), None),
            Err(CheckError::Malformed(Malformed::List { column: "variant fields", .. }))
        ));
        Ok(())
    }

    #[test]
    fn discarding_payload_is_lossy_even_when_replaced_with_new_data() {
        use ErrorPayloadShape::{AllocFailureUnit, Payload, ZeroFieldUnit};
        assert!(is_lossy_map_err_conversion(Payload, None, true));
        assert!(!is_lossy_map_err_conversion(Payload, None, false));
        for dst in [ZeroFieldUnit, AllocFailureUnit, Payload] {
            assert!(is_lossy_map_err_conversion(Payload, dst, true));
            assert!(!is_lossy_map_err_conversion(Payload, dst, false));
            assert!(!is_lossy_map_err_conversion(ZeroFieldUnit, dst, true));
            assert!(!is_lossy_map_err_conversion(AllocFailureUnit, dst, true));
        }
    }

    #[test]
    fn map_err_uses_input_shape_and_resolved_target_constructor() -> Result<(), &'static str> {
        for (payload, wrap) in [(false, false), (true, false), (true, true)] {
            let mut fx = Fx::new();
            let ok = fx.param(0);
            let err = fx.param(1);
            let (result, _) = fx.enum_("Result", 2, &[("Ok", &[ok]), ("Err", &[err])]);
            let code = fx.u32();
            let input = if payload {
                fx.strukt("IoError", 0, &[("code", code)])
            } else {
                fx.tuple_strukt("AllocFailure", 0, &[])
            };
            let source = fx.adt(input, &[]);
            let (output, _) = fx.enum_("VerifyError", 0,
                &[("AllocFailure", &[]), ("Failed", &[]), ("Io", &[source])]);
            let target = fx.adt(output, &[]);
            let unit = fx.unit();
            let from = fx.adt(result, &[unit, source]);
            let to = fx.adt(result, &[unit, target]);
            let io = fx.list(&[source, target]);
            let callback = fx.ty(PNode::FnPtr(io, FnPtrHeader::RUST));
            let imp = fx.imp("map", 0, from, None, &[], vec![]);
            fx.impl_fn(imp, "map_err", true, &[from, callback], to);
            let owner = fx.func("convert", 0, &[from], to, vec![]);
            fx.finish();

            let source_shape = classify_error_payload_shape(
                fx.t.view().node(source).map_err(|_| "source node")?, fx.adt_of(input), None,
            );
            assert_eq!(source_shape, Ok(Some(if payload {
                ErrorPayloadShape::Payload
            } else {
                ErrorPayloadShape::AllocFailureUnit
            })));
            let mut bb = Bb::new();
            let value = bb.param("value");
            let receiver = bb.local(value);
            let param = if wrap { bb.bind("e") } else { bb.wild() };
            let ret = if wrap {
                let ctor = bb.path(&["VerifyError", "Io"]);
                let e = bb.local(param);
                bb.call(ctor, &[e])
            } else {
                bb.path(&["VerifyError", if payload { "Failed" } else { "AllocFailure" }])
            };
            let closure = bb.closure(&[param], ret);
            let call = bb.method(receiver, "map_err", &[closure]);
            let rows = findings(&fx, &bb, owner, call)?;
            if payload && !wrap {
                assert!(matches!(rows.as_slice(), [SemanticLintFinding {
                    kind: SemanticLintKind::LossyMapErrPayloadDiscard,
                    detail: SemanticLintDetail::MapErr {
                        source: ErrorPayloadShape::Payload, target: Some(ErrorPayloadShape::ZeroFieldUnit),
                    }, ..
                }]));
            } else {
                assert!(rows.is_empty());
            }
        }
        Ok(())
    }

    #[test]
    fn nested_output_borrows_expose_the_generic() -> Result<(), &'static str> {
        let mut fx = Fx::new();
        let clock = fx.tr("Clock", 1, vec![], &[]);
        fx.set_attrs(clock, TypeAttrs(TypeAttrs::CAPABILITY));
        let t = fx.param(0);
        let bound = fx.bound(clock, &[t]);
        let input = fx.r(Mutbl::Not, t);
        let shared = fx.r(Mutbl::Not, input);
        let unique = fx.r(Mutbl::Mut, input);
        let escape = fx.func("escape", 1, &[input], shared, vec![bound]);
        let escape_mut = fx.func("escape_mut", 1, &[input], unique, vec![bound]);
        fx.finish();
        for owner in [escape, escape_mut] {
            // A diverging body leaves the signature as the sole evidence of escape.
            let mut bb = Bb::new();
            bb.param("clock");
            let unit = bb.tuple(&[]);
            let root = bb.loop_(unit);
            assert!(findings(&fx, &bb, owner, root)?.is_empty());
        }
        Ok(())
    }

    #[test]
    fn only_runtime_borrows_need_a_capability() -> Result<(), &'static str> {
        let mut fx = Fx::new();
        let clock = fx.tr("Clock", 1, vec![], &[]);
        fx.set_attrs(clock, TypeAttrs(TypeAttrs::CAPABILITY));
        let t = fx.param(0);
        let bound = fx.bound(clock, &[t]);
        let shared = fx.r(Mutbl::Not, t);
        let unique = fx.r(Mutbl::Mut, t);
        let unit = fx.unit();
        let now = fx.func("now", 1, &[shared], unit, vec![bound]);
        let swap = fx.func("swap", 1, &[unique, unique], unit, vec![]);
        let boxed = fx.strukt("Box", 1, &[("value", t)]);
        let container = fx.adt(boxed, &[t]);
        let wrap = fx.func("wrap", 1, &[t], container, vec![bound]);
        let mixed = fx.func("mixed", 1, &[shared, container], unit, vec![bound]);
        let escape = fx.func("escape", 1, &[shared], shared, vec![bound]);
        let size = fx.usize();
        fx.func("size_of", 1, &[], size, vec![]);
        let measure = fx.func("measure", 1, &[shared], size, vec![bound]);
        fx.finish();

        let mut bb = Bb::new();
        bb.param("clock");
        let root = bb.tuple(&[]);
        let rows = findings(&fx, &bb, now, root)?;
        assert!(matches!(rows.as_slice(), [SemanticLintFinding {
            kind: SemanticLintKind::CapabilityGenericShouldUseUsingOrDyn,
            detail: SemanticLintDetail::Capability {
                param_index: 0, trait_bound, role: GenericParamRole::RuntimeCapability,
            }, ..
        }] if *trait_bound == clock));
        for owner in [swap, mixed] {
            let mut bb = Bb::new();
            bb.param("a");
            bb.param("b");
            let root = bb.tuple(&[]);
            assert!(findings(&fx, &bb, owner, root)?.is_empty());
        }
        let mut bb = Bb::new();
        let x = bb.param("x");
        let value = bb.local(x);
        let root = bb.struct_lit(&["Box"], &[("value", value)], None);
        assert!(findings(&fx, &bb, wrap, root)?.is_empty());
        let mut bb = Bb::new();
        let x = bb.param("x");
        let root = bb.local(x);
        assert!(findings(&fx, &bb, escape, root)?.is_empty());
        let mut bb = Bb::new();
        bb.param("clock");
        let param = bb.ty(PNode::Param(0));
        let measure_fn = bb.path_args("size_of", &[param]);
        let root = bb.call(measure_fn, &[]);
        assert!(findings(&fx, &bb, measure, root)?.is_empty());
        assert_eq!(classify_generic_param_role(None, true, false), GenericParamRole::ValueOrLayout);
        assert_eq!(classify_generic_param_role(Some(clock), true, true), GenericParamRole::ValueOrLayout);
        Ok(())
    }
}
