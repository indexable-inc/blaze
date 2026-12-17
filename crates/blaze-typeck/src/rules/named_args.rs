//! Permute expected types, never the argument expressions or their evaluation order.

use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard, cap::Vec};
use crate::diag::{About, At, DiagCode};
use crate::error::{CheckError, Malformed, Stop, table_alloc};
use crate::ids::{ExprId, ItemKey, List, Name};
use crate::machine::Machine;
use crate::ty::{Ty, TyFlags, TyList, TypeCtx};
use crate::world::World;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CallArgSpec {
    pub expr: ExprId,
    pub label: Option<Name>,
    /// An explicit source offset, including zero, or no usable source span.
    pub span_start: Option<u32>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ArgBindingError {
    DuplicateLabel(Name),
    UnknownLabel(Name),
    MissingRequiredParam(Name),
    PositionalAfterNamed(ExprId),
    ArityMismatch,
    Alloc(AllocFailure),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArgSlotMapping {
    pub source_index: usize,
    pub param_index: usize,
    pub expr: ExprId,
    pub labeled: bool,
}

/// Release both columns with `drop_with(alloc)`.
#[blaze::linear]
pub struct ArgBindingPlan {
    pub source_order: Vec<ArgSlotMapping>,
    pub param_to_source: Vec<usize>,
}

impl ArgBindingPlan {
    pub(crate) fn source_to_param(plan: Option<&Self>, source: usize) -> usize {
        plan.and_then(|p| p.source_order.get(source)).map_or(source, |slot| slot.param_index)
    }

    pub(crate) fn param_to_source(plan: Option<&Self>, param: usize) -> usize {
        plan.and_then(|p| p.param_to_source.get(param)).copied().unwrap_or(param)
    }
}

impl DropWith<Alloc<'_>> for ArgBindingPlan {
    #[blaze::consumes]
    fn drop_with(self, alloc: Alloc<'_>) {
        self.source_order.drop_with(alloc);
        self.param_to_source.drop_with(alloc);
    }
}

/// Some worlds retain a wildcard key in the parameter name column.
fn param_label(name: Option<Name>) -> Option<Name> {
    name.filter(|&name| name != Name::of("_"))
}

/// Bind explicit arguments after removing the receiver and ambient capabilities.
pub fn bind_named_call_args(
    params: &[Option<Name>], args: &[CallArgSpec],
) -> Result<ArgBindingPlan, ArgBindingError> using alloc: Alloc<'_> {
    use ArgBindingError::{ArityMismatch, DuplicateLabel, MissingRequiredParam, PositionalAfterNamed, UnknownLabel};
    let mut by_name = crate::zir::Guarded::new(blaze_hash::cap::Map::<Name, usize>::new(), alloc);
    if args.iter().any(|arg| arg.label.is_some()) {
        for (slot, &name) in params.iter().enumerate() {
            if let Some(name) = param_label(name) {
                let previous = by_name.value_mut().try_insert(name, slot).map_err(|r| ArgBindingError::Alloc(r.why))?;
                if previous.is_some() {
                    return Err(DuplicateLabel(name));
                }
            }
        }
    }
    let mut inverse = crate::scratch_vec(alloc);
    inverse.try_resize(params.len(), usize::MAX).map_err(ArgBindingError::Alloc)?;
    let mut slots = crate::scratch_vec(alloc);
    let mut named = false;
    for (source_index, arg) in args.iter().enumerate() {
        let param_index = if let Some(label) = arg.label {
            named = true;
            *by_name.get(&label).ok_or(UnknownLabel(label))?
        } else {
            if named {
                return Err(PositionalAfterNamed(arg.expr));
            }
            source_index
        };
        let previous = inverse.get_mut(param_index).ok_or(ArityMismatch)?;
        if *previous != usize::MAX {
            return Err(DuplicateLabel(arg.label.ok_or(ArityMismatch)?));
        }
        *previous = source_index;
        slots.try_push(ArgSlotMapping { source_index, param_index, expr: arg.expr, labeled: arg.label.is_some() })
            .map_err(|r| ArgBindingError::Alloc(r.why))?;
    }
    if let Some(index) = inverse.iter().position(|&i| i == usize::MAX) {
        return Err(params.get(index).copied().and_then(param_label).map_or(ArityMismatch, MissingRequiredParam));
    }
    Ok(ArgBindingPlan {
        source_order: LinearGuard::dismiss(slots),
        param_to_source: LinearGuard::dismiss(inverse),
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NamedArgFix {
    pub expr: ExprId,
    pub span_start: u32,
    pub name: Name,
}

impl NamedArgFix {
    /// Check the supplied spelling against the interned key before rendering
    /// a zero-width insertion at `span_start`.
    pub fn insertion<'s>(&self, spelling: &'s str) -> Option<impl core::fmt::Display + 's> {
        struct Insertion<'a>(&'a str);
        impl core::fmt::Display for Insertion<'_> {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                write!(f, "{}: ", self.0)
            }
        }
        (Name::of(parameter_text(spelling)) == self.name).then_some(Insertion(spelling))
    }
}

/// Maximal range of identical resolved explicit input types.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdjacentSameTypeRun {
    pub start_param: usize,
    pub end_param_exclusive: usize,
}

/// Ordered pairs whose conventional roles permit a two-slot positional run.
pub const CANONICAL_SYMMETRIC_PAIRS: [(Name, Name); 9] = [
    (Name::of("a"), Name::of("b")),
    (Name::of("lhs"), Name::of("rhs")),
    (Name::of("left"), Name::of("right")),
    (Name::of("x"), Name::of("y")),
    (Name::of("lo"), Name::of("hi")),
    (Name::of("min"), Name::of("max")),
    (Name::of("first"), Name::of("second")),
    (Name::of("p"), Name::of("q")),
    (Name::of("u"), Name::of("v")),
];

pub fn is_canonical_symmetric_pair(first: Name, second: Name) -> bool {
    CANONICAL_SYMMETRIC_PAIRS.contains(&(first, second))
}

pub(crate) fn parameter_text(spelling: &str) -> &str {
    spelling.strip_prefix("r#").unwrap_or(spelling)
}

pub fn is_positional_opt_out_name(name: &str) -> bool {
    parameter_text(name).starts_with('_')
}

/// Only the positional prefix is in canonical parameter order. Unresolved
/// inputs and explicit opt-outs interrupt runs. A named suffix cannot turn
/// the first two slots of a longer run into a symmetric pair.
fn positional_runs<'s>(
    types: &'s [Option<Ty>], params: &'s [Option<Name>], opt_outs: &'s [bool], args: &[CallArgSpec],
) -> impl Iterator<Item = AdjacentSameTypeRun> + 's {
    let positional = args.iter().take_while(|arg| arg.label.is_none()).count().min(types.len());
    let eligible_type = move |i: usize| {
        if opt_outs.get(i) == Some(&true) || params.get(i) == Some(&Some(Name::of("_"))) {
            None
        } else {
            types.get(i).copied().flatten()
        }
    };
    let mut start = 0;
    core::iter::from_fn(move || {
        while start < positional {
            let first = start;
            start += 1;
            if let Some(ty) = eligible_type(first) {
                while start < positional && eligible_type(start) == Some(ty) {
                    start += 1;
                }
                let pair = start - first == 2 && eligible_type(start) != Some(ty)
                    && matches!((params.get(first), params.get(first + 1)),
                        (Some(&Some(a)), Some(&Some(b))) if is_canonical_symmetric_pair(a, b));
                if start - first >= 2 && !pair {
                    return Some(AdjacentSameTypeRun { start_param: first, end_param_exclusive: start });
                }
            }
        }
        None
    })
}

/// All insertions for one call form a single edit. Label the entire positional
/// suffix starting at the first run. Rebind the complete proposed call before
/// offering even the first insertion, including any existing named suffix.
pub fn check_adjacent_same_type_positional<'s>(
    types: &'s [Option<Ty>], params: &'s [Option<Name>], args: &'s [CallArgSpec],
) -> Result<impl Iterator<Item = (AdjacentSameTypeRun, NamedArgFix)> + 's, AllocFailure>
using alloc: Alloc<'_> {
    check_adjacent_same_type_positional_with_opt_outs(types, params, &[], args)
}

/// As above, with explicit positional opt-outs aligned to the parameter slots.
pub fn check_adjacent_same_type_positional_with_opt_outs<'s>(
    types: &'s [Option<Ty>], params: &'s [Option<Name>], opt_outs: &'s [bool], args: &'s [CallArgSpec],
) -> Result<impl Iterator<Item = (AdjacentSameTypeRun, NamedArgFix)> + 's, AllocFailure>
using alloc: Alloc<'_> {
    let mut runs = positional_runs(types, params, opt_outs, args).peekable();
    let mut current = runs.next().filter(|run| {
        // Macro expansion can map several arguments to one insertion point.
        // Check the unedited prefix and any existing labels as well.
        let mut previous = None;
        args.iter().enumerate().all(|(i, arg)| {
            let Some(start) = arg.span_start else { return false };
            if previous.is_some_and(|prior| start <= prior) {
                return false;
            }
            previous = Some(start);
            i < run.start_param || arg.label.is_some() || params.get(i).copied().and_then(param_label).is_some()
        })
    });
    if let Some(first) = current {
        let mut post_fix_specs = crate::scratch_vec(alloc);
        post_fix_specs.try_extend_from_slice(args)?;
        for (index, spec) in post_fix_specs.iter_mut().enumerate().skip(first.start_param) {
            if spec.label.is_none() {
                spec.label = params.get(index).copied().and_then(param_label);
            }
        }
        match bind_named_call_args(params, &post_fix_specs) {
            Ok(plan) => plan.drop_with(alloc),
            Err(ArgBindingError::Alloc(cause)) => return Err(cause),
            Err(ArgBindingError::DuplicateLabel(_) | ArgBindingError::UnknownLabel(_)
                | ArgBindingError::MissingRequiredParam(_) | ArgBindingError::PositionalAfterNamed(_)
                | ArgBindingError::ArityMismatch) => current = None,
        }
    }
    let mut slot = current.map_or(args.len(), |run| run.start_param);
    Ok(core::iter::from_fn(move || {
        let &CallArgSpec { expr, label: None, span_start: Some(span_start) } = args.get(slot)? else { return None };
        if runs.peek().is_some_and(|run| run.start_param == slot) {
            current = runs.next();
        }
        let name = param_label(*params.get(slot)?)?;
        slot += 1;
        Some((current?, NamedArgFix { expr, span_start, name }))
    }))
}

#[derive(Clone, Copy)]
pub(crate) struct CallSite {
    pub(crate) call: ExprId,
    pub(crate) callee: ItemKey,
    pub(crate) args: List,
    pub(crate) has_self: bool,
    pub(crate) inputs: TyList,
    pub(crate) enclosing_closure: Option<ExprId>,
    invalid: bool,
}

impl<W: World, C: TypeCtx> Machine<'_, '_, '_, '_, W, C> {
    pub(crate) fn arg_spec(&self, expr: ExprId) -> CallArgSpec {
        if let Ok(i) = self.arg_specs.binary_search_by_key(&expr, |arg| arg.expr)
            && let Some(&spec) = self.arg_specs.get(i)
        {
            return spec;
        }
        let range = self.body.expr_range(expr);
        CallArgSpec { expr, label: None, span_start: (range.start < range.end).then_some(range.start) }
    }

    pub(super) fn reject_arg_labels(&mut self, call: ExprId, args: List) -> Result<(), Stop> {
        if !self.arg_specs.is_empty()
            && let Some(label) = self.body.expr_list(args)?.iter().find_map(|&id| self.arg_spec(id).label)
        {
            self.diag(DiagCode::UnknownArgLabel, At::Expr(call), About::name(label));
        }
        Ok(())
    }

    pub(super) fn bind_call_site(
        &mut self, call: ExprId, callee: ItemKey, args: List, has_self: bool, inputs: TyList,
    ) -> Result<TyList, Stop> {
        if !self.body.blaze_edition.is_some_and(edition::BlazeEdition::is_blaze_safe_by_default) {
            self.reject_arg_labels(call, args)?;
            return Ok(inputs);
        }
        let mut site = CallSite {
            call, callee, args, has_self, inputs,
            enclosing_closure: self.closure_stack.last().copied(), invalid: false,
        };
        let mut expected = inputs;
        let ids = self.body.expr_list(args)?;
        if !self.arg_specs.is_empty()
            && let Some(label) = ids.iter().find_map(|&id| self.arg_spec(id).label)
        {
            let n = crate::u32_to_usize(self.ty.list_len(inputs));
            let start = usize::from(has_self);
            // Extra variadic arguments and legacy const slots have no label
            // column. Never let them bind a trailing capability by accident.
            let names = self.reads.fn_param_names(callee)?;
            let sig = self.reads.fn_sig(callee)?;
            let Some(params) = names.and_then(|names| names.get(start..start + n))
                .filter(|_| sig.is_some_and(|sig| sig.explicit_input_count() == start + n))
            else {
                self.diag(DiagCode::UnknownArgLabel, At::Expr(call), About::name(label));
                site.invalid = true;
                self.call_sites.try_push(site).map_err(|r| table_alloc(r.why))?;
                return Ok(inputs);
            };
            let alloc = self.alloc;
            let mut specs = crate::scratch_vec(alloc);
            for &id in ids {
                with alloc = alloc { specs.try_push(self.arg_spec(id)) }.map_err(|r| table_alloc(r.why))?;
            }
            let bad = CheckError::Malformed(Malformed::Expr(call));
            let bound = with alloc = alloc { bind_named_call_args(params, &specs) };
            match bound {
                Ok(plan) => {
                    let plan = LinearGuard::new(plan, |p| p.drop_with(alloc));
                    let canonical = self.list(inputs)?;
                    let mut ordered = crate::scratch_vec(alloc);
                    for mapping in plan.source_order.iter() {
                        let ty = *canonical.get(mapping.param_index).ok_or(bad)?;
                        with alloc = alloc { ordered.try_push(ty) }.map_err(|r| table_alloc(r.why))?;
                    }
                    expected = self.mk_list(&ordered)?;
                    self.retain_binding(call, LinearGuard::dismiss(plan))?;
                }
                Err(error) => {
                    site.invalid = true;
                    match error {
                        ArgBindingError::DuplicateLabel(name) => self.diag(DiagCode::DuplicateArgLabel, At::Expr(call), About::name(name)),
                        ArgBindingError::UnknownLabel(name) => self.diag(DiagCode::UnknownArgLabel, At::Expr(call), About::name(name)),
                        ArgBindingError::MissingRequiredParam(name) => self.diag(DiagCode::MissingArgLabel, At::Expr(call), About::name(name)),
                        ArgBindingError::PositionalAfterNamed(id) => self.positional_error(id),
                        ArgBindingError::ArityMismatch => {} // start_args reports the actual count.
                        ArgBindingError::Alloc(cause) => return Err(table_alloc(cause).into()),
                    }
                }
            }
        }
        self.call_sites.try_push(site).map_err(|r| table_alloc(r.why))?;
        Ok(expected)
    }

    fn positional_error(&mut self, expr: ExprId) {
        self.diag(DiagCode::PositionalAfterNamedArg, At::Expr(expr), About::Rule {
            rule: "blaze.call.labels", says: "A positional argument cannot follow a named argument.",
        });
    }

    pub(crate) fn check_named_arguments(&mut self) -> Result<(), Stop> {
        let mut owners = crate::zir::Guarded::new(blaze_hash::cap::Map::<u32, usize>::new(), self.alloc);
        let mut candidates = crate::scratch_vec(self.alloc);
        let mut batches = crate::scratch_vec(self.alloc);
        for i in 0..self.call_sites.len() {
            let Some(&site) = self.call_sites.get(i) else { return Err(CheckError::Malformed(Malformed::HoleInAnswer).into()) };
            let Some(sig) = self.reads.fn_sig(site.callee)? else { continue };
            let count = crate::u32_to_usize(self.ty.list_len(site.inputs));
            let offset = usize::from(site.has_self);
            let fixed = sig.explicit_input_count().saturating_sub(offset);
            if site.invalid || count != crate::u32_to_usize(site.args.len) || fixed < 2
                || count < fixed || (count != fixed && !sig.c_variadic)
            {
                continue;
            }
            let ids = self.body.expr_list(site.args)?;
            // Extra variadic arguments have no labels. They block a fix but
            // never suppress a diagnostic on the declared fixed parameters.
            let params = self.reads.fn_param_names(site.callee)?
                .and_then(|names| names.get(offset..offset + fixed)).unwrap_or(&[]);
            let opt_outs = self.reads.fn_param_positional_opt_out(site.callee)?
                .and_then(|flags| flags.get(offset..)).unwrap_or(&[]);
            let mut types = crate::scratch_vec(self.alloc);
            let mut specs = crate::scratch_vec(self.alloc);
            let mut previous_end = 0;
            for (index, &id) in (0..site.args.len).zip(ids) {
                let input = self.ty.list_get(site.inputs, index);
                let ty = self.ty.resolve(input)?;
                let eligible = crate::u32_to_usize(index) < fixed
                    && !(index == 0 && sig.self_param && !site.has_self)
                    && !self.is_err(ty) && !self.ty.ty_flags(ty).has(TyFlags::HAS_INFER);
                // Distinct insertion offsets alone cannot rule out overlapping
                // expression ranges. Withhold the edit, keeping the diagnostic.
                let mut spec = self.arg_spec(id);
                let range = self.body.expr_range(id);
                if range.start < previous_end || range.start >= range.end
                    || spec.span_start.is_some_and(|start| {
                        start < previous_end || start < range.start || start >= range.end
                    })
                {
                    spec.span_start = None;
                }
                previous_end = range.end;
                with alloc = self.alloc {
                    types.try_push(eligible.then_some(ty)).map_err(|r| table_alloc(r.why))?;
                    specs.try_push(spec).map_err(|r| table_alloc(r.why))?;
                }
            }
            for run in positional_runs(&types, params, opt_outs, &specs) {
                let bad = CheckError::Malformed(Malformed::Expr(site.call));
                let ty = types.get(run.start_param).copied().flatten().ok_or(bad)?;
                let expr = specs.get(run.start_param).ok_or(bad)?.expr;
                let about = match params.get(run.start_param).copied().flatten() {
                    Some(name) => About::found_named(ty, name),
                    None => About::found(ty),
                };
                self.diag(DiagCode::AdjacentSameTypePositionalArgs, At::Expr(expr), about);
            }
            let edits = with alloc = self.alloc {
                check_adjacent_same_type_positional_with_opt_outs(&types, params, opt_outs, &specs)
            }.map_err(table_alloc)?;
            // Expanded calls can share offsets. Invalidate both batches and
            // keep recording offsets so later collisions also suppress edits.
            let batch = batches.len();
            let start = candidates.len();
            let mut unique = true;
            for (_, fix) in edits {
                let previous = with alloc = self.alloc {
                    owners.value_mut().try_insert(fix.span_start, batch)
                }.map_err(|r| table_alloc(r.why))?;
                if let Some(other) = previous {
                    *batches.get_mut(other).ok_or(CheckError::Malformed(Malformed::HoleInAnswer))? = None;
                    unique = false;
                }
                with alloc = self.alloc { candidates.try_push(fix) }.map_err(|r| table_alloc(r.why))?;
            }
            if start != candidates.len() {
                with alloc = self.alloc { batches.try_push(unique.then_some(start..candidates.len())) }
                    .map_err(|r| table_alloc(r.why))?;
            }
        }
        for range in batches.iter().flatten() {
            let edits = candidates.get(range.clone()).ok_or(CheckError::Malformed(Malformed::HoleInAnswer))?;
            with alloc = self.alloc { self.named_fixes.value_mut().try_extend_from_slice(edits) }
                .map_err(table_alloc)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ArgBindingError, ArgSlotMapping, CallArgSpec, CheckError, DiagCode, DropWith,
        ExprId, LinearGuard, Malformed, Name, NamedArgFix, bind_named_call_args,
    };
    use crate::body::IntSuffix;
    use crate::fixture::{Bb, Fx};
    use crate::ids::{Edition, UintTy};
    use crate::portable::PNode;
    use crate::world::{Needs, Question, Reads};

    fn positional_call<const N: usize>(
        names: [Option<&str>; N], diagnostics: usize, fixes: usize,
    ) -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let u = fx.usize();
        let unit = fx.unit();
        let f = fx.func("f", 0, &[u; N], unit, [].into());
        if names.contains(&Some("_")) {
            // Legacy worlds can supply the wildcard key without the flag column.
            fx.set_param_names(f, &names.map(|name| name.map(Name::of)));
        } else {
            fx.set_param_name_texts(f, &names);
        }
        let owner = fx.func("caller", 0, &[], unit, [].into());
        fx.finish();
        let mut body = Bb::new();
        body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
        let callee = body.path(&["f"]);
        let args = names.map(|_| body.int(Some(IntSuffix::Uint(UintTy::Usize))));
        let root = body.call(callee, &args);
        let mut cx = crate::InferCtx::analysis_in(alloc);
        let (out, report) = crate::check_with_named_args(
            &body.view(owner, root), &fx, &mut cx, &Needs::new_in(alloc), &[], alloc,
        )?;
        let report = LinearGuard::new(report, |v| v.drop_with(alloc));
        let crate::Outcome::Done(result) = out else {
            return Err(CheckError::Malformed(Malformed::HoleInAnswer));
        };
        assert_eq!(result.diags.len(), diagnostics, "{names:?} {:?}", result.diags);
        assert!(result.diags.iter().all(|d| d.code == DiagCode::AdjacentSameTypePositionalArgs));
        assert_eq!(report.fixes.len(), fixes, "{names:?}");
        Ok(())
    }

    #[test]
    fn raw_identifier_opt_out_uses_the_binding_name() {
        assert!(super::is_positional_opt_out_name("r#_offset"));
        assert!(!super::is_positional_opt_out_name("r#offset"));
    }

    #[test]
    fn positional_exemptions_apply_only_to_complete_pairs_and_opted_out_slots() -> Result<(), CheckError> {
        for pair in [
            ["a", "b"], ["lhs", "rhs"], ["left", "right"], ["x", "y"], ["lo", "hi"],
            ["min", "max"], ["first", "second"], ["p", "q"], ["u", "v"],
            ["_offset", "_len"], ["_", "len"], ["offset", "_len"], ["r#_offset", "len"],
            ["r#x", "y"],
        ] {
            positional_call(pair.map(Some), 0, 0)?;
        }
        positional_call(["offset", "_gap", "len"].map(Some), 0, 0)?;
        positional_call(["_pad", "offset", "len"].map(Some), 1, 2)?;
        for pair in [
            ["offset", "len"], ["src", "dst"], ["start", "end"], ["width", "height"],
            ["row", "col"], ["key", "val"], ["from", "to"], ["old", "new"], ["b", "a"],
        ] {
            positional_call(pair.map(Some), 1, 2)?;
        }
        positional_call([None, None], 1, 0)?;
        positional_call(["a", "b", "c"].map(Some), 1, 3)?;
        positional_call(["x", "y", "z"].map(Some), 1, 3)?;
        positional_call(["src", "dst", "off", "len"].map(Some), 1, 4)
    }

    #[test]
    fn raw_label_insertion_preserves_the_source_spelling() {
        let fix = NamedArgFix { expr: ExprId(1), span_start: 1, name: Name::of("type") };
        let rendered = fix.insertion("r#type").map(|edit| std::format!("{edit}"));
        assert_eq!(rendered.as_deref(), Some("r#type: "));
        assert!(fix.insertion("r#other").is_none());
    }

    #[test]
    fn replacing_parameter_names_clears_positional_opt_outs() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let unit = fx.unit();
        let item = fx.func("f", 0, &[unit, unit], unit, [].into());
        fx.set_param_name_texts(item, &[Some("r#_offset"), Some("len")]);
        fx.finish();
        {
            let mut reads = Reads::new_in(&fx, alloc);
            assert_eq!(reads.fn_param_positional_opt_out(item), Ok(Some([true, false].as_slice())));
        }
        fx.set_param_names(item, &[Some(Name::of("offset")), Some(Name::of("len"))]);
        let mut reads = Reads::new_in(&fx, alloc);
        assert_eq!(reads.fn_param_positional_opt_out(item), Ok(None));
    }

    #[test]
    fn changing_only_a_positional_flag_invalidates_the_signature_digest() {
        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let unit = fx.unit();
        let item = fx.func("f", 0, &[unit, unit], unit, [].into());
        fx.set_param_name_texts(item, &[Some("offset"), Some("len")]);
        fx.finish();
        let digest = |world: &Fx| {
            let mut reads = Reads::new_in(world, alloc);
            assert!(matches!(reads.fn_sig(item), Ok(Some(_))));
            let (kept, _) = reads.finish(alloc);
            kept.hash_of(&Question::FnSig(item))
        };
        let original = digest(&fx);
        assert!(original.is_some());
        fx.set_param_positional_opt_out(item, &[true, false]);
        assert_ne!(digest(&fx), original);
    }

    #[test]
    fn wildcard_slots_bind_only_positionally() -> Result<(), ArgBindingError> {
        let alloc = blaze_own::testing::heap().alloc();
        let wildcard = Name::of("_");
        let len = Name::of("len");
        let params = [Some(wildcard), Some(wildcard), Some(len)];
        let first = CallArgSpec { expr: ExprId(1), label: None, span_start: Some(1) };
        let second = CallArgSpec { expr: ExprId(2), label: None, span_start: Some(2) };
        let last = CallArgSpec { expr: ExprId(3), label: Some(len), span_start: Some(3) };
        let plan = with alloc = alloc { bind_named_call_args(&params, &[first, second, last]) }?;
        plan.drop_with(alloc);
        let labeled = CallArgSpec { label: Some(wildcard), ..second };
        let result = with alloc = alloc { bind_named_call_args(&params, &[first, labeled, last]) };
        assert_eq!(result.map(|plan| plan.drop_with(alloc)), Err(ArgBindingError::UnknownLabel(wildcard)));
        Ok(())
    }

    #[test]
    fn labels_bind_once_and_keep_source_order() -> Result<(), ArgBindingError> {
        let alloc = blaze_own::testing::heap().alloc();
        let offset = Name::of("offset");
        let len = Name::of("len");
        let params = [Some(offset), Some(len)];
        let y = CallArgSpec { expr: ExprId(7), label: Some(len), span_start: Some(2) };
        let x = CallArgSpec { expr: ExprId(8), label: Some(offset), span_start: Some(10) };
        let plan = with alloc = alloc { bind_named_call_args(&params, &[y, x]) }?;
        let plan = LinearGuard::new(plan, |p| p.drop_with(alloc));
        assert_eq!(plan.param_to_source.as_slice(), &[1, 0]);
        assert_eq!(plan.source_order.as_slice(), &[
            ArgSlotMapping { source_index: 0, param_index: 1, expr: y.expr, labeled: true },
            ArgSlotMapping { source_index: 1, param_index: 0, expr: x.expr, labeled: true },
        ]);
        let unknown = Name::of("width");
        let check = |args: &[CallArgSpec]| {
            let result = with alloc = alloc { bind_named_call_args(&params, args) };
            result.map(|plan| plan.drop_with(alloc))
        };
        assert_eq!(check(&[x, x]), Err(ArgBindingError::DuplicateLabel(offset)));
        assert_eq!(check(&[x, CallArgSpec { label: Some(unknown), ..y }]), Err(ArgBindingError::UnknownLabel(unknown)));
        assert_eq!(check(&[x]), Err(ArgBindingError::MissingRequiredParam(len)));
        assert_eq!(check(&[x, CallArgSpec { label: None, ..y }]), Err(ArgBindingError::PositionalAfterNamed(y.expr)));
        assert_eq!(check(&[x, y, y]), Err(ArgBindingError::DuplicateLabel(len)));
        let positional = CallArgSpec { expr: ExprId(9), label: None, span_start: Some(20) };
        assert_eq!(check(&[positional, y]), Ok(()));
        let more = [Some(offset), Some(len), Some(unknown)];
        let result = with alloc = alloc { bind_named_call_args(&more, &[x, y, positional]) };
        assert_eq!(result.map(|plan| plan.drop_with(alloc)), Err(ArgBindingError::PositionalAfterNamed(positional.expr)));
        Ok(())
    }

    #[test]
    fn method_skips_receiver_and_requires_known_labels() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        for (known, start, overlap) in [
            (true, 1, false),
            (true, 0, false), // before x, still ordered
            (true, 2, false), // at x's exclusive end, inside y before its insertion
            (true, 3, false), // same insertion point as y
            (true, 1, true),  // distinct starts, overlapping expressions
            (false, 1, false),
        ] {
            let mut fx = Fx::new();
            let byte = fx.u8();
            let unit = fx.unit();
            let imp = fx.imp("impl u8", 0, byte, None, &[], [].into());
            let method = fx.impl_fn(imp, "read", true, &[byte, byte, byte], unit);
            let offset = Name::of("offset");
            let len = Name::of("len");
            if known {
                fx.set_param_names(method, &[Some(Name::of("self")), Some(offset), Some(len)]);
            }
            let owner = fx.func("caller", 0, &[], unit, [].into());
            fx.finish();
            let mut body = Bb::new();
            body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
            let receiver = body.int(Some(IntSuffix::Uint(UintTy::U8)));
            let x = body.int(Some(IntSuffix::Uint(UintTy::U8)));
            let y = body.int(Some(IntSuffix::Uint(UintTy::U8)));
            let root = body.method(receiver, "read", &[x, y]);
            let specs = [
                CallArgSpec { expr: x, label: (!known).then_some(offset), span_start: Some(start) },
                CallArgSpec { expr: y, label: None, span_start: Some(3) },
            ];
            let mut view = body.view(owner, root);
            let mut ranges = view.expr_ranges.to_vec();
            ranges.get_mut(y.ix()).ok_or(CheckError::Malformed(Malformed::Expr(y)))?.end = 4;
            if overlap {
                let first = ranges.get_mut(x.ix()).ok_or(CheckError::Malformed(Malformed::Expr(x)))?;
                first.end = view.expr_range(y).end;
            }
            view.expr_ranges = &ranges;
            let mut cx = crate::InferCtx::analysis_in(alloc);
            let (out, report) = crate::check_with_named_args(
                &view, &fx, &mut cx, &Needs::new_in(alloc), &specs, alloc,
            )?;
            let report = LinearGuard::new(report, |v| v.drop_with(alloc));
            let fixes = &report.fixes;
            let crate::Outcome::Done(result) = out else { return Err(CheckError::Malformed(Malformed::HoleInAnswer)) };
            let [diag] = result.diags.as_slice() else { return Err(CheckError::Malformed(Malformed::Expr(root))) };
            assert_eq!(diag.name, Some(offset));
            if known {
                assert_eq!(diag.code, DiagCode::AdjacentSameTypePositionalArgs);
                if start == 1 && !overlap {
                    assert!(fixes.iter().map(|f| (f.expr, f.name)).eq([(x, offset), (y, len)]));
                } else {
                    assert!(fixes.is_empty());
                }
            } else {
                assert_eq!(diag.code, DiagCode::UnknownArgLabel);
                assert!(fixes.is_empty());
            }
        }
        Ok(())
    }

    #[test]
    fn shared_last_offset_suppresses_both_call_edits_but_keeps_diagnostics() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let mut fx = Fx::new();
        let u = fx.usize();
        let unit = fx.unit();
        let read = fx.func("read", 0, &[u, u], unit, [].into());
        fx.set_param_names(read, &[Some(Name::of("offset")), Some(Name::of("len"))]);
        let owner = fx.func("caller", 0, &[], unit, [].into());
        fx.finish();
        let mut body = Bb::new();
        body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
        let first = body.path(&["read"]);
        let x = body.int(Some(IntSuffix::Uint(UintTy::Usize)));
        let y = body.int(Some(IntSuffix::Uint(UintTy::Usize)));
        let call = body.call(first, &[x, y]);
        let stmt = body.semi(call);
        let second = body.path(&["read"]);
        let a = body.int(Some(IntSuffix::Uint(UintTy::Usize)));
        let b = body.int(Some(IntSuffix::Uint(UintTy::Usize)));
        let tail = body.call(second, &[a, b]);
        let root = body.block(&[stmt], Some(tail));
        for shared in [false, true] {
            let mut view = body.view(owner, root);
            let mut ranges = view.expr_ranges.to_vec();
            if shared {
                *ranges.get_mut(y.ix()).ok_or(CheckError::Malformed(Malformed::Expr(y)))? = view.expr_range(b);
                view.expr_ranges = &ranges;
            }
            let mut cx = crate::InferCtx::analysis_in(alloc);
            let (out, report) = crate::check_with_named_args(
                &view, &fx, &mut cx, &Needs::new_in(alloc), &[], alloc,
            )?;
            let report = LinearGuard::new(report, |v| v.drop_with(alloc));
            let crate::Outcome::Done(result) = out else { return Err(CheckError::Malformed(Malformed::HoleInAnswer)) };
            assert_eq!(result.diags.len(), 2);
            assert!(result.diags.iter().all(|d| d.code == DiagCode::AdjacentSameTypePositionalArgs));
            if shared {
                assert!(report.fixes.is_empty());
            } else {
                assert!(report.fixes.iter().map(|fix| fix.expr).eq([x, y, a, b]));
            }
        }
        Ok(())
    }

    #[test]
    fn duplicate_names_missing_names_or_missing_spans_block_only_the_edit() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let offset = Some(Name::of("offset"));
        let len = Some(Name::of("len"));
        let flag_name = Some(Name::of("flag"));
        for (names, missing_span) in [
            ([None, None, flag_name], false),
            ([offset, len, None], false),
            ([offset, len, Some(Name::of("_"))], false),
            ([offset, offset, flag_name], false),
            ([offset, len, flag_name], true),
        ] {
            let mut fx = Fx::new();
            let u = fx.usize();
            let b = fx.ty(PNode::Bool);
            let unit = fx.unit();
            let read = fx.func("read", 0, &[u, u, b], unit, [].into());
            fx.set_param_names(read, &names);
            let owner = fx.func("caller", 0, &[], unit, [].into());
            fx.finish();
            let mut body = Bb::new();
            body.blaze_edition(Some(edition::BlazeEdition::Blaze2026_11));
            let callee = body.path(&["read"]);
            let x = body.int(Some(IntSuffix::Uint(UintTy::Usize)));
            let y = body.int(Some(IntSuffix::Uint(UintTy::Usize)));
            let flag = body.bool();
            let root = body.call(callee, &[x, y, flag]);
            let mut view = body.view(owner, root);
            if missing_span {
                view.expr_ranges = &[];
            }
            let specs = [
                CallArgSpec { expr: x, label: None, span_start: Some(1) },
                CallArgSpec { expr: y, label: None, span_start: Some(2) },
            ];
            let mut cx = crate::InferCtx::analysis_in(alloc);
            let (out, report) = crate::check_with_named_args(
                &view, &fx, &mut cx, &Needs::new_in(alloc), &specs, alloc,
            )?;
            let report = LinearGuard::new(report, |v| v.drop_with(alloc));
            let fixes = &report.fixes;
            let crate::Outcome::Done(result) = out else { return Err(CheckError::Malformed(Malformed::HoleInAnswer)) };
            let [diag] = result.diags.as_slice() else { return Err(CheckError::Malformed(Malformed::Expr(root))) };
            assert_eq!(diag.code, DiagCode::AdjacentSameTypePositionalArgs);
            assert_eq!(diag.name, names.first().copied().flatten());
            assert!(fixes.is_empty());
        }
        Ok(())
    }

    #[test]
    fn settled_adjacent_inputs_and_exact_insertions() -> Result<(), CheckError> {
        let alloc = blaze_own::testing::heap().alloc();
        let offset = Name::of("offset");
        let len = Name::of("len");
        let checked = Name::of("checked");
        for (blaze, adjacent, labeled, reorder) in [
            (true, true, false, false),
            (true, true, true, false),
            (true, false, false, false),
            (false, true, false, false),
            (false, true, true, false),
            (true, true, true, true),
        ] {
            let mut fx = Fx::new();
            let u = fx.usize();
            let b = fx.ty(PNode::Bool);
            let unit = fx.unit();
            let inputs = if adjacent { [u, u, b] } else { [u, b, u] };
            let read = fx.func("read", 0, &inputs, unit, [].into());
            let names = if adjacent { [offset, len, checked] } else { [offset, checked, len] };
            fx.set_param_names(read, &names.map(Some));
            let owner = fx.func("caller", 0, &[], unit, [].into());
            fx.finish();
            let mut body = Bb::new();
            body.body_edition(Edition::E2024);
            body.blaze_edition(blaze.then_some(edition::BlazeEdition::Blaze2026_11));
            let callee = body.path(&["read"]);
            let x = body.int(Some(IntSuffix::Uint(UintTy::Usize)));
            let y = body.int(Some(IntSuffix::Uint(UintTy::Usize)));
            let flag = body.bool();
            let ids = if reorder { [flag, y, x] } else if adjacent { [x, y, flag] } else { [x, flag, y] };
            let root = body.call(callee, &ids);
            let specs = [
                CallArgSpec { expr: x, label: labeled.then_some(offset), span_start: Some(1) },
                CallArgSpec { expr: y, label: labeled.then_some(len), span_start: Some(2) },
                CallArgSpec { expr: flag, label: reorder.then_some(checked), span_start: Some(3) },
            ];
            let mut cx = crate::InferCtx::analysis_in(alloc);
            let (out, report) = crate::check_with_named_args(
                &body.view(owner, root), &fx, &mut cx, &Needs::new_in(alloc), &specs, alloc,
            )?;
            let report = LinearGuard::new(report, |v| v.drop_with(alloc));
            let fixes = &report.fixes;
            let crate::Outcome::Done(result) = out else { return Err(CheckError::Malformed(Malformed::HoleInAnswer)) };
            if blaze && adjacent && !labeled {
                let [diag] = result.diags.as_slice() else { return Err(CheckError::Malformed(Malformed::Expr(root))) };
                assert_eq!(diag.code, DiagCode::AdjacentSameTypePositionalArgs);
                assert_eq!(diag.name, Some(offset));
                assert!(diag.found.is_some());
                assert_eq!(fixes.as_slice(), &[
                    NamedArgFix { expr: x, span_start: 1, name: offset },
                    NamedArgFix { expr: y, span_start: 2, name: len },
                    NamedArgFix { expr: flag, span_start: 3, name: checked },
                ]);
                for (fix, spelling, expected) in [
                    (fixes.first(), "offset", "offset: "), (fixes.get(1), "len", "len: "),
                    (fixes.last(), "checked", "checked: "),
                ] {
                    let insertion = fix.and_then(|f| f.insertion(spelling)).ok_or(CheckError::Malformed(Malformed::Expr(root)))?;
                    assert_eq!(std::format!("{insertion}"), expected);
                }
            } else if labeled && !reorder {
                let [diag] = result.diags.as_slice() else { return Err(CheckError::Malformed(Malformed::Expr(root))) };
                assert_eq!(diag.code, if blaze { DiagCode::PositionalAfterNamedArg } else { DiagCode::UnknownArgLabel });
                assert!(fixes.is_empty());
            } else {
                assert!(result.diags.is_empty(), "{:?}", result.diags);
                assert!(fixes.is_empty());
            }
        }
        Ok(())
    }
}
