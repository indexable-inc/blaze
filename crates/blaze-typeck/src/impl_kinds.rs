//! The kind of each of an impl's generics, read from its header: what the variable that
//! instantiates it at a use must be (walk list-AJ, P1).
//!
//! The rule: the Reference, "Generic parameters": a const parameter's argument is a const
//! ("Const parameters may be used anywhere a const item may be used ... as a const argument"),
//! never a type; "Array types": `[T; N]` takes a const `N`. And "Implementations", "Generic
//! Implementations": "Generic parameters constrain an implementation if the parameter appears
//! at least once in one of: the implemented trait, if it has one; the implementing type", or
//! as an associated type's value when the trait's projection names it. So the header (self
//! type, trait arguments, associated type values) names every constrained parameter, and a
//! const one appears there as `PNode::ConstParam(i)`. A const parameter named only in the
//! where-clauses is unconstrained (E0207) and gets a type variable here: its uses in the
//! where-clauses then fail by the sort check, never silently.
//!
//! This mirrors the solver's `coherence::fresh_for` (blaze-solve), which works over solver
//! terms; the checker's instance path (`instance::unify_header`) needs the same over its
//! portable table.

use blaze_own::blaze_int::idx;
use blaze_own::Alloc;
use blaze_own::cap::Vec;
use crate::zir::Guarded;

use crate::error::{CheckError, Limit, Malformed};
use crate::portable::{PNode, PTy};
use crate::ty::VarKind;
use crate::world::ImplHeader;

/// Most nodes walked in one header (rule 18): a header past it is refused by name.
const MAX_STEPS: u32 = 1 << 16;

/// The kind of the variable for each of `h`'s generics, in order: `VarKind::Const` for one
/// the header names as `PNode::ConstParam(i)`, `VarKind::Ty` for the rest.
///
/// A work list over the header's nodes (no recursion): every node with children pushes them,
/// leaves stop. A `ConstParam(i)` with `i` past `h.generics` is malformed: `Malformed::Sort`
/// on that node.
pub(crate) fn impl_var_kinds<'a>(h: &ImplHeader<'_>, alloc: Alloc<'a>) -> Result<Guarded<'a, Vec<VarKind>>, CheckError> {
    let check = |node: PTy, done: u32, pending: usize| -> Result<(), CheckError> {
        let steps = done.saturating_add(u32::try_from(pending).unwrap_or(u32::MAX));
        if steps > MAX_STEPS {
            return Err(CheckError::Limit(Limit::ImplVarKindSteps { node, steps, limit: MAX_STEPS }));
        }
        Ok(())
    };
    check(h.self_ty, h.generics, 0)?;
    let mut kinds = Guarded::new(Vec::new(), alloc);
    let mut type_params = crate::scratch_vec(alloc);
    with alloc = alloc {
        kinds.value_mut().try_resize(idx(h.generics), VarKind::Ty).map_err(crate::error::table_alloc)?;
        type_params.try_resize(idx(h.generics), false).map_err(crate::error::table_alloc)?;
    }
    let mut work = crate::scratch_vec(alloc);
    let push = |work: &mut blaze_own::cap::Vec<PTy>, t| {
        with alloc = alloc { work.try_push(t).map_err(|r| crate::error::table_alloc(r.why)) }
    };
    push(&mut work, h.self_ty)?;
    let args = h.types.list(h.trait_args.list())?;
    check(h.self_ty, 1, args.len())?;
    with alloc = alloc { work.try_extend_from_slice(args).map_err(crate::error::table_alloc)?; }
    // The self type and trait arguments first, then the associated types' values: a value is
    // over the impl's generics THEN the associated type's own (a generic associated type, or
    // a trait fn's `impl Trait` whose fn has its own const parameter), so there a
    // `ConstParam(i)` past the impl's generics is that own parameter, no impl variable.
    let mut from_assoc = false;
    let mut steps: u32 = 0;
    loop {
        let Some(t) = work.pop() else {
            if from_assoc {
                break;
            }
            from_assoc = true;
            check(h.self_ty, steps, h.assoc_types.len())?;
            for &(_, t) in h.assoc_types {
                push(&mut work, t)?;
            }
            continue;
        };
        steps += 1;
        if steps > MAX_STEPS {
            return Err(CheckError::Limit(Limit::ImplVarKindSteps { node: t, steps, limit: MAX_STEPS }));
        }
        let extend = |work: &mut blaze_own::cap::Vec<PTy>, args: &[PTy]| -> Result<(), CheckError> {
            check(t, steps, work.len().saturating_add(args.len()))?;
            with alloc = alloc { work.try_extend_from_slice(args).map_err(crate::error::table_alloc)?; }
            Ok(())
        };
        match h.types.node(t)? {
            PNode::Param(i) => match type_params.get_mut(idx(i)) {
                Some(seen) if kinds.get(idx(i)) == Some(&VarKind::Ty) => *seen = true,
                None if from_assoc => {}
                Some(_) | None => return Err(CheckError::Malformed(Malformed::Sort { node: t.0 })),
            },
            PNode::ConstParam(i) => match kinds.value_mut().get_mut(idx(i)) {
                Some(k) if type_params.get(idx(i)) == Some(&false) => *k = VarKind::Const,
                Some(_) => return Err(CheckError::Malformed(Malformed::Sort { node: t.0 })),
                None if from_assoc => {}
                None => return Err(CheckError::Malformed(Malformed::Sort { node: t.0 })),
            },
            PNode::Tuple(l)
            | PNode::Record(_, l)
            | PNode::Union(l)
            | PNode::Adt(_, l)
            | PNode::FnDef(_, l)
            | PNode::FnPtr(l, _)
            | PNode::Opaque(_, l)
            | PNode::Dynamic(l)
            | PNode::ExTrait(_, l)
            | PNode::Alias { args: l, .. }
            | PNode::Closure { args: l, .. }
            | PNode::Coroutine { args: l, .. } => extend(&mut work, h.types.list(l)?)?,
            PNode::Ref(_, p) | PNode::OutRef(p) | PNode::Ptr(_, p) | PNode::Slice(p) | PNode::ConstValue { ty: p, .. } => push(&mut work, p)?,
            PNode::Array(e, n) => {
                push(&mut work, e)?;
                push(&mut work, n)?;
            }
            PNode::Pat(b, l) => {
                push(&mut work, b)?;
                extend(&mut work, h.types.list(l)?)?;
            }
            PNode::Future(_, output, interior) => {
                push(&mut work, output)?;
                push(&mut work, interior)?;
            }
            PNode::ExProj { args, term, .. } => {
                extend(&mut work, h.types.list(args)?)?;
                push(&mut work, term)?;
            }
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::Error
            | PNode::ExAuto(_)
            | PNode::Foreign(_)
            | PNode::Infer => {}
        }
    }
    Ok(kinds)
}
