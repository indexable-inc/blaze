//! Declaration variance. Both representations compose positions from the field inward.
//! Keep the first incompatible occurrence as a witness, even when another occurrence
//! later makes the inferred variance invariant.

use blaze_hash::cap::{Map, Set};
use blaze_own::{Alloc, AllocFailure, Vec};
use blaze_ty::Variance;
use blaze_ty::Variance::{Bivariant, Contravariant, Covariant, Invariant};
use blaze_zir::{TypeParamVariance, ZirBodyView};
use blaze_zir::body::{
    BadRow, BodyRange, Bound, Cfg, CfgAnswer, ConstIdx, Edition, Expr, ExprId, Field, FieldPat,
    GenericArg, GenericParam, InferredVariantPat, List, Mutbl, Name, NameIdx, NoModule, Param,
    Pat, PatId, PathIdx, Range, RowIdx, Segment, TyPat, TypeId, TypeRef, Variant, head,
    lower_anon_const_with_extensions,
};
use edition::PackageEdition;

use crate::{AllocationCause, CheckError, u32_to_usize};
use crate::ids::ItemKey;
use crate::portable::PNode;
use crate::world::Adt;
use crate::zir::Guarded;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VarianceViolationReason {
    CovariantParamInContravariantPosition,
    CovariantParamInInvariantPosition,
    ContravariantParamInCovariantPosition,
    ContravariantParamInInvariantPosition,
    ExplicitVarianceRequiresBlazeEdition,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExplicitVarianceError {
    pub param_index: u32,
    pub declared: TypeParamVariance,
    pub observed: Variance,
    /// Flattened declaration order across variants. An edition error has no field.
    pub field_index: Option<u32>,
    pub reason: VarianceViolationReason,
}

/// An incomplete walk must never publish a bivariant result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VarianceInputError {
    Portable(CheckError),
    Zir(BadRow),
    InvalidIndex,
    MissingType,
}

#[must_use]
pub struct ExplicitVarianceReport<'a> {
    /// Type and const slots in portable order (lifetimes erased). Invalid annotations
    /// publish invariant. An unreadable declaration publishes no slots.
    pub variances: Vec<Variance, Alloc<'a>>,
    pub errors: Vec<ExplicitVarianceError, Alloc<'a>>,
    pub input_error: Option<VarianceInputError>,
}

struct Slot {
    declared: TypeParamVariance,
    inferred: Variance,
    witness: Option<(u32, Variance, VarianceViolationReason)>,
}

impl Slot {
    fn new(declared: TypeParamVariance) -> Self {
        Self { declared, inferred: Bivariant, witness: None }
    }

    fn observe(&mut self, field: u32, position: Variance) {
        use VarianceViolationReason::{
            ContravariantParamInCovariantPosition, ContravariantParamInInvariantPosition,
            CovariantParamInContravariantPosition, CovariantParamInInvariantPosition,
        };
        self.inferred = match (self.inferred, position) {
            (Bivariant, x) | (x, Bivariant) => x,
            (Covariant, Covariant) => Covariant,
            (Contravariant, Contravariant) => Contravariant,
            (Invariant, _) | (_, Invariant) | (Covariant, Contravariant)
            | (Contravariant, Covariant) => Invariant,
        };
        let reason = match (self.declared, position) {
            (TypeParamVariance::Covariant, Contravariant) => CovariantParamInContravariantPosition,
            (TypeParamVariance::Covariant, Invariant) => CovariantParamInInvariantPosition,
            (TypeParamVariance::Contravariant, Covariant) => ContravariantParamInCovariantPosition,
            (TypeParamVariance::Contravariant, Invariant) => ContravariantParamInInvariantPosition,
            (TypeParamVariance::Inferred | TypeParamVariance::Invariant, _)
            | (TypeParamVariance::Covariant, Covariant | Bivariant)
            | (TypeParamVariance::Contravariant, Contravariant | Bivariant) => return,
        };
        self.witness.get_or_insert((field, position, reason));
    }
}

enum Stop {
    Alloc(AllocFailure),
    Input(VarianceInputError),
}

impl From<AllocFailure> for Stop {
    fn from(e: AllocFailure) -> Self { Self::Alloc(e) }
}
impl From<BadRow> for Stop {
    fn from(e: BadRow) -> Self { Self::Input(VarianceInputError::Zir(e)) }
}
impl From<CheckError> for Stop {
    fn from(e: CheckError) -> Self { Self::Input(VarianceInputError::Portable(e)) }
}

const BAD_INDEX: Stop = Stop::Input(VarianceInputError::InvalidIndex);

fn check<'a>(
    edition: PackageEdition, alloc: Alloc<'a>,
    walk: impl FnOnce(&mut Vec<Slot, Alloc<'a>>) -> Result<(), Stop>,
) -> Result<ExplicitVarianceReport<'a>, AllocationCause> {
    let mut slots = Vec::new_in(alloc);
    let mut report = ExplicitVarianceReport {
        variances: Vec::new_in(alloc), errors: Vec::new_in(alloc), input_error: None,
    };
    match walk(&mut slots) {
        Err(Stop::Alloc(e)) => return Err(e.into()),
        Err(Stop::Input(e)) => {
            report.input_error = Some(e);
            return Ok(report);
        }
        Ok(()) => {}
    }
    for (param_index, slot) in (0_u32..).zip(slots.iter()) {
        let declared = slot.declared;
        let violation = if declared != TypeParamVariance::Inferred && !edition.allows_explicit_variance() {
            Some((None, slot.inferred, VarianceViolationReason::ExplicitVarianceRequiresBlazeEdition))
        } else {
            slot.witness.map(|(field, position, why)| (Some(field), position, why))
        };
        let published = if let Some((field_index, observed, reason)) = violation {
            report.errors.try_push(ExplicitVarianceError {
                param_index, declared, observed, field_index, reason,
            }).map_err(|r| r.why)?;
            Invariant
        } else {
            match declared {
                TypeParamVariance::Inferred => slot.inferred,
                TypeParamVariance::Covariant => Covariant,
                TypeParamVariance::Contravariant => Contravariant,
                TypeParamVariance::Invariant => Invariant,
            }
        };
        report.variances.try_push(published).map_err(|r| r.why)?;
    }
    Ok(report)
}

fn pointee(mutbl: Mutbl) -> Variance {
    match mutbl {
        Mutbl::Not => Covariant,
        Mutbl::Mut => Invariant,
    }
}

/// Visit an interned node at most once per distinct position across the declaration.
/// In particular, sharing a child in both input and output must visit it twice.
struct Work<'a, T: Copy + Eq + core::hash::Hash> {
    stack: Vec<(T, Variance), Alloc<'a>>,
    seen: Guarded<'a, Set<(T, Variance)>>,
    alloc: Alloc<'a>,
}

impl<'a, T: Copy + Eq + core::hash::Hash> Work<'a, T> {
    fn new(alloc: Alloc<'a>) -> Self {
        Self { stack: Vec::new_in(alloc), seen: Guarded::new(Set::new(), alloc), alloc }
    }

    fn push(&mut self, ty: T, position: Variance) -> Result<(), Stop> {
        let alloc = self.alloc;
        let fresh = with alloc = alloc {
            self.seen.value_mut().try_insert((ty, position))
        }.map_err(|r| r.why)?;
        if fresh {
            self.stack.try_push((ty, position)).map_err(|r| r.why)?;
        }
        Ok(())
    }
}

/// The lookup is indexed by portable argument slot. Return `Variance::Invariant`
/// for any unknown item or argument. Omitted trailing annotations are inferred.
pub fn check_adt_explicit_variance<'a>(
    adt: &Adt<'_>, declared: &[TypeParamVariance], edition: PackageEdition,
    nested_variances: &impl Fn(ItemKey, u32) -> Variance, alloc: Alloc<'a>,
) -> Result<ExplicitVarianceReport<'a>, AllocationCause> {
    check(edition, alloc, |slots| {
        if declared.len() > u32_to_usize(adt.generics) {
            return Err(BAD_INDEX);
        }
        for i in 0..adt.generics {
            let variance = match declared.get(u32_to_usize(i)) {
                Some(&written) => written,
                None => TypeParamVariance::Inferred,
            };
            slots.try_push(Slot::new(variance)).map_err(|r| r.why)?;
        }
        // Prove the flattened column covers exactly the declared fields in order.
        let mut covered = 0_usize;
        for variant in adt.variants {
            let fields = adt.checked_fields(variant)?;
            if !fields.is_empty() && u32_to_usize(variant.fields.start) != covered {
                return Err(BAD_INDEX);
            }
            covered = covered.checked_add(fields.len()).ok_or(BAD_INDEX)?;
        }
        if covered != adt.fields.len() { return Err(BAD_INDEX); }
        let mut work = Work::new(alloc);
        for (index, field) in adt.fields.iter().enumerate() {
            let field_index = u32::try_from(index).map_err(|_| BAD_INDEX)?;
            work.push(field.ty, Covariant)?;
            while let Some((ty, pos)) = work.stack.pop() {
                match adt.types.node(ty)? {
                    PNode::Param(i) => {
                        slots.get_mut(u32_to_usize(i)).ok_or(BAD_INDEX)?.observe(field_index, pos);
                    }
                    PNode::ConstParam(i) => {
                        slots.get_mut(u32_to_usize(i)).ok_or(BAD_INDEX)?.observe(field_index, Invariant);
                    }
                    PNode::Ref(m, t) | PNode::Ptr(m, t) => work.push(t, pos.xform(pointee(m)))?,
                    PNode::Array(elem, len) => {
                        work.push(elem, pos)?;
                        work.push(len, Invariant)?;
                    }
                    PNode::Slice(t) => work.push(t, pos)?,
                    PNode::Pat(base, terms) => {
                        work.push(base, pos)?;
                        for &term in adt.types.list(terms)? { work.push(term, Invariant)?; }
                    }
                    PNode::OutRef(t) | PNode::ConstValue { ty: t, .. } => work.push(t, pos.xform(Invariant))?,
                    PNode::Future(_, output, interior) => {
                        work.push(output, pos)?;
                        work.push(interior, pos.xform(Invariant))?;
                    }
                    PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                        for &t in adt.types.list(l)? { work.push(t, pos)?; }
                    }
                    PNode::FnPtr(l, _) => {
                        let (&output, inputs) = adt.types.list(l)?.split_last()
                            .ok_or(Stop::Input(VarianceInputError::MissingType))?;
                        work.push(output, pos)?;
                        for &t in inputs { work.push(t, pos.xform(Contravariant))?; }
                    }
                    PNode::Adt(item, args) => {
                        for (slot, &t) in (0_u32..).zip(adt.types.list(args)?) {
                            work.push(t, pos.xform(nested_variances(item, slot)))?;
                        }
                    }
                    PNode::ExProj { args, term, .. } => {
                        work.push(term, pos.xform(Invariant))?;
                        for &t in adt.types.list(args)? { work.push(t, pos.xform(Invariant))?; }
                    }
                    PNode::FnDef(_, l) | PNode::Dynamic(l) | PNode::Opaque(_, l) | PNode::ExTrait(_, l)
                    | PNode::Closure { args: l, .. } | PNode::Coroutine { args: l, .. }
                    | PNode::Alias { args: l, .. } => {
                        for &t in adt.types.list(l)? { work.push(t, pos.xform(Invariant))?; }
                    }
                    PNode::Infer | PNode::Error => return Err(Stop::Input(VarianceInputError::MissingType)),
                    PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
                    | PNode::Str | PNode::Never | PNode::ExAuto(_)
                    | PNode::Foreign(_) => {}
                }
            }
        }
        Ok(())
    })
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Zir {
    Ty(TypeId),
    Pattern(PatId),
    Predicate(RowIdx),
    Const(ConstIdx),
    Args(List),
    Bounds(List),
}

struct Declaration<'a> {
    // Type occurrences inherit their position. Const occurrences always require equality.
    names: Guarded<'a, Map<u64, (usize, Variance)>>,
    work: Work<'a, Zir>,
    next_field: u32,
    edition: PackageEdition,
}

struct NoCfg;
impl Cfg for NoCfg {
    fn atom(&mut self, _: &str, _: Option<&str>) -> CfgAnswer { CfgAnswer::Need }
}

impl Declaration<'_> {
    fn observe(
        &self, view: &ZirBodyView<'_>, slots: &mut [Slot], name: NameIdx, pos: Variance,
    ) -> Result<(), Stop> {
        if let Some(&(i, occurrence)) = self.names.get(&view.name(name)?) {
            slots.get_mut(i).ok_or(BAD_INDEX)?.observe(self.next_field, pos.xform(occurrence));
        }
        Ok(())
    }

    /// Signatures store anonymous constants and predicates as ranges. Lower each separately
    /// so path heads in expressions count, but literal contents and comments do not.
    fn expression(
        &self, view: &ZirBodyView<'_>, slots: &mut [Slot], source: BodyRange,
    ) -> Result<(), Stop> {
        let text = view.text_at(source).map_err(|_| BAD_INDEX)?.trim();
        // Avoid a second lowering for the common bare parameter and decimal lengths.
        if !text.is_empty() && text.bytes().all(|b| b.is_ascii_digit()) {
            return Ok(());
        }
        if text.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            && let Some(&(i, _)) = self.names.get(&Name::of(text).0)
        {
            slots.get_mut(i).ok_or(BAD_INDEX)?.observe(self.next_field, Invariant);
            return Ok(());
        }
        let raw = u8::try_from(view.head_opt(head::EDITION).ok_or(BAD_INDEX)?).map_err(|_| BAD_INDEX)?;
        let syntax = Edition::from_byte(raw).ok_or(BAD_INDEX)?;
        let alloc = self.work.alloc;
        let mut pending = Vec::new_in(alloc);
        let end = u32::try_from(text.len()).map_err(|_| BAD_INDEX)?;
        pending.try_push(Range::new(0, end)).map_err(|r| r.why)?;
        while let Some(range) = pending.pop() {
            let body = lower_anon_const_with_extensions(
                text, range, syntax, self.edition.default_extensions(), &mut NoCfg, &mut NoModule, alloc,
            ).map_err(|_| Stop::Input(VarianceInputError::MissingType))?;
            let expr = body.view();
            if expr.body().is_none() || !expr.diags.is_empty() || !expr.unhandled.is_empty() {
                return Err(Stop::Input(VarianceInputError::MissingType));
            }
            for (i, _) in (0_u32..).zip(expr.exprs) {
                if matches!(expr.expr(ExprId(i))?, Expr::MacroCall { .. } | Expr::Missing) {
                    return Err(Stop::Input(VarianceInputError::MissingType));
                }
            }
            for (i, _) in (0_u32..).zip(expr.paths) {
                let path = expr.path(PathIdx(i))?;
                if !path.absolute && let Some(&row) = expr.segments(path)?.first()
                    && let Some(name) = Segment::decode(row)?.name
                {
                    self.observe(&expr, slots, name, Invariant)?;
                }
            }
            for nested in expr.consts() {
                let child = nested.raw();
                if child.start < range.start || child.end > range.end || child == range {
                    return Err(BAD_INDEX);
                }
                pending.try_push(child).map_err(|r| r.why)?;
            }
        }
        Ok(())
    }

    fn fields(
        &mut self, view: &ZirBodyView<'_>, slots: &mut [Slot], fields: List,
    ) -> Result<(), Stop> {
        for &row in view.rows(fields)? {
            self.work.push(Zir::Ty(Field::decode(row)?.ty), Covariant)?;
            while let Some((item, pos)) = self.work.stack.pop() {
                match item {
                    Zir::Ty(id) => self.ty(view, slots, view.ty(id)?, pos)?,
                    Zir::Pattern(id) => self.pattern(view, slots, view.pat(id)?)?,
                    Zir::Predicate(id) => self.expression(view, slots, view.refinement_pred(id)?.pred)?,
                    Zir::Const(id) => self.expression(view, slots, view.const_range(id)?)?,
                    Zir::Args(args) => {
                        for &arg in view.rows(args)? {
                            match GenericArg::decode(arg)? {
                                GenericArg::Type(t) => self.work.push(Zir::Ty(t), pos)?,
                                GenericArg::AssocType { args, ty, .. } => {
                                    self.work.push(Zir::Args(args), pos)?;
                                    self.work.push(Zir::Ty(ty), pos)?;
                                }
                                GenericArg::AssocBound { args, bounds, .. } => {
                                    self.work.push(Zir::Args(args), pos)?;
                                    self.work.push(Zir::Bounds(bounds), pos)?;
                                }
                                GenericArg::AssocConst { args, value, .. } => {
                                    self.work.push(Zir::Args(args), pos)?;
                                    self.work.push(Zir::Const(value), Invariant)?;
                                }
                                GenericArg::Const(c) => self.work.push(Zir::Const(c), Invariant)?,
                                GenericArg::Lifetime(_) => {}
                            }
                        }
                    }
                    Zir::Bounds(bounds) => {
                        for &bound in view.rows(bounds)? {
                            match Bound::decode(bound)? {
                                Bound::Trait { ty, .. } => self.work.push(Zir::Ty(ty), pos)?,
                                Bound::Use(ids) => {
                                    for &id in view.ids(ids)? { self.observe(view, slots, NameIdx(id), pos)?; }
                                }
                                Bound::Lifetime(_) => {}
                            }
                        }
                    }
                }
            }
            self.next_field = self.next_field.checked_add(1).ok_or(BAD_INDEX)?;
        }
        Ok(())
    }

    fn pattern(
        &mut self, view: &ZirBodyView<'_>, slots: &mut [Slot], pat: Pat,
    ) -> Result<(), Stop> {
        use InferredVariantPat::{Struct, Tuple, Unit};
        if let Pat::Path(path) | Pat::TupleStruct { path, .. } | Pat::Struct { path, .. } = pat {
            self.ty(view, slots, TypeRef::Path(path), Invariant)?;
        }
        match pat {
            Pat::Bind { name, sub, ty, .. } => {
                // A bare constant name can still be unresolved in a signature.
                self.observe(view, slots, name, Invariant)?;
                if let Some(t) = ty { self.work.push(Zir::Ty(t), Invariant)?; }
                if let Some(p) = sub { self.work.push(Zir::Pattern(p), Invariant)?; }
            }
            Pat::Range { lo, hi, .. } => {
                for p in lo.into_iter().chain(hi) { self.work.push(Zir::Pattern(p), Invariant)?; }
            }
            Pat::Ref { inner, .. } | Pat::Box(inner) => self.work.push(Zir::Pattern(inner), Invariant)?,
            Pat::Tuple { elems, .. } | Pat::TupleStruct { elems, .. } | Pat::Slice { elems, .. }
            | Pat::Or { alts: elems } | Pat::InferredVariant { kind: Tuple { elems, .. }, .. } => {
                for &id in view.ids(elems)? { self.work.push(Zir::Pattern(PatId(id)), Invariant)?; }
            }
            Pat::Struct { fields, .. } | Pat::Record { fields, .. }
            | Pat::InferredVariant { kind: Struct { fields, .. }, .. } => {
                for &row in view.rows(fields)? {
                    self.work.push(Zir::Pattern(FieldPat::decode(row)?.pat), Invariant)?;
                }
            }
            Pat::Missing | Pat::MacroCall { .. } => return Err(Stop::Input(VarianceInputError::MissingType)),
            Pat::Path(_) | Pat::Wild | Pat::Lit(_) | Pat::NegLit(_) | Pat::Rest
            | Pat::InferredVariant { kind: Unit, .. } | Pat::Regex { .. } => {}
        }
        Ok(())
    }

    fn ty(
        &mut self, view: &ZirBodyView<'_>, slots: &mut [Slot], ty: TypeRef, pos: Variance,
    ) -> Result<(), Stop> {
        use Zir::Ty;
        match ty {
            TypeRef::Path(id) => {
                let path = view.path(id)?;
                let segments = view.segments(path)?;
                for (i, &row) in segments.iter().enumerate() {
                    let s = Segment::decode(row)?;
                    // Only a relative path head can name a local parameter. In T::Assoc
                    // and <T as Trait>::Assoc the projection is opaque to this view.
                    if i == 0 && !path.absolute {
                        if let Some(name) = s.name {
                            self.observe(view, slots, name, if segments.len() == 1 { pos } else { Invariant })?;
                        }
                    }
                    if s.args.len != 0 { self.work.push(Zir::Args(s.args), Invariant)?; }
                    if let Some(t) = s.ty { self.work.push(Ty(t), Invariant)?; }
                    if let Some(t) = s.trait_ { self.work.push(Ty(t), Invariant)?; }
                }
            }
            TypeRef::Ref { mutbl, inner, .. } | TypeRef::Ptr { mutbl, inner } => {
                self.work.push(Ty(inner), pos.xform(pointee(mutbl)))?;
            }
            TypeRef::OutRef { inner, .. } => self.work.push(Ty(inner), Invariant)?,
            TypeRef::Tuple(ids) | TypeRef::Union(ids) => {
                for &id in view.ids(ids)? { self.work.push(Ty(TypeId(id)), pos)?; }
            }
            TypeRef::Record(fields) => {
                for &row in view.rows(fields)? { self.work.push(Ty(Field::decode(row)?.ty), pos)?; }
            }
            TypeRef::Array { elem, len } => {
                self.work.push(Ty(elem), pos)?;
                self.work.push(Zir::Const(len), Invariant)?;
            }
            TypeRef::Slice(t) | TypeRef::For { inner: t, .. }
            | TypeRef::InRegion { ty: t, .. } => self.work.push(Ty(t), pos)?,
            TypeRef::Pat { base, pat } => {
                self.work.push(Ty(base), pos)?;
                match pat {
                    TyPat::Of(id) => self.work.push(Zir::Pattern(id), Invariant)?,
                    TyPat::In(id) => self.work.push(Zir::Const(id), Invariant)?,
                    TyPat::NotNull => {}
                }
            }
            TypeRef::Refined { base, pred } => {
                self.work.push(Ty(base), pos)?;
                self.work.push(Zir::Predicate(pred), Invariant)?;
            }
            TypeRef::FnPtr { params, ret, .. } => {
                if let Some(t) = ret { self.work.push(Ty(t), pos)?; }
                for &param in view.rows(params)? {
                    let param = Param::decode(param)?;
                    if let Some(t) = param.ty {
                        self.work.push(Ty(t), pos.xform(Contravariant))?;
                    } else if !param.variadic {
                        return Err(Stop::Input(VarianceInputError::MissingType));
                    }
                }
            }
            TypeRef::Dyn(l) | TypeRef::Impl(l) => self.work.push(Zir::Bounds(l), Invariant)?,
            TypeRef::Never => {}
            TypeRef::Infer | TypeRef::Macro(_) | TypeRef::Error => {
                return Err(Stop::Input(VarianceInputError::MissingType));
            }
        }
        Ok(())
    }
}

/// Check a lowered ADT signature. ZIR has no resolved item keys, so nested
/// nominal arguments are invariant here. Use the portable entry point once resolved.
pub fn check_zir_explicit_variance<'a>(
    view: &ZirBodyView<'_>, edition: PackageEdition, alloc: Alloc<'a>,
) -> Result<ExplicitVarianceReport<'a>, AllocationCause> {
    check(edition, alloc, |slots| {
        let mut decl = Declaration {
            names: Guarded::new(Map::new(), alloc), work: Work::new(alloc), next_field: 0, edition,
        };
        let params = view.list(head::GENERICS);
        for (offset, &row) in (0_u32..).zip(view.rows(params)?) {
            let (name, variance, occurrence) = match GenericParam::decode(row)? {
                GenericParam::Lifetime { .. } => continue,
                GenericParam::Const { name, .. } => (name, TypeParamVariance::Inferred, Invariant),
                GenericParam::Type { name, .. } => {
                    let id = RowIdx(params.start.checked_add(offset).ok_or(BAD_INDEX)?);
                    (name, view.generic_param_variance(id).ok_or(BAD_INDEX)?, Covariant)
                }
            };
            let hash = view.name(name)?;
            let previous = with alloc = alloc {
                decl.names.value_mut().try_insert(hash, (slots.len(), occurrence))
            }.map_err(|r| r.why)?;
            if previous.is_some() { return Err(BAD_INDEX); }
            slots.try_push(Slot::new(variance)).map_err(|r| r.why)?;
        }
        let fields = view.list(head::FIELDS);
        if view.head_opt(head::SHAPE).is_some() {
            decl.fields(view, slots.as_mut_slice(), fields)?;
        } else {
            for &variant in view.rows(fields)? {
                decl.fields(view, slots.as_mut_slice(), Variant::decode(variant)?.fields)?;
            }
        }
        Ok(())
    })
}

#[cfg(test)]
mod tests {
    use super::{
        ExplicitVarianceError, NoCfg, VarianceInputError, VarianceViolationReason, check_adt_explicit_variance,
        check_zir_explicit_variance,
    };
    use blaze_own::testing::heap;
    use blaze_ty::Variance::{Bivariant, Contravariant, Covariant, Invariant};
    use blaze_zir::TypeParamVariance;
    use blaze_zir::body::{Edition, Mutbl, lower_signature_with_extensions};
    use edition::PackageEdition;
    use crate::fixture::Fx;
    use crate::ids::{FnPtrHeader, ItemKey, UintTy};
    use crate::portable::PNode;

    const BLAZE: PackageEdition = PackageEdition::BLAZE_DEFAULT;

    #[test]
    fn zir_composes_positions_and_publishes_the_declared_contract() -> Result<(), &'static str> {
        let alloc = heap().alloc();
        for (source, expected) in [
            ("struct S<out T>(T);", Covariant),
            ("struct S<out T>(&T, *const T, [T; 3], &[T], (T, u8));", Covariant),
            ("struct S<out T> { field: T | u32 }", Covariant),
            ("struct S<out T>(fn(fn(T)));", Covariant),
            ("struct S<in T>(fn(T));", Contravariant),
            ("struct S<inv T>(T);", Invariant),
            ("struct S<inv T>;", Invariant),
            ("struct S<out T>;", Covariant),
            ("struct S<in T>;", Contravariant),
            ("struct S<T>;", Bivariant),
            ("struct S<T>(fn(T) -> T);", Invariant),
            ("struct S<T>(fn(T));", Contravariant),
            ("struct Buf<const N: usize>([u8; N]);", Invariant),
            ("struct Buf<const N: usize>([u8; N + 1]);", Invariant),
            ("struct Buf<const N: usize>([u8; 1 /* N */]);", Bivariant),
            ("struct Bound<const N: usize>(usize is 0..=N);", Invariant),
            ("struct Bound<const N: usize>(usize is where self <= N);", Invariant),
            ("struct Bound<const N: usize>(usize is where self <= 1 /* N */);", Bivariant),
        ] {
            let sig = lower_signature_with_extensions(
                source, Edition::E2024, BLAZE.default_extensions(), &mut NoCfg, alloc,
            ).map_err(|_| "lower valid signature")?;
            let report = check_zir_explicit_variance(&sig.view(), BLAZE, alloc).map_err(|_| "allocation")?;
            assert_eq!(report.input_error, None, "{source}");
            assert!(report.errors.is_empty(), "{source}");
            assert_eq!(report.variances.as_slice(), &[expected], "{source}");
        }
        Ok(())
    }

    #[test]
    fn zir_rejects_unsound_uses_with_the_field_witness() -> Result<(), &'static str> {
        use VarianceViolationReason::{
            ContravariantParamInCovariantPosition, ContravariantParamInInvariantPosition,
            CovariantParamInContravariantPosition, CovariantParamInInvariantPosition,
        };
        let alloc = heap().alloc();
        for (source, field, reason) in [
            ("struct S<out T>(&mut T);", 0, CovariantParamInInvariantPosition),
            ("struct S<out T>(*mut T);", 0, CovariantParamInInvariantPosition),
            ("struct S<out T>(fn(T));", 0, CovariantParamInContravariantPosition),
            ("struct S<in T>(T);", 0, ContravariantParamInCovariantPosition),
            ("struct S<in T>(fn() -> T);", 0, ContravariantParamInCovariantPosition),
            ("struct S<in T>(fn(&mut T));", 0, ContravariantParamInInvariantPosition),
            ("struct S<out T>(Unknown<T>);", 0, CovariantParamInInvariantPosition),
            ("enum E<out T> { A(T), B(u8, fn(T)) }", 2, CovariantParamInContravariantPosition),
        ] {
            let sig = lower_signature_with_extensions(
                source, Edition::E2024, BLAZE.default_extensions(), &mut NoCfg, alloc,
            ).map_err(|_| "lower invalid signature")?;
            let report = check_zir_explicit_variance(&sig.view(), BLAZE, alloc).map_err(|_| "allocation")?;
            assert_eq!(report.input_error, None, "{source}");
            let [error] = report.errors.as_slice() else { return Err(source) };
            assert_eq!(error.reason, reason, "{source}");
            assert_eq!(error.field_index, Some(field), "{source}");
            assert_eq!(report.variances.as_slice(), &[Invariant]);
        }
        Ok(())
    }

    #[test]
    fn rust_rejects_even_unused_annotations_but_infers_ordinary_parameters() -> Result<(), &'static str> {
        let alloc = heap().alloc();
        let sig = lower_signature_with_extensions(
            "struct S<'a, T, out U, in V, inv W>(&'a T);",
            Edition::E2024, BLAZE.default_extensions(), &mut NoCfg, alloc,
        ).map_err(|_| "lower mixed signature")?;
        let report = check_zir_explicit_variance(&sig.view(), PackageEdition::DEFAULT, alloc)
            .map_err(|_| "allocation")?;
        assert_eq!(report.variances.as_slice(), &[Covariant, Invariant, Invariant, Invariant]);
        assert_eq!(report.errors.len(), 3);
        for (index, error) in (1_u32..).zip(report.errors.iter()) {
            assert_eq!(error.param_index, index);
            assert_eq!(error.reason, VarianceViolationReason::ExplicitVarianceRequiresBlazeEdition);
            assert_eq!(error.field_index, None);
        }
        Ok(())
    }

    #[test]
    fn portable_array_lengths_require_valid_invariant_const_slots() -> Result<(), &'static str> {
        let mut fx = Fx::new();
        let elem = fx.ty(PNode::Uint(UintTy::U8));
        let len = fx.ty(PNode::ConstParam(0));
        let array = fx.ty(PNode::Array(elem, len));
        let buf = fx.strukt("Buf", 1, &[("field", array)]);
        let bad = fx.strukt("Bad", 0, &[("field", array)]);
        fx.finish();
        let alloc = heap().alloc();
        let adt = fx.adt_of(buf).ok_or("missing Buf")?;
        let report = check_adt_explicit_variance(&adt, &[], BLAZE, &|_, _| Covariant, alloc)
            .map_err(|_| "allocation")?;
        assert_eq!(report.input_error, None);
        assert_eq!(report.variances.as_slice(), &[Invariant]);
        let adt = fx.adt_of(bad).ok_or("missing Bad")?;
        let report = check_adt_explicit_variance(&adt, &[], BLAZE, &|_, _| Covariant, alloc)
            .map_err(|_| "allocation")?;
        assert_eq!(report.input_error, Some(VarianceInputError::InvalidIndex));
        assert!(report.variances.is_empty());
        Ok(())
    }

    #[test]
    fn portable_refinements_require_complete_fields_and_invariant_terms() -> Result<(), &'static str> {
        let mut fx = Fx::new();
        let base = fx.ty(PNode::Uint(UintTy::Usize));
        let lo = fx.ty(PNode::ConstValue { ty: base, bits: 0 });
        let hi = fx.ty(PNode::ConstParam(0));
        let bounds = fx.list(&[lo, hi]);
        let refined = fx.ty(PNode::Pat(base, bounds));
        let key = fx.strukt("Bound", 1, &[("field", refined)]);
        fx.finish();
        let mut adt = fx.adt_of(key).ok_or("missing Bound")?;
        let alloc = heap().alloc();
        let report = check_adt_explicit_variance(&adt, &[], BLAZE, &|_, _| Covariant, alloc)
            .map_err(|_| "allocation")?;
        assert_eq!(report.input_error, None);
        assert_eq!(report.variances.as_slice(), &[Invariant]);
        adt.fields = &[];
        let truncated = check_adt_explicit_variance(&adt, &[], BLAZE, &|_, _| Covariant, alloc)
            .map_err(|_| "allocation")?;
        assert!(matches!(truncated.input_error, Some(VarianceInputError::Portable(_))));
        assert!(truncated.variances.is_empty());
        Ok(())
    }

    #[test]
    fn malformed_portable_parameter_cannot_publish_an_unused_slot() -> Result<(), &'static str> {
        let mut fx = Fx::new();
        let invalid = fx.ty(PNode::Param(1));
        let key = fx.strukt("Bad", 1, &[("field", invalid)]);
        fx.finish();
        let adt = fx.adt_of(key).ok_or("missing Bad")?;
        let report = check_adt_explicit_variance(
            &adt, &[TypeParamVariance::Covariant], BLAZE, &|_, _| Invariant, heap().alloc(),
        ).map_err(|_| "allocation")?;
        assert_eq!(report.input_error, Some(VarianceInputError::InvalidIndex));
        assert!(report.variances.is_empty());
        Ok(())
    }

    #[test]
    fn portable_uses_resolved_nested_slots_and_visits_shared_nodes_in_both_positions() -> Result<(), &'static str> {
        let mut fx = Fx::new();
        let t = fx.ty(PNode::Param(0));
        let u = fx.ty(PNode::Param(1));
        let v = fx.ty(PNode::Param(2));
        let unit_list = fx.list(&[]);
        let unit = fx.ty(PNode::Tuple(unit_list));
        let inner = ItemKey(700);
        let nested = fx.adt(inner, &[t, u]);
        let inputs = fx.list(&[nested, unit]);
        let f = fx.ty(PNode::FnPtr(inputs, FnPtrHeader::RUST));
        let m = fx.ty(PNode::Ref(Mutbl::Mut, v));
        let key = fx.strukt("Outer", 3, &[("callback", f), ("also", u), ("borrow", m)]);
        fx.finish();
        let adt = fx.adt_of(key).ok_or("missing Outer")?;
        let lookup = |item, slot| {
            assert_eq!(item, inner);
            if slot == 0 { Contravariant } else { Covariant }
        };
        let alloc = heap().alloc();
        let inferred = check_adt_explicit_variance(&adt, &[], BLAZE, &lookup, alloc)
            .map_err(|_| "allocation")?;
        assert_eq!(inferred.variances.as_slice(), &[Covariant, Invariant, Invariant]);
        let declared = [TypeParamVariance::Covariant, TypeParamVariance::Contravariant, TypeParamVariance::Invariant];
        let report = check_adt_explicit_variance(&adt, &declared, BLAZE, &lookup, alloc)
            .map_err(|_| "allocation")?;
        assert_eq!(report.errors.as_slice(), &[ExplicitVarianceError {
            param_index: 1, declared: TypeParamVariance::Contravariant, observed: Covariant,
            field_index: Some(1), reason: VarianceViolationReason::ContravariantParamInCovariantPosition,
        }]);
        Ok(())
    }
}
