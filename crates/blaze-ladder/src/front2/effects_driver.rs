//! Front-end driver for `blaze-effects` (`docs/v2/plan/design/effect-check.md`).
//!
//! Bridges [`blaze_typeck`] (`BodyView`, `Checked`, `PTys`, `PNode`) and [`super::heads::FnHead`]
//! effect summaries to [`blaze_effects`]:
//! - [`CheckedEffectFacts`]: implements [`blaze_effects::facts::EffectFacts`] over a body's
//!   portable type table and a sans-IO [`EffectProvider`], mapping `#[blaze::pure]`,
//!   `#[blaze::noalloc]`, `#[blaze::nopanic]`, `#[blaze::nonblocking]`, and `#[blaze::expect(..)]`
//!   on both the owner function (`FnHead::effects`) and generic type parameters
//!   (`FnHead::effect_type_params`, resolved through `FnHead::inputs[arg] -> PNode::Param(ix)`).
//! - [`check_body_effects`]: fast-paths unmarked bodies with no bounded callees at zero scan cost,
//!   reports malformed attributes without silent fallback (rule 3), and otherwise scans, solves
//!   SCCs bottom-up, judges declared rows and bounded call arguments, and formats crisp findings
//!   with full witness chains down to the primitive effect site.
#![blaze::sans_io]

use core::fmt::{self, Write};

use blaze_body::{Callee, Place, Span, Verified};
use blaze_effects::check::{
    ArgViolation, Declared, Step, Violation, chain, check_bound_args, check_declared, judge,
};
use blaze_effects::facts::{Answer, EffectFacts, RowFrom, Shape, StaticKind, Target, Unseen};
use blaze_effects::marks::{ItemRow, MarkError};
use blaze_effects::scan::{BoundArg, Cause, Op, ScanError, scan};
use blaze_effects::solve::{Known, SolveError, Solver, Source, Summary};
use blaze_effects::{EffectError, EffectSet};
use blaze_own::{AString, AVec, Alloc, String, Vec};
use blaze_typeck::{BodyView, Checked, FnPtrHeader, ItemKey, List, PNode, PTy, PTys};

/// Maximum wrapper indirections (`PNode::Pat`, `PNode::Ref`, `PNode::Param`) peeled in one type
/// lookup so cyclic or pathological type tables stay bounded (rule 18).
const MAX_TYPE_UNWRAP_DEPTH: usize = 16;

/// Effect contract summary extracted from one function's [`FnHead`](super::heads::FnHead).
///
/// Carries the owner function's own effect declaration (`FnHead::effects`) and the effect bounds
/// placed on its generic type parameters (`FnHead::effect_type_params`), together with the
/// signature's input parameter types (`FnHead::inputs`) so [`EffectFacts::bound`] can resolve call
/// argument `arg` to `PNode::Param(ix)` and look up `ix` in `param_effects`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FnEffectSummary<'a> {
    /// Declared effect row on the function item itself (`FnHead::effects`).
    pub(crate) declared: ItemRow,
    /// Effect bounds declared on generic type parameters `(param_index, row)`
    /// (`FnHead::effect_type_params`).
    pub(crate) param_effects: &'a [(u32, ItemRow)],
    /// Input parameter types from `FnHead::inputs` in call argument order.
    pub(crate) inputs: &'a [PTy],
    /// Portable type table indexed by `inputs`.
    pub(crate) input_tys: PTys<'a>,
}

impl<'a> FnEffectSummary<'a> {
    /// An unmarked summary with no generic parameter effect bounds.
    pub(crate) const fn unmarked(inputs: &'a [PTy], input_tys: PTys<'a>) -> Self {
        Self { declared: ItemRow::Unmarked, param_effects: &[], inputs, input_tys }
    }

    /// Whether any generic type parameter on this function declares an effect bound (or a
    /// malformed effect attribute).
    pub(crate) fn has_param_bounds(&self) -> bool {
        !self.param_effects.is_empty()
    }

    /// The effect row declared on generic type parameter `param_ix`, or [`ItemRow::Unmarked`] if
    /// none was written.
    pub(crate) fn param_row(&self, param_ix: u32) -> ItemRow {
        for &(ix, row) in self.param_effects {
            if ix == param_ix {
                return row;
            }
        }
        ItemRow::Unmarked
    }

    /// Returns the first malformed attribute on any generic type parameter, if any.
    pub(crate) fn first_malformed_param(&self) -> Option<MarkError> {
        for &(_, row) in self.param_effects {
            if let ItemRow::Malformed(err) = row {
                return Some(err);
            }
        }
        None
    }

    /// Resolves call argument `arg` through `inputs[arg] -> PNode::Param(ix)` and returns the
    /// effect upper bound demanded of values passed at that position.
    pub(crate) fn arg_bound(&self, arg: u32, callee: ItemKey) -> Result<Option<EffectSet>, EffectDriverError> {
        if self.param_effects.is_empty() {
            return Ok(None);
        }
        let Some(arg_ix) = usize::try_from(arg).ok() else {
            return Ok(None);
        };
        let Some(&input_ty) = self.inputs.get(arg_ix) else {
            return Ok(None);
        };
        let Some(param_ix) = resolve_param_index(self.input_tys, input_ty) else {
            return Ok(None);
        };
        match self.param_row(param_ix) {
            ItemRow::Unmarked => Ok(None),
            ItemRow::Declared(Declared::Bound(bound) | Declared::Exact(bound)) => Ok(Some(bound)),
            ItemRow::Malformed(error) => Err(EffectDriverError::MalformedParamMark { callee, param: param_ix, error }),
        }
    }
}

/// Identity of a body instance scanned and solved by [`blaze_effects`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) enum EffectInst {
    /// A function, method, or associated-item body.
    Item(ItemKey),
    /// Closure expression `ordinal` inside `owner`'s body (`PNode::Closure`).
    Closure { owner: ItemKey, ordinal: u32 },
}

impl EffectInst {
    /// The item key owning this body (`key` for an item, `owner` for a closure).
    pub(crate) const fn owner_key(self) -> ItemKey {
        match self {
            EffectInst::Item(key) | EffectInst::Closure { owner: key, .. } => key,
        }
    }
}

/// A dependency not yet materialized that the driver must build before retrying effect checking.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum EffectNeed {
    /// Function head summary (`FnHead::effects`, `effect_type_params`, `inputs`) for `ItemKey`.
    Head(ItemKey),
    /// Verified body or cached effect summary for `EffectInst`.
    Body(EffectInst),
    /// Mutability / `Freeze` classification of `static` item `ItemKey`.
    Static(ItemKey),
    /// Drop glue target for ADT `ItemKey`.
    DropGlue(ItemKey),
}

/// Terminal error returned by [`CheckedEffectFacts`] or [`EffectProvider`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum EffectDriverError {
    /// Type handle `PTy` was missing from the body's portable type table.
    MissingType(PTy),
    /// Type list handle `List` was missing from the body's portable type table.
    MissingTypeList(List),
    /// Type indirection exceeded [`MAX_TYPE_UNWRAP_DEPTH`].
    TypeCycle(PTy),
    /// Generic type parameter `param` on `callee` carries a malformed `#[blaze::..]` attribute.
    MalformedParamMark { callee: ItemKey, param: u32, error: MarkError },
    /// [`EffectFacts::callee`] was invoked for [`Callee::Value`] (must go through `callable`).
    ValueCalleeDirectly,
}

impl fmt::Display for EffectDriverError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            EffectDriverError::MissingType(ty) => write!(f, "missing portable type handle t{}", ty.0),
            EffectDriverError::MissingTypeList(l) => {
                write!(f, "missing portable type list <{}, {}>", l.start, l.len)
            }
            EffectDriverError::TypeCycle(ty) => {
                write!(f, "type unwrap bound exceeded at portable type t{}", ty.0)
            }
            EffectDriverError::MalformedParamMark { callee, param, error } => {
                write!(f, "malformed effect attribute on type param #{param} of item#{:x}: {error}", callee.0)
            }
            EffectDriverError::ValueCalleeDirectly => {
                f.write_str("`EffectFacts::callee` asked for `Callee::Value` instead of `callable`")
            }
        }
    }
}

/// Terminal failure of [`check_body_effects`]; never silently treated as clean (rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum EffectCheckError {
    Driver(EffectDriverError),
    DerefOfNonPointer { inst: EffectInst, place: Place, ty: PTy },
    IndexOfNonArray { inst: EffectInst, place: Place, ty: PTy },
    TooManySubs(EffectInst),
    TooManyInstances,
    UnsolvedBoundArg(EffectInst),
}

impl EffectCheckError {
    fn from_scan(inst: EffectInst, err: ScanError<EffectDriverError>) -> Self {
        match err {
            ScanError::Fact(e) => EffectCheckError::Driver(e),
            ScanError::DerefOfNonPointer { place, ty } => {
                EffectCheckError::DerefOfNonPointer { inst, place, ty }
            }
            ScanError::IndexOfNonArray { place, ty } => {
                EffectCheckError::IndexOfNonArray { inst, place, ty }
            }
            ScanError::TooManySubs => EffectCheckError::TooManySubs(inst),
        }
    }

    fn from_solve(err: SolveError<EffectCheckError>) -> Self {
        match err {
            SolveError::Source(e) => e,
            SolveError::TooManyInstances => EffectCheckError::TooManyInstances,
        }
    }
}

impl fmt::Display for EffectCheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            EffectCheckError::Driver(e) => write!(f, "{e}"),
            EffectCheckError::DerefOfNonPointer { inst, place, ty } => {
                write!(f, "{inst:?}: deref of non-pointer place {place} of type t{}", ty.0)
            }
            EffectCheckError::IndexOfNonArray { inst, place, ty } => {
                write!(f, "{inst:?}: index of non-array place {place} of type t{}", ty.0)
            }
            EffectCheckError::TooManySubs(inst) => {
                write!(f, "{inst:?}: effect scan exceeded u32::MAX substitutions")
            }
            EffectCheckError::TooManyInstances => {
                f.write_str("effect solver exceeded u32::MAX body instances")
            }
            EffectCheckError::UnsolvedBoundArg(inst) => {
                write!(f, "bounded-parameter argument body {inst:?} was not settled before checking")
            }
        }
    }
}

/// Read-only sans-IO world interface supplying front-end facts to [`CheckedEffectFacts`] and
/// diagnostic formatting.
pub(crate) trait EffectProvider {
    /// Function effect summary for `key`, or `None` if `key` has no function head.
    fn fn_summary(&self, key: ItemKey) -> Result<Answer<Option<FnEffectSummary<'_>>, EffectNeed>, EffectDriverError>;

    /// Mutability / `Freeze` classification of `static` item `key`.
    fn static_kind(&self, key: ItemKey) -> Result<Answer<StaticKind, EffectNeed>, EffectDriverError>;

    /// Resolves a direct fn item, trait method, or intrinsic call to its [`Target`].
    fn resolve_callee(&self, callee: Callee) -> Result<Answer<Target<EffectInst>, EffectNeed>, EffectDriverError>;

    /// Whether `adt` is the `owned_box` (`Box<T>`) lang item (`Shape::Boxed`).
    fn is_box_adt(&self, _adt: ItemKey) -> bool {
        false
    }

    /// Drop glue target for `PNode::Adt(adt, args)`, or `None` when dropping it runs nothing.
    fn drop_glue(
        &self,
        _adt: ItemKey,
        _args: List,
    ) -> Result<Answer<Option<Target<EffectInst>>, EffectNeed>, EffectDriverError> {
        Ok(Answer::Have(None))
    }

    /// Drop glue target for a non-ADT compound type (tuple, closure, `dyn`, generic param, etc.).
    fn drop_glue_compound(
        &self,
        _ty: PTy,
    ) -> Result<Answer<Option<Target<EffectInst>>, EffectNeed>, EffectDriverError> {
        Ok(Answer::Have(None))
    }

    /// Declared effect set carried by a `fn(..)` pointer header, if any.
    fn fn_ptr_effects(&self, _header: FnPtrHeader) -> Option<EffectSet> {
        None
    }

    /// Formats a human-readable name for body instance `inst` into `out`.
    fn format_inst(&self, inst: EffectInst, out: &mut AString<'_>) {
        match inst {
            EffectInst::Item(k) => {
                let _ = write!(out, "item#{:x}", k.0);
            }
            EffectInst::Closure { owner, ordinal } => {
                let _ = write!(out, "item#{:x}::{{closure#{ordinal}}}", owner.0);
            }
        }
    }

    /// Formats a human-readable name for item `key` (such as a `static`) into `out`.
    fn format_item(&self, key: ItemKey, out: &mut AString<'_>) {
        let _ = write!(out, "item#{:x}", key.0);
    }
}

/// What [`EffectBodies::ask_body`] returns for one body instance.
pub(crate) enum BodyOrSummary<'s, 'a> {
    /// The root body currently being checked; scanned with the `BodyView`, `Checked`, and
    /// `FnEffectSummary` already handed to [`check_body_effects`].
    RootBody(Verified<'s>),
    /// A callee or closure body to scan, together with its portable type table and effect summary.
    Body {
        body: Verified<'s>,
        tys: PTys<'s>,
        summary: FnEffectSummary<'s>,
    },
    /// A previously settled summary loaded from a cached `EffectSummary` record.
    Summary(Summary<'a, EffectInst>),
}

/// Supplies verified bodies or cached summaries for instances reached during effect solving.
pub(crate) trait EffectBodies<'a> {
    fn ask_body(
        &mut self,
        inst: EffectInst,
        alloc: Alloc<'a>,
    ) -> Result<Answer<BodyOrSummary<'_, 'a>, EffectNeed>, EffectDriverError>;
}

/// [`blaze_effects::facts::EffectFacts`] adapter over `blaze_typeck::{BodyView, Checked, PTys}`
/// and an [`EffectProvider`].
pub(crate) struct CheckedEffectFacts<'s, 'p, P: EffectProvider> {
    owner: ItemKey,
    tys: PTys<'s>,
    owner_summary: FnEffectSummary<'s>,
    type_args: &'s [PTy],
    provider: &'p P,
}

impl<'s, 'p, P: EffectProvider> CheckedEffectFacts<'s, 'p, P> {
    /// Builds facts for the checked body `body_view` / `checked` with its head's `owner_summary`.
    pub(crate) fn from_checked(
        body_view: BodyView<'_>,
        checked: &'s Checked<'_>,
        owner_summary: FnEffectSummary<'s>,
        provider: &'p P,
    ) -> Self {
        Self {
            owner: body_view.owner,
            tys: checked.types.view(),
            owner_summary,
            type_args: &[],
            provider,
        }
    }

    /// Builds facts from an explicit owner key, portable type table, and function effect summary
    /// (for callee bodies and closure bodies).
    pub(crate) fn from_parts(
        owner: ItemKey,
        tys: PTys<'s>,
        owner_summary: FnEffectSummary<'s>,
        provider: &'p P,
    ) -> Self {
        Self { owner, tys, owner_summary, type_args: &[], provider }
    }

    /// Attaches ground generic type arguments so `PNode::Param(ix)` resolves to `type_args[ix]`.
    pub(crate) fn with_type_args(mut self, type_args: &'s [PTy]) -> Self {
        self.type_args = type_args;
        self
    }

    fn node(&self, ty: PTy) -> Result<PNode, EffectDriverError> {
        self.tys.get(ty).copied().ok_or(EffectDriverError::MissingType(ty))
    }

    fn resolve_param_ty(&self, ty: PTy) -> Result<(PTy, PNode), EffectDriverError> {
        let mut cur = ty;
        for _ in 0..MAX_TYPE_UNWRAP_DEPTH {
            let node = self.node(cur)?;
            match node {
                PNode::Pat(base, _) => cur = base,
                PNode::Param(ix) => {
                    if let Some(i) = usize::try_from(ix).ok()
                        && let Some(&inst_ty) = self.type_args.get(i)
                        && inst_ty != cur
                    {
                        cur = inst_ty;
                        continue;
                    }
                    return Ok((cur, node));
                }
                other => return Ok((cur, other)),
            }
        }
        Err(EffectDriverError::TypeCycle(ty))
    }
}

impl<P: EffectProvider> EffectFacts for CheckedEffectFacts<'_, '_, P> {
    type Inst = EffectInst;
    type Need = EffectNeed;
    type Error = EffectDriverError;

    fn shape(&self, ty: PTy) -> Result<Answer<Shape, Self::Need>, Self::Error> {
        let (_, node) = self.resolve_param_ty(ty)?;
        let shape = match node {
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::FnDef(_, _)
            | PNode::ConstValue { .. }
            | PNode::ConstParam(_)
            | PNode::Foreign(_) => Shape::Scalar,
            PNode::Tuple(list) => {
                let elems = self.tys.list(list).map_err(|_| EffectDriverError::MissingTypeList(list))?;
                if elems.is_empty() { Shape::Scalar } else { Shape::Other }
            }
            PNode::Ref(mutbl, pointee) => Shape::Ref { mutbl, pointee },
            PNode::Ptr(mutbl, pointee) => Shape::Ptr { mutbl, pointee },
            PNode::Array(elem, _) | PNode::Slice(elem) => Shape::Elem(elem),
            PNode::Adt(key, args) => {
                if self.provider.is_box_adt(key) {
                    let elems = self.tys.list(args).map_err(|_| EffectDriverError::MissingTypeList(args))?;
                    if let Some(&pointee) = elems.first() {
                        Shape::Boxed { pointee }
                    } else {
                        Shape::Other
                    }
                } else {
                    Shape::Other
                }
            }
            PNode::Pat(_, _)
            | PNode::Record(_, _)
            | PNode::Union(_)
            | PNode::FnPtr(_, _)
            | PNode::Closure { .. }
            | PNode::Future(_, _, _)
            | PNode::Coroutine { .. }
            | PNode::Param(_)
            | PNode::Alias { .. }
            | PNode::Opaque(_, _)
            | PNode::Infer
            | PNode::Error
            | PNode::Dynamic(_)
            | PNode::ExTrait(_, _)
            | PNode::ExProj { .. }
            | PNode::ExAuto(_) => Shape::Other,
        };
        Ok(Answer::Have(shape))
    }

    fn static_kind(&self, key: ItemKey) -> Result<Answer<StaticKind, Self::Need>, Self::Error> {
        self.provider.static_kind(key)
    }

    fn callee(&self, callee: Callee) -> Result<Answer<Target<Self::Inst>, Self::Need>, Self::Error> {
        match callee {
            Callee::Value(_) => Err(EffectDriverError::ValueCalleeDirectly),
            Callee::FnItem { .. } | Callee::Method { .. } | Callee::Intrinsic { .. } => {
                self.provider.resolve_callee(callee)
            }
        }
    }

    fn callable(&self, ty: PTy) -> Result<Answer<Target<Self::Inst>, Self::Need>, Self::Error> {
        let mut cur = ty;
        for _ in 0..MAX_TYPE_UNWRAP_DEPTH {
            let (_, node) = self.resolve_param_ty(cur)?;
            match node {
                PNode::Ref(_, inner) => cur = inner,
                PNode::Closure { owner, ordinal, .. } => {
                    return Ok(Answer::Have(Target::Body(EffectInst::Closure { owner, ordinal })));
                }
                PNode::FnDef(key, args) => {
                    return self.provider.resolve_callee(Callee::FnItem { key, args });
                }
                PNode::FnPtr(_, header) => {
                    return Ok(Answer::Have(match self.provider.fn_ptr_effects(header) {
                        Some(row) => Target::Row { row, from: RowFrom::FnPtrType },
                        None => Target::Unseen(Unseen::FnPtr),
                    }));
                }
                PNode::Param(ix) => {
                    return match self.owner_summary.param_row(ix) {
                        ItemRow::Unmarked => Ok(Answer::Have(Target::Unseen(Unseen::Generic))),
                        ItemRow::Declared(Declared::Bound(row) | Declared::Exact(row)) => {
                            Ok(Answer::Have(Target::Row { row, from: RowFrom::Bound }))
                        }
                        ItemRow::Malformed(error) => Err(EffectDriverError::MalformedParamMark {
                            callee: self.owner,
                            param: ix,
                            error,
                        }),
                    };
                }
                PNode::Dynamic(_) => return Ok(Answer::Have(Target::Unseen(Unseen::Dyn))),
                _ => return Ok(Answer::Have(Target::Unseen(Unseen::FnPtr))),
            }
        }
        Err(EffectDriverError::TypeCycle(ty))
    }

    fn drop_glue(&self, ty: PTy) -> Result<Answer<Option<Target<Self::Inst>>, Self::Need>, Self::Error> {
        let mut cur = ty;
        for _ in 0..MAX_TYPE_UNWRAP_DEPTH {
            let (resolved_ty, node) = self.resolve_param_ty(cur)?;
            match node {
                PNode::Bool
                | PNode::Char
                | PNode::Int(_)
                | PNode::Uint(_)
                | PNode::Float(_)
                | PNode::Str
                | PNode::Never
                | PNode::Ref(_, _)
                | PNode::Ptr(_, _)
                | PNode::FnDef(_, _)
                | PNode::FnPtr(_, _)
                | PNode::ConstValue { .. }
                | PNode::ConstParam(_)
                | PNode::Foreign(_) => return Ok(Answer::Have(None)),
                PNode::Tuple(list) => {
                    let elems = self.tys.list(list).map_err(|_| EffectDriverError::MissingTypeList(list))?;
                    if elems.is_empty() {
                        return Ok(Answer::Have(None));
                    }
                    return self.provider.drop_glue_compound(resolved_ty);
                }
                PNode::Array(elem, _) | PNode::Slice(elem) => cur = elem,
                PNode::Adt(adt, args) => return self.provider.drop_glue(adt, args),
                _ => return self.provider.drop_glue_compound(resolved_ty),
            }
        }
        Err(EffectDriverError::TypeCycle(ty))
    }

    fn bound(&self, callee: Callee, arg: u32) -> Result<Answer<Option<EffectSet>, Self::Need>, Self::Error> {
        let key = match callee {
            Callee::FnItem { key, .. } | Callee::Method { key, .. } => key,
            Callee::Intrinsic { .. } | Callee::Value(_) => return Ok(Answer::Have(None)),
        };
        let summary = match self.provider.fn_summary(key)? {
            Answer::Have(Some(s)) => s,
            Answer::Have(None) => return Ok(Answer::Have(None)),
            Answer::Need(need) => return Ok(Answer::Need(need)),
        };
        Ok(Answer::Have(summary.arg_bound(arg, key)?))
    }
}

/// One formatted effect violation (either on the owner's declared row or on an argument passed to
/// a bounded generic parameter).
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct EffectFinding<'a> {
    /// Primary item-relative span in the checked body (`Span::default()` when no site exists, e.g.
    /// a stale `#[blaze::expect(..)]` word).
    pub(crate) span: Span,
    /// First offending effect word (`EffectSet::STATE`, `EffectSet::ALLOC`, ...).
    pub(crate) word: EffectSet,
    /// Witness steps from the violating body down to the primitive effect site.
    pub(crate) chain: AVec<'a, Step<EffectInst>>,
    /// Human-readable diagnostic message naming the violation, site span, and full witness chain.
    pub(crate) message: AString<'a>,
}

/// Verdict of [`check_body_effects`] for one checked body.
#[derive(Debug)]
pub(crate) enum EffectCheckOutcome<'a> {
    /// Body satisfies its declared effects (or is unmarked with no bounded callees) and all
    /// bounded-parameter call arguments satisfy their bounds.
    Clean,
    /// An effect attribute on the owner function or one of its type parameters is malformed.
    Malformed(MarkError),
    /// One or more effect violations with structured and formatted witness chains.
    Violations(AVec<'a, EffectFinding<'a>>),
    /// A dependency is not materialized yet; build it and retry.
    Need(EffectNeed),
    /// Terminal driver, scanner, or solver error.
    Error(EffectCheckError),
}

/// Checks one body's declared effects (`#[blaze::pure]`, `noalloc`, `nopanic`, `nonblocking`,
/// `expect(..)`) and any arguments passed to callees with bounded generic type parameters
/// (`fn map<#[blaze::pure] F>(f: F)`).
///
/// Fast path: when `owner_summary.declared == ItemRow::Unmarked` and no callee in
/// `checked.callees` declares `param_effects`, returns [`EffectCheckOutcome::Clean`] immediately
/// without lowering, scanning, or solving any body.
pub(crate) fn check_body_effects<'a, 'b, 'c, P, B>(
    body_view: BodyView<'b>,
    checked: &'b Checked<'c>,
    owner_summary: FnEffectSummary<'b>,
    provider: &'b P,
    bodies: &mut B,
    alloc: Alloc<'a>,
) -> EffectCheckOutcome<'a>
where
    P: EffectProvider,
    B: EffectBodies<'a>,
{
    if let ItemRow::Malformed(err) = owner_summary.declared {
        return EffectCheckOutcome::Malformed(err);
    }
    if let Some(err) = owner_summary.first_malformed_param() {
        return EffectCheckOutcome::Malformed(err);
    }

    let any_bounded_callee = match has_bounded_callee(checked, provider) {
        Ok(Answer::Have(has)) => has,
        Ok(Answer::Need(need)) => return EffectCheckOutcome::Need(need),
        Err(e) => return EffectCheckOutcome::Error(EffectCheckError::Driver(e)),
    };

    // Zero-cost fast path for unmarked code that calls no effect-bounded generic function.
    if owner_summary.declared == ItemRow::Unmarked && !any_bounded_callee {
        return EffectCheckOutcome::Clean;
    }

    let root = EffectInst::Item(body_view.owner);
    let mut solver = Solver::new(alloc);
    let mut src = DriverSource {
        root,
        body_view,
        checked,
        owner_summary,
        provider,
        bodies,
        alloc,
        need_root_bound_args: any_bounded_callee,
        root_bound_args: Vec::new_in(alloc),
        root_scanned: false,
    };

    let mut declared_violation: Option<(Declared, Violation<EffectInst>)> = None;
    match owner_summary.declared {
        ItemRow::Declared(declared) => {
            match solver.solve(root, &mut src) {
                Ok(Answer::Have(())) => {}
                Ok(Answer::Need(need)) => return EffectCheckOutcome::Need(need),
                Err(e) => return EffectCheckOutcome::Error(EffectCheckError::from_solve(e)),
            }
            if let Some(summary) = solver.summary(root) {
                let judged = judge(summary);
                if let Err(v) = check_declared(&judged, declared) {
                    declared_violation = Some((declared, v));
                }
            }
        }
        ItemRow::Unmarked => {
            // Only scan the root body to collect its bounded call arguments; avoid solving
            // unrelated unmarked callees of this body.
            match src.ask(root) {
                Ok(Answer::Have(_)) => {}
                Ok(Answer::Need(need)) => return EffectCheckOutcome::Need(need),
                Err(e) => return EffectCheckOutcome::Error(e),
            }
        }
        ItemRow::Malformed(err) => return EffectCheckOutcome::Malformed(err),
    }

    let root_bound_args = core::mem::replace(&mut src.root_bound_args, Vec::new_in(alloc));
    for ba in root_bound_args.iter() {
        if let Target::Body(inst) | Target::Allocator(inst) = ba.value {
            match solver.solve(inst, &mut src) {
                Ok(Answer::Have(())) => {}
                Ok(Answer::Need(need)) => return EffectCheckOutcome::Need(need),
                Err(e) => return EffectCheckOutcome::Error(EffectCheckError::from_solve(e)),
            }
        }
    }

    let arg_violations = match check_bound_args(&root_bound_args, |i| solver.summary(i), alloc) {
        Ok(vs) => vs,
        Err(unsolved) => return EffectCheckOutcome::Error(EffectCheckError::UnsolvedBoundArg(unsolved)),
    };

    if declared_violation.is_none() && arg_violations.is_empty() {
        return EffectCheckOutcome::Clean;
    }

    let mut findings: AVec<'a, EffectFinding<'a>> = Vec::new_in(alloc);
    if let Some((declared, violation)) = declared_violation {
        findings.push(format_declared_finding(root, declared, violation, &solver, provider, alloc));
    }
    for v in arg_violations.iter() {
        findings.push(format_arg_finding(root, *v, &solver, provider, alloc));
    }
    EffectCheckOutcome::Violations(findings)
}

/// Peels `PNode::Ref` and `PNode::Pat` wrappers (bounded by [`MAX_TYPE_UNWRAP_DEPTH`]) to check
/// whether `ty` names a generic type parameter `PNode::Param(ix)`.
fn resolve_param_index(tys: PTys<'_>, mut ty: PTy) -> Option<u32> {
    for _ in 0..MAX_TYPE_UNWRAP_DEPTH {
        match *tys.get(ty)? {
            PNode::Param(ix) => return Some(ix),
            PNode::Ref(_, inner) | PNode::Pat(inner, _) => ty = inner,
            _ => return None,
        }
    }
    None
}

/// Checks whether any callee in `checked.callees` carries generic type-parameter effect bounds.
fn has_bounded_callee<P: EffectProvider>(
    checked: &Checked<'_>,
    provider: &P,
) -> Result<Answer<bool, EffectNeed>, EffectDriverError> {
    for &callee_key in checked.callees.column::<1>() {
        match provider.fn_summary(callee_key)? {
            Answer::Have(Some(summary)) if summary.has_param_bounds() => return Ok(Answer::Have(true)),
            Answer::Have(_) => {}
            Answer::Need(need) => return Ok(Answer::Need(need)),
        }
    }
    Ok(Answer::Have(false))
}

struct DriverSource<'a, 'b, 'c, 'm, P: EffectProvider, B: EffectBodies<'a>> {
    root: EffectInst,
    body_view: BodyView<'b>,
    checked: &'b Checked<'c>,
    owner_summary: FnEffectSummary<'b>,
    provider: &'b P,
    bodies: &'m mut B,
    alloc: Alloc<'a>,
    need_root_bound_args: bool,
    root_bound_args: AVec<'a, BoundArg<EffectInst>>,
    root_scanned: bool,
}

impl<'a, P: EffectProvider, B: EffectBodies<'a>> Source<'a> for DriverSource<'a, '_, '_, '_, P, B> {
    type Inst = EffectInst;
    type Need = EffectNeed;
    type Error = EffectCheckError;

    fn ask(&mut self, inst: EffectInst) -> Result<Answer<Known<'a, EffectInst>, EffectNeed>, EffectCheckError> {
        let got = match self.bodies.ask_body(inst, self.alloc) {
            Ok(Answer::Have(b)) => b,
            Ok(Answer::Need(need)) => return Ok(Answer::Need(need)),
            Err(e) => return Err(EffectCheckError::Driver(e)),
        };
        let scanned = match got {
            BodyOrSummary::RootBody(body) => {
                let facts = CheckedEffectFacts::from_checked(
                    self.body_view,
                    self.checked,
                    self.owner_summary,
                    self.provider,
                );
                scan(body, &facts, self.alloc)
            }
            BodyOrSummary::Body { body, tys, summary } => {
                let facts = CheckedEffectFacts::from_parts(inst.owner_key(), tys, summary, self.provider);
                scan(body, &facts, self.alloc)
            }
            BodyOrSummary::Summary(summary) => {
                if inst == self.root && self.need_root_bound_args && !self.root_scanned {
                    return Ok(Answer::Need(EffectNeed::Body(self.root)));
                }
                return Ok(Answer::Have(Known::Summary(summary)));
            }
        };
        match scanned {
            Ok(Answer::Have(s)) => {
                if inst == self.root && !self.root_scanned {
                    self.root_bound_args.extend_from_slice(&s.bound_args);
                    self.root_scanned = true;
                }
                Ok(Answer::Have(Known::Scan(s)))
            }
            Ok(Answer::Need(need)) => Ok(Answer::Need(need)),
            Err(e) => Err(EffectCheckError::from_scan(inst, e)),
        }
    }
}

fn format_declared_finding<'a, P: EffectProvider>(
    root: EffectInst,
    declared: Declared,
    violation: Violation<EffectInst>,
    solver: &Solver<'a, EffectInst>,
    provider: &P,
    alloc: Alloc<'a>,
) -> EffectFinding<'a> {
    let steps = match (violation.witness, violation.word.first()) {
        (Some(first), Some(word_ix)) => chain(root, first, word_ix, |i| solver.summary(i), alloc),
        _ => Vec::new_in(alloc),
    };
    let span = violation.witness.map_or(Span::default(), |w| w.at);
    let mut msg = String::new_in(alloc);
    msg.push('`');
    provider.format_inst(root, &mut msg);
    msg.push_str("` violates ");
    format_declared(declared, &mut msg);
    msg.push_str(": ");
    match violation.error {
        EffectError::UndeclaredEffects { missing } => {
            msg.push_str("performs undeclared `");
            format_effect_words(missing, &mut msg);
            msg.push('`');
        }
        EffectError::UnfulfilledEffects { extra } => {
            msg.push_str("declared `");
            format_effect_words(extra, &mut msg);
            msg.push_str("` never occurs (stale mark)");
        }
        other => {
            let _ = write!(msg, "{other}");
        }
    }
    if !steps.is_empty() {
        msg.push_str("; chain: ");
        format_chain(&steps, provider, &mut msg);
    }
    EffectFinding { span, word: violation.word, chain: steps, message: msg }
}

fn format_arg_finding<'a, P: EffectProvider>(
    owner: EffectInst,
    violation: ArgViolation<EffectInst>,
    solver: &Solver<'a, EffectInst>,
    provider: &P,
    alloc: Alloc<'a>,
) -> EffectFinding<'a> {
    let steps = match (violation.arg.value, violation.witness, violation.extra.first()) {
        (Target::Body(callee_inst) | Target::Allocator(callee_inst), Some(first), Some(word_ix)) => {
            chain(callee_inst, first, word_ix, |i| solver.summary(i), alloc)
        }
        _ => Vec::new_in(alloc),
    };
    let word = violation.extra.first().and_then(EffectSet::bit).unwrap_or(EffectSet::PURE);
    let mut msg = String::new_in(alloc);
    msg.push('`');
    provider.format_inst(owner, &mut msg);
    let _ = write!(
        msg,
        "` @{}..{}: argument #{} violates parameter bound `",
        violation.arg.at.lo, violation.arg.at.hi, violation.arg.arg
    );
    format_effect_words(violation.arg.bound, &mut msg);
    msg.push_str("` with disallowed `");
    format_effect_words(violation.extra, &mut msg);
    msg.push('`');
    match violation.arg.value {
        Target::Body(inst) | Target::Allocator(inst) => {
            msg.push_str(" in `");
            provider.format_inst(inst, &mut msg);
            msg.push('`');
        }
        Target::Row { row, from } => {
            msg.push_str(" (argument has `");
            format_effect_words(row, &mut msg);
            msg.push_str("` from ");
            format_row_from(from, &mut msg);
            msg.push(')');
        }
        Target::Unseen(why) => {
            let _ = write!(msg, " ({why})");
        }
    }
    if !steps.is_empty() {
        msg.push_str("; chain: ");
        format_chain(&steps, provider, &mut msg);
    }
    EffectFinding { span: violation.arg.at, word, chain: steps, message: msg }
}

fn format_declared(declared: Declared, out: &mut AString<'_>) {
    match declared {
        Declared::Exact(row) => {
            out.push_str("`#[blaze::");
            out.push_str(row.canonical_label());
            out.push_str("]`");
        }
        Declared::Bound(bound) => {
            if bound == EffectSet::PURE_BOUND {
                out.push_str("`#[blaze::pure]`");
            } else {
                out.push_str("declared bound `");
                format_effect_words(bound, out);
                out.push('`');
            }
        }
    }
}

fn format_effect_words(set: EffectSet, out: &mut AString<'_>) {
    if set.is_pure() {
        out.push_str("pure");
        return;
    }
    let mut first = true;
    for &(name, bit) in EffectSet::WORDS.iter() {
        if set.contains(bit) {
            if !first {
                out.push_str(", ");
            }
            out.push_str(name);
            first = false;
        }
    }
}

fn format_chain<P: EffectProvider>(steps: &[Step<EffectInst>], provider: &P, out: &mut AString<'_>) {
    for (idx, step) in steps.iter().enumerate() {
        if idx > 0 {
            out.push_str(" -> ");
        }
        provider.format_inst(step.body, out);
        let _ = write!(out, " @{}..{} (", step.witness.at.lo, step.witness.at.hi);
        format_cause(step.witness.cause, provider, out);
        out.push(')');
    }
}

fn format_cause<P: EffectProvider>(cause: Cause<EffectInst>, provider: &P, out: &mut AString<'_>) {
    match cause {
        Cause::Op(op) => format_op(op, provider, out),
        Cause::Call { callee, via } => {
            out.push_str("calls `");
            provider.format_inst(callee, out);
            out.push('`');
            if let Some(param) = via {
                let _ = write!(out, " (via param #{param})");
            }
        }
        Cause::Row(from) => format_row_from(from, out),
        Cause::Unseen(why) => {
            let _ = write!(out, "{why}");
        }
        Cause::Recursion { callee } => {
            out.push_str("recursive call to `");
            provider.format_inst(callee, out);
            out.push('`');
        }
    }
}

fn format_op<P: EffectProvider>(op: Op, provider: &P, out: &mut AString<'_>) {
    match op {
        Op::SharedToMut => out.push_str("shared-to-mutable pointer cast (`*const T as *mut T` / `UnsafeCell::get`)"),
        Op::MutableStatic(key) => {
            out.push_str("access to `static mut ");
            provider.format_item(key, out);
            out.push('`');
        }
        Op::InteriorStatic(key) => {
            out.push_str("access to interior-mutable `static ");
            provider.format_item(key, out);
            out.push('`');
        }
        Op::ThreadLocal => out.push_str("access to `#[thread_local]` static"),
        Op::IntToPtr => out.push_str("integer-to-pointer cast (`from_exposed_addr` / `transmute`)"),
        Op::Transmute => out.push_str("pointer-bearing `transmute`"),
        Op::Assert => out.push_str("runtime panic check (assert)"),
        Op::Abort => out.push_str("abort (`terminate`)"),
        Op::Loop => out.push_str("unbounded loop"),
    }
}

fn format_row_from(from: RowFrom, out: &mut AString<'_>) {
    out.push_str(match from {
        RowFrom::Foreign => "foreign function call",
        RowFrom::Intrinsic => "compiler intrinsic",
        RowFrom::FnPtrType => "fn pointer type effect row",
        RowFrom::DynMethod => "`dyn` trait method effect row",
        RowFrom::Bound => "generic parameter effect bound",
        RowFrom::Trusted => "trusted effect row",
    });
}

#[cfg(test)]
mod tests {
    use super::*;

    use blaze_body::{Body, parse, verify};
    use blaze_own::{Soa, testing::heap};
    use blaze_typeck::suggest::Suggests;
    use blaze_typeck::{Edition, ExprId, Mutbl, Needs, PortableTys, ReadList, UintTy};

    const K_CELL: ItemKey = ItemKey(0x100);
    const K_CELL_SET: ItemKey = ItemKey(0x10);
    const K_BUMP: ItemKey = ItemKey(0x11);
    const K_OUTER: ItemKey = ItemKey(0x12);
    const K_BUMP_MUT: ItemKey = ItemKey(0x13);
    const K_TOUCH_STATIC: ItemKey = ItemKey(0x14);
    const K_UNMARKED: ItemKey = ItemKey(0x15);
    const K_ALLOC_WRAPPER: ItemKey = ItemKey(0x16);
    const K_ALLOC_HELPER: ItemKey = ItemKey(0x17);
    const K_MAP: ItemKey = ItemKey(0x40);
    const K_CALLER_IMPURE: ItemKey = ItemKey(0x41);
    const K_CALLER_PURE: ItemKey = ItemKey(0x42);
    const K_MAP_SELF_CALL: ItemKey = ItemKey(0x43);
    const K_STATIC_MUT: ItemKey = ItemKey(0x20);
    const K_RUST_ALLOC: ItemKey = ItemKey(0x50);

    const PURE_ROW: ItemRow = ItemRow::Declared(Declared::Bound(EffectSet::PURE_BOUND));
    const NOALLOC_ROW: ItemRow = ItemRow::Declared(Declared::Bound(EffectSet::ALL.difference(EffectSet::ALLOC)));

    /// `fn bump_mut(x: &mut u32) { *x = 1 }` — mutating through `&mut` is pure.
    const BUMP_MUT_BODY: &str = "\
local _0: t0 return
local _1: t2 arg 0
const c0 = scalar 0x1: t1
bb0:
  _1.* = const c0 @0..6
  return
";

    /// `Cell::set(&self, v)`: `*const Cell<u32> as *mut u32` (`Op::SharedToMut`).
    const CELL_SET_BODY: &str = "\
local _0: t0 return
local _1: t4 arg 0
local _2: t1 arg 1
local _3: t5 temp e0 value
local _4: t6 temp e1 value
bb0:
  _3 = raw const _1.* @0..4
  _4 = cast ptr_to_ptr(copy _3) as t6 @5..9
  _4.* = copy _2 @10..14
  return
";

    /// `fn bump(c: &Cell<u32>) { Cell::set(c, 1) }`.
    const BUMP_BODY: &str = "\
local _0: t0 return
local _1: t4 arg 0
const c0 = scalar 0x1: t1
bb0:
  call fn k10<0,0>(copy _1, const c0) -> _0 then bb1 unwind continue @4..16
bb1:
  return
";

    /// `#[blaze::pure] fn outer(c: &Cell<u32>) { bump(c) }`.
    const OUTER_BODY: &str = "\
local _0: t0 return
local _1: t4 arg 0
bb0:
  call fn k11<0,0>(copy _1) -> _0 then bb1 unwind continue @0..8
bb1:
  return
";

    /// `#[blaze::pure] fn touch_static() { let _ = &raw mut GLOBAL; }`.
    const TOUCH_STATIC_BODY: &str = "\
local _0: t0 return
local _1: t6 temp e0 value
const c0 = static k20: t6
bb0:
  _1 = const c0 @2..8
  return
";

    /// `fn alloc_helper() { __rust_alloc(8, 8) }`.
    const ALLOC_HELPER_BODY: &str = "\
local _0: t0 return
const c0 = scalar 0x8: t1
bb0:
  call fn k50<0,0>(const c0, const c0) -> _0 then bb1 unwind continue @4..18
bb1:
  return
";

    /// `#[blaze::noalloc] fn alloc_wrapper() { alloc_helper() }`.
    const ALLOC_WRAPPER_BODY: &str = "\
local _0: t0 return
bb0:
  call fn k17<0,0>() -> _0 then bb1 unwind continue @0..14
bb1:
  return
";

    /// Impure closure `|| Cell::set(c, 1)` owned by `K_CALLER_IMPURE` ordinal 0.
    const IMPURE_CLOSURE_BODY: &str = "\
local _0: t0 return
local _1: t8 arg 0
local _2: t4 temp e0 value
const c0 = scalar 0x1: t1
bb0:
  _2 = copy _1.*.0:t4 @0..1
  call fn k10<0,0>(copy _2, const c0) -> _0 then bb1 unwind continue @2..10
bb1:
  return
";

    /// Pure closure `|| 7` owned by `K_CALLER_PURE` ordinal 0.
    const PURE_CLOSURE_BODY: &str = "\
local _0: t1 return
local _1: t10 arg 0
const c0 = scalar 0x7: t1
bb0:
  _0 = const c0 @0..1
  return
";

    /// Unmarked caller passing impure closure to `map<#[blaze::pure] F>(f: F)`.
    const CALLER_IMPURE_BODY: &str = "\
local _0: t0 return
local _1: t4 arg 0
local _2: t7 temp e0 value
bb0:
  _2 = closure t7 (copy _1) @0..9
  call fn k40<0,0>(move _2) -> _0 then bb1 unwind continue @10..30
bb1:
  return
";

    /// Unmarked caller passing pure closure to `map<#[blaze::pure] F>(f: F)`.
    const CALLER_PURE_BODY: &str = "\
local _0: t0 return
local _1: t9 temp e0 value
bb0:
  _1 = closure t9 () @0..4
  call fn k40<0,0>(move _1) -> _0 then bb1 unwind continue @5..25
bb1:
  return
";

    /// `#[blaze::pure] fn map_self<#[blaze::pure] F>(f: F) { f() }`.
    const MAP_SELF_CALL_BODY: &str = "\
local _0: t0 return
local _1: t11 arg 0
bb0:
  call value copy _1() -> _0 then bb1 unwind continue @0..3
bb1:
  return
";

    /// Builds the shared portable type table matching `t0..=t11` in the test bodies above.
    fn make_types<'a>(alloc: Alloc<'a>) -> PortableTys<'a> {
        let mut tys = PortableTys::new_in(alloc);
        let t0 = tys.intern(PNode::Tuple(List::EMPTY)).expect("t0");
        let t1 = tys.intern(PNode::Uint(UintTy::U32)).expect("t1");
        let t2 = tys.intern(PNode::Ref(Mutbl::Mut, t1)).expect("t2");
        let t3 = tys.intern(PNode::Adt(K_CELL, List::EMPTY)).expect("t3");
        let t4 = tys.intern(PNode::Ref(Mutbl::Not, t3)).expect("t4");
        let t5 = tys.intern(PNode::Ptr(Mutbl::Not, t3)).expect("t5");
        let t6 = tys.intern(PNode::Ptr(Mutbl::Mut, t1)).expect("t6");
        let t7 = tys
            .intern(PNode::Closure { owner: K_CALLER_IMPURE, ordinal: 0, args: List::EMPTY })
            .expect("t7");
        let t8 = tys.intern(PNode::Ref(Mutbl::Not, t7)).expect("t8");
        let t9 = tys
            .intern(PNode::Closure { owner: K_CALLER_PURE, ordinal: 0, args: List::EMPTY })
            .expect("t9");
        let t10 = tys.intern(PNode::Ref(Mutbl::Not, t9)).expect("t10");
        let t11 = tys.intern(PNode::Param(0)).expect("t11");
        assert_eq!(
            [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11],
            [PTy(0), PTy(1), PTy(2), PTy(3), PTy(4), PTy(5), PTy(6), PTy(7), PTy(8), PTy(9), PTy(10), PTy(11)]
        );
        tys
    }

    fn make_body_view(owner: ItemKey) -> BodyView<'static> {
        BodyView {
            owner,
            edition: Edition::E2021,
            params: &[],
            root: ExprId(0),
            exprs: &[],
            expr_ranges: &[],
            pats: &[],
            pat_ranges: &[],
            stmts: &[],
            expr_lists: &[],
            pat_lists: &[],
            stmt_lists: &[],
            arms: &[],
            field_inits: &[],
            field_pats: &[],
            paths: &[],
            segments: &[],
            segment_ranges: &[],
            types: PTys::EMPTY,
            type_lists: &[],
            type_list_ranges: &[],
            method_name_ranges: &[],
            opt_types: &[],
            fmt_uses: &[],
            coroutine: None,
            super_lets: &[],
            asm_pieces: &[],
            asm_operands: &[],
            asm_clobbers: &[],
            asm_text: "",
            call_arg_ints: &[],
            legacy_args: &[],
            unsafe_blocks: &[],
            expr_editions: &[],
            pat_editions: &[],
            record_expr_schemas: &[],
            closure_param_regions: &[],
            loop_marks: &[],
        }
    }

    fn make_checked<'a>(callees_list: &[ItemKey], alloc: Alloc<'a>) -> Checked<'a> {
        let mut callees = Soa::new_in(alloc);
        for (i, &k) in callees_list.iter().enumerate() {
            callees.push((ExprId(u32::try_from(i).unwrap_or(0)), k, List::EMPTY));
        }
        Checked {
            types: make_types(alloc),
            expr_ty: Vec::new_in(alloc),
            pat_ty: Vec::new_in(alloc),
            local_ty: Vec::new_in(alloc),
            adjusts: Soa::new_in(alloc),
            callees,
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
            needs: Needs {
                questions: Vec::new_in(alloc),
                missing: Vec::new_in(alloc),
                first: None,
            },
            suggests: Suggests::new_in(alloc),
            hidden: Vec::new_in(alloc),
            promoted: Vec::new_in(alloc),
            stalled: Vec::new_in(alloc),
            coroutine_witnesses: Vec::new_in(alloc),
            awaited: Vec::new_in(alloc),
            selected: Vec::new_in(alloc),
            fru_fields: Soa::new_in(alloc),
            default_fields: Soa::new_in(alloc),
            index_mut: Vec::new_in(alloc),
            findings: Vec::new_in(alloc),
            undecided: Vec::new_in(alloc),
            inferred_output: None,
            suspends: false,
        }
    }

    struct TestWorld<'a> {
        tys: PortableTys<'a>,
    }

    const MAP_PARAM_EFFECTS: &[(u32, ItemRow)] = &[(0, PURE_ROW)];
    const MAP_INPUTS: &[PTy] = &[PTy(11)];

    impl EffectProvider for TestWorld<'_> {
        fn fn_summary(&self, key: ItemKey) -> Result<Answer<Option<FnEffectSummary<'_>>, EffectNeed>, EffectDriverError> {
            let tys = self.tys.view();
            let summary = match key {
                K_MAP => Some(FnEffectSummary {
                    declared: ItemRow::Unmarked,
                    param_effects: MAP_PARAM_EFFECTS,
                    inputs: MAP_INPUTS,
                    input_tys: tys,
                }),
                K_MAP_SELF_CALL => Some(FnEffectSummary {
                    declared: PURE_ROW,
                    param_effects: MAP_PARAM_EFFECTS,
                    inputs: MAP_INPUTS,
                    input_tys: tys,
                }),
                K_OUTER | K_BUMP_MUT | K_TOUCH_STATIC => Some(FnEffectSummary {
                    declared: PURE_ROW,
                    param_effects: &[],
                    inputs: &[],
                    input_tys: tys,
                }),
                K_ALLOC_WRAPPER => Some(FnEffectSummary {
                    declared: NOALLOC_ROW,
                    param_effects: &[],
                    inputs: &[],
                    input_tys: tys,
                }),
                K_CELL_SET | K_BUMP | K_UNMARKED | K_ALLOC_HELPER | K_CALLER_IMPURE | K_CALLER_PURE => {
                    Some(FnEffectSummary::unmarked(&[], tys))
                }
                _ => None,
            };
            Ok(Answer::Have(summary))
        }

        fn static_kind(&self, key: ItemKey) -> Result<Answer<StaticKind, EffectNeed>, EffectDriverError> {
            let kind = match key {
                K_STATIC_MUT => StaticKind::Mutable,
                _ => StaticKind::Frozen,
            };
            Ok(Answer::Have(kind))
        }

        fn resolve_callee(&self, callee: Callee) -> Result<Answer<Target<EffectInst>, EffectNeed>, EffectDriverError> {
            let key = match callee {
                Callee::FnItem { key, .. } | Callee::Method { key, .. } => key,
                Callee::Intrinsic { .. } => {
                    return Ok(Answer::Have(Target::Row { row: EffectSet::PURE, from: RowFrom::Intrinsic }));
                }
                Callee::Value(_) => return Err(EffectDriverError::ValueCalleeDirectly),
            };
            let target = match key {
                K_RUST_ALLOC => Target::Row { row: EffectSet::ALLOC, from: RowFrom::Foreign },
                K_MAP => Target::Row { row: EffectSet::PURE, from: RowFrom::Trusted },
                K_CELL_SET
                | K_BUMP
                | K_OUTER
                | K_BUMP_MUT
                | K_TOUCH_STATIC
                | K_ALLOC_WRAPPER
                | K_ALLOC_HELPER
                | K_CALLER_IMPURE
                | K_CALLER_PURE
                | K_MAP_SELF_CALL => Target::Body(EffectInst::Item(key)),
                _ => Target::Unseen(Unseen::Foreign),
            };
            Ok(Answer::Have(target))
        }

        fn format_inst(&self, inst: EffectInst, out: &mut AString<'_>) {
            let name = match inst {
                EffectInst::Item(K_CELL_SET) => "Cell::set",
                EffectInst::Item(K_BUMP) => "bump",
                EffectInst::Item(K_OUTER) => "outer",
                EffectInst::Item(K_BUMP_MUT) => "bump_mut",
                EffectInst::Item(K_TOUCH_STATIC) => "touch_static",
                EffectInst::Item(K_ALLOC_WRAPPER) => "alloc_wrapper",
                EffectInst::Item(K_ALLOC_HELPER) => "alloc_helper",
                EffectInst::Item(K_MAP) => "map",
                EffectInst::Item(K_CALLER_IMPURE) => "caller_impure",
                EffectInst::Item(K_CALLER_PURE) => "caller_pure",
                EffectInst::Item(K_MAP_SELF_CALL) => "map_self",
                EffectInst::Closure { owner: K_CALLER_IMPURE, ordinal: 0 } => "caller_impure::{closure#0}",
                EffectInst::Closure { owner: K_CALLER_PURE, ordinal: 0 } => "caller_pure::{closure#0}",
                _ => {
                    let _ = write!(out, "{inst:?}");
                    return;
                }
            };
            out.push_str(name);
        }

        fn format_item(&self, key: ItemKey, out: &mut AString<'_>) {
            match key {
                K_STATIC_MUT => out.push_str("GLOBAL"),
                _ => {
                    let _ = write!(out, "item#{:x}", key.0);
                }
            }
        }
    }

    struct TestBodies<'a> {
        root: EffectInst,
        tys: PortableTys<'a>,
        parsed: AVec<'a, (EffectInst, Body<Alloc<'a>>)>,
        ask_count: u32,
    }

    impl<'a> TestBodies<'a> {
        fn new(root: EffectInst, entries: &[(EffectInst, &str)], alloc: Alloc<'a>) -> Self {
            let mut parsed = Vec::new_in(alloc);
            for &(inst, text) in entries {
                let body = parse(text, alloc).expect("test body parses");
                parsed.push((inst, body));
            }
            Self { root, tys: make_types(alloc), parsed, ask_count: 0 }
        }
    }

    impl<'a> EffectBodies<'a> for TestBodies<'a> {
        fn ask_body(
            &mut self,
            inst: EffectInst,
            _alloc: Alloc<'a>,
        ) -> Result<Answer<BodyOrSummary<'_, 'a>, EffectNeed>, EffectDriverError> {
            self.ask_count += 1;
            let Some((_, body)) = self.parsed.iter().find(|(k, _)| *k == inst) else {
                return Ok(Answer::Need(EffectNeed::Body(inst)));
            };
            let verified = verify(body).expect("test body verifies");
            if inst == self.root {
                return Ok(Answer::Have(BodyOrSummary::RootBody(verified)));
            }
            let tys = self.tys.view();
            Ok(Answer::Have(BodyOrSummary::Body {
                body: verified,
                tys,
                summary: FnEffectSummary::unmarked(&[], tys),
            }))
        }
    }

    #[test]
    fn fast_path_skips_unmarked_body_without_scanning() {
        let h = heap();
        let alloc = h.alloc();
        let world = TestWorld { tys: make_types(alloc) };
        let view = make_body_view(K_UNMARKED);
        let checked = make_checked(&[K_BUMP, K_CELL_SET], alloc);
        let owner_summary = FnEffectSummary::unmarked(&[], checked.types.view());
        let mut bodies = TestBodies::new(EffectInst::Item(K_UNMARKED), &[], alloc);

        let outcome = check_body_effects(view, &checked, owner_summary, &world, &mut bodies, alloc);
        assert!(matches!(outcome, EffectCheckOutcome::Clean), "unexpected outcome: {outcome:?}");
        assert_eq!(bodies.ask_count, 0, "fast path must not request or scan any body");

        let bad_summary = FnEffectSummary {
            declared: ItemRow::Malformed(MarkError::UnknownWord),
            param_effects: &[],
            inputs: &[],
            input_tys: checked.types.view(),
        };
        let malformed = check_body_effects(view, &checked, bad_summary, &world, &mut bodies, alloc);
        assert!(matches!(malformed, EffectCheckOutcome::Malformed(MarkError::UnknownWord)));
        assert_eq!(bodies.ask_count, 0);
    }

    #[test]
    fn pure_fn_mutating_mut_ref_passes() {
        let h = heap();
        let alloc = h.alloc();
        let world = TestWorld { tys: make_types(alloc) };
        let view = make_body_view(K_BUMP_MUT);
        let checked = make_checked(&[], alloc);
        let owner_summary = FnEffectSummary {
            declared: PURE_ROW,
            param_effects: &[],
            inputs: &[],
            input_tys: checked.types.view(),
        };
        let mut bodies = TestBodies::new(
            EffectInst::Item(K_BUMP_MUT),
            &[(EffectInst::Item(K_BUMP_MUT), BUMP_MUT_BODY)],
            alloc,
        );

        let outcome = check_body_effects(view, &checked, owner_summary, &world, &mut bodies, alloc);
        assert!(matches!(outcome, EffectCheckOutcome::Clean), "unexpected outcome: {outcome:?}");
        assert_eq!(bodies.ask_count, 1);
    }

    #[test]
    fn pure_fn_interior_mut_cast_fails_with_witness_chain() {
        let h = heap();
        let alloc = h.alloc();
        let world = TestWorld { tys: make_types(alloc) };
        let view = make_body_view(K_OUTER);
        let checked = make_checked(&[K_BUMP], alloc);
        let owner_summary = FnEffectSummary {
            declared: PURE_ROW,
            param_effects: &[],
            inputs: &[],
            input_tys: checked.types.view(),
        };
        let mut bodies = TestBodies::new(
            EffectInst::Item(K_OUTER),
            &[
                (EffectInst::Item(K_OUTER), OUTER_BODY),
                (EffectInst::Item(K_BUMP), BUMP_BODY),
                (EffectInst::Item(K_CELL_SET), CELL_SET_BODY),
            ],
            alloc,
        );

        let outcome = check_body_effects(view, &checked, owner_summary, &world, &mut bodies, alloc);
        let EffectCheckOutcome::Violations(findings) = outcome else {
            panic!("expected Violations, got {outcome:?}");
        };
        assert_eq!(findings.len(), 1);
        let f = &findings[0];
        assert_eq!(f.word, EffectSet::STATE);
        assert_eq!(f.span, Span { lo: 0, hi: 8 });
        let chain_bodies: AVec<'_, EffectInst> = {
            let mut v = Vec::new_in(alloc);
            for s in f.chain.iter() {
                v.push(s.body);
            }
            v
        };
        assert_eq!(
            chain_bodies.as_slice(),
            &[EffectInst::Item(K_OUTER), EffectInst::Item(K_BUMP), EffectInst::Item(K_CELL_SET)]
        );
        assert_eq!(f.chain.last().map(|s| s.witness.cause), Some(Cause::Op(Op::SharedToMut)));
        assert!(f.message.as_str().contains("outer"), "msg: {}", f.message.as_str());
        assert!(f.message.as_str().contains("bump"), "msg: {}", f.message.as_str());
        assert!(f.message.as_str().contains("Cell::set"), "msg: {}", f.message.as_str());
        assert!(f.message.as_str().contains("@5..9"), "msg: {}", f.message.as_str());
        assert!(
            f.message.as_str().contains("shared-to-mutable pointer cast"),
            "msg: {}",
            f.message.as_str()
        );
    }

    #[test]
    fn pure_fn_static_mut_and_noalloc_alloc_fail_with_witness_chain() {
        let h = heap();
        let alloc = h.alloc();
        let world = TestWorld { tys: make_types(alloc) };

        // 1. `static mut` inside `#[blaze::pure]` fails with `STATE` and names `GLOBAL`.
        let view = make_body_view(K_TOUCH_STATIC);
        let checked = make_checked(&[], alloc);
        let pure_summary = FnEffectSummary {
            declared: PURE_ROW,
            param_effects: &[],
            inputs: &[],
            input_tys: checked.types.view(),
        };
        let mut bodies = TestBodies::new(
            EffectInst::Item(K_TOUCH_STATIC),
            &[(EffectInst::Item(K_TOUCH_STATIC), TOUCH_STATIC_BODY)],
            alloc,
        );
        let outcome = check_body_effects(view, &checked, pure_summary, &world, &mut bodies, alloc);
        let EffectCheckOutcome::Violations(findings) = outcome else {
            panic!("expected static mut violation, got {outcome:?}");
        };
        assert_eq!(findings.len(), 1);
        assert_eq!(findings[0].word, EffectSet::STATE);
        assert_eq!(findings[0].span, Span { lo: 2, hi: 8 });
        assert_eq!(
            findings[0].chain.first().map(|s| s.witness.cause),
            Some(Cause::Op(Op::MutableStatic(K_STATIC_MUT)))
        );
        assert!(findings[0].message.as_str().contains("static mut GLOBAL"), "msg: {}", findings[0].message.as_str());

        // 2. Foreign alloc inside `#[blaze::noalloc]` fails with `ALLOC` and callee chain.
        let view = make_body_view(K_ALLOC_WRAPPER);
        let checked = make_checked(&[K_ALLOC_HELPER], alloc);
        let noalloc_summary = FnEffectSummary {
            declared: NOALLOC_ROW,
            param_effects: &[],
            inputs: &[],
            input_tys: checked.types.view(),
        };
        let mut bodies = TestBodies::new(
            EffectInst::Item(K_ALLOC_WRAPPER),
            &[
                (EffectInst::Item(K_ALLOC_WRAPPER), ALLOC_WRAPPER_BODY),
                (EffectInst::Item(K_ALLOC_HELPER), ALLOC_HELPER_BODY),
            ],
            alloc,
        );
        let outcome = check_body_effects(view, &checked, noalloc_summary, &world, &mut bodies, alloc);
        let EffectCheckOutcome::Violations(findings) = outcome else {
            panic!("expected alloc violation, got {outcome:?}");
        };
        assert_eq!(findings.len(), 1);
        assert_eq!(findings[0].word, EffectSet::ALLOC);
        assert_eq!(findings[0].chain.len(), 2);
        assert_eq!(findings[0].chain[0].body, EffectInst::Item(K_ALLOC_WRAPPER));
        assert_eq!(findings[0].chain[1].body, EffectInst::Item(K_ALLOC_HELPER));
        assert_eq!(findings[0].chain[1].witness.cause, Cause::Row(RowFrom::Foreign));
        assert!(findings[0].message.as_str().contains("alloc_wrapper"), "msg: {}", findings[0].message.as_str());
        assert!(findings[0].message.as_str().contains("alloc_helper"), "msg: {}", findings[0].message.as_str());
        assert!(
            findings[0].message.as_str().contains("foreign function call"),
            "msg: {}",
            findings[0].message.as_str()
        );
    }

    #[test]
    fn pure_type_param_bound_refuses_impure_closure_and_accepts_pure_one() {
        let h = heap();
        let alloc = h.alloc();
        let world = TestWorld { tys: make_types(alloc) };

        // 1. Impure closure capturing `&Cell<u32>` passed to `map<#[blaze::pure] F>(f: F)` fails.
        let view_impure = make_body_view(K_CALLER_IMPURE);
        let checked_impure = make_checked(&[K_MAP], alloc);
        let summary_impure = FnEffectSummary::unmarked(&[], checked_impure.types.view());
        let mut bodies_impure = TestBodies::new(
            EffectInst::Item(K_CALLER_IMPURE),
            &[
                (EffectInst::Item(K_CALLER_IMPURE), CALLER_IMPURE_BODY),
                (EffectInst::Closure { owner: K_CALLER_IMPURE, ordinal: 0 }, IMPURE_CLOSURE_BODY),
                (EffectInst::Item(K_CELL_SET), CELL_SET_BODY),
            ],
            alloc,
        );
        let outcome = check_body_effects(
            view_impure,
            &checked_impure,
            summary_impure,
            &world,
            &mut bodies_impure,
            alloc,
        );
        let EffectCheckOutcome::Violations(findings) = outcome else {
            panic!("expected impure closure violation, got {outcome:?}");
        };
        assert_eq!(findings.len(), 1);
        let f = &findings[0];
        assert_eq!(f.word, EffectSet::STATE);
        assert_eq!(f.span, Span { lo: 10, hi: 30 });
        assert_eq!(f.chain.len(), 2);
        assert_eq!(f.chain[0].body, EffectInst::Closure { owner: K_CALLER_IMPURE, ordinal: 0 });
        assert_eq!(f.chain[1].body, EffectInst::Item(K_CELL_SET));
        assert_eq!(f.chain[1].witness.cause, Cause::Op(Op::SharedToMut));
        assert!(f.message.as_str().contains("argument #0"), "msg: {}", f.message.as_str());
        assert!(
            f.message.as_str().contains("caller_impure::{closure#0}"),
            "msg: {}",
            f.message.as_str()
        );
        assert!(f.message.as_str().contains("Cell::set"), "msg: {}", f.message.as_str());

        // 2. Pure closure `|| 7` passed to `map<#[blaze::pure] F>(f: F)` passes cleanly.
        let view_pure = make_body_view(K_CALLER_PURE);
        let checked_pure = make_checked(&[K_MAP], alloc);
        let summary_pure = FnEffectSummary::unmarked(&[], checked_pure.types.view());
        let mut bodies_pure = TestBodies::new(
            EffectInst::Item(K_CALLER_PURE),
            &[
                (EffectInst::Item(K_CALLER_PURE), CALLER_PURE_BODY),
                (EffectInst::Closure { owner: K_CALLER_PURE, ordinal: 0 }, PURE_CLOSURE_BODY),
            ],
            alloc,
        );
        let outcome = check_body_effects(
            view_pure,
            &checked_pure,
            summary_pure,
            &world,
            &mut bodies_pure,
            alloc,
        );
        assert!(matches!(outcome, EffectCheckOutcome::Clean), "unexpected outcome: {outcome:?}");

        // 3. `#[blaze::pure] fn map_self<#[blaze::pure] F>(f: F) { f() }` accepts calling `f`,
        // while removing the `#[blaze::pure]` bound on `F` flips it to a violation (`Unseen::Generic`).
        let view_self = make_body_view(K_MAP_SELF_CALL);
        let checked_self = make_checked(&[], alloc);
        let summary_self = FnEffectSummary {
            declared: PURE_ROW,
            param_effects: MAP_PARAM_EFFECTS,
            inputs: MAP_INPUTS,
            input_tys: checked_self.types.view(),
        };
        let mut bodies_self = TestBodies::new(
            EffectInst::Item(K_MAP_SELF_CALL),
            &[(EffectInst::Item(K_MAP_SELF_CALL), MAP_SELF_CALL_BODY)],
            alloc,
        );
        let outcome = check_body_effects(
            view_self,
            &checked_self,
            summary_self,
            &world,
            &mut bodies_self,
            alloc,
        );
        assert!(matches!(outcome, EffectCheckOutcome::Clean), "unexpected outcome: {outcome:?}");

        let unmarked_param_summary = FnEffectSummary {
            declared: PURE_ROW,
            param_effects: &[],
            inputs: MAP_INPUTS,
            input_tys: checked_self.types.view(),
        };
        let mut bodies_unbounded = TestBodies::new(
            EffectInst::Item(K_MAP_SELF_CALL),
            &[(EffectInst::Item(K_MAP_SELF_CALL), MAP_SELF_CALL_BODY)],
            alloc,
        );
        let rejected = check_body_effects(
            view_self,
            &checked_self,
            unmarked_param_summary,
            &world,
            &mut bodies_unbounded,
            alloc,
        );
        let EffectCheckOutcome::Violations(findings) = rejected else {
            panic!("expected unbounded generic param violation, got {rejected:?}");
        };
        assert_eq!(findings.len(), 1);
        assert_eq!(findings[0].chain.first().map(|s| s.witness.cause), Some(Cause::Unseen(Unseen::Generic)));
    }
}
