//! Front-end driver for `blaze-effects` (`docs/plan/design/effect-check.md`).
//!
//! Bridges [`blaze_typeck`] (`BodyView`, `Checked`, `PTys`, `PNode`) and [`super::heads::FnHead`]
//! effect summaries to [`blaze_effects`]:
//! - [`CheckedEffectFacts`]: implements [`blaze_effects::facts::EffectFacts`] over a body's
//!   portable type table and a sans-IO [`EffectProvider`], mapping `#[blaze::pure]`,
//!   `#[blaze::noalloc]`, `#[blaze::nopanic]`, `#[blaze::nonblocking]`, and `#[blaze::expect(..)]`
//!   on both the owner function (`FnHead::authority`) and generic type parameters
//!   (`FnHead::effect_type_params`, resolved through `FnHead::inputs[arg] -> PNode::Param(ix)`).
//! - [`check_body_effects_with_solver`]: skips unmarked legacy bodies with no bounded callees,
//!   reports malformed attributes without silent fallback (rule 3), and otherwise scans, solves
//!   SCCs bottom-up, judges declared rows and bounded call arguments, and formats crisp findings
//!   with full witness chains down to the primitive effect site.
#![blaze::sans_io]

use core::fmt::{self, Write};

use blaze_typeck::typed_body::{AirTy, Callee, ItemId, PlaceId, PortableTy, Range, Span, VerifiedAirBody};
use blaze_effects::check::{
    ArgViolation, Declared, Step, Violation, chain, check_bound_args, check_declared, judge,
};
use blaze_effects::facts::{Answer, DropStyle, EffectFacts, RowFrom, Shape, StaticKind, Target, Unseen};
use blaze_effects::marks::{ItemRow, MarkError};
use blaze_effects::scan::{Cause, Op, ScanError, scan};
use blaze_effects::solve::{Known, SolveError, Solver, Source, Summary};
use blaze_effects::{EffectError, EffectSet};
use blaze_own::Alloc;
use blaze_own::cap::{String, Vec as CapVec};

use crate::guarded::{Covariant, guard};
use blaze_typeck::{ItemKey, List, Mutbl, PNode, PTy, PTys};

/// Maximum wrapper indirections (`PNode::Pat`, `PNode::Ref`, `PNode::Param`) peeled in one type
/// lookup so cyclic or pathological type tables stay bounded (rule 18).
const MAX_TYPE_UNWRAP_DEPTH: usize = 16;

/// Effect contract summary extracted from one function's [`FnHead`](super::heads::FnHead).
///
/// Carries the owner function's own effect declaration (`FnHead::authority`) and the effect bounds
/// placed on its generic type parameters (`FnHead::effect_type_params`), together with the
/// signature's input parameter types (`FnHead::inputs`) so [`EffectFacts::bound`] can resolve call
/// argument `arg` to `PNode::Param(ix)` and look up `ix` in `param_effects`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FnEffectSummary<'a> {
    /// Declared effect row on the function item itself (`FnHead::authority`).
    pub(crate) declared: ItemRow,
    /// Effect bounds declared on generic type parameters `(param_index, row)`
    /// (`FnHead::effect_type_params`).
    pub(crate) param_effects: &'a [(u32, ItemRow)],
    /// Explicit pointer bounds by formal input slot, including the receiver.
    pub(crate) pointer_bounds: &'a [(u32, EffectSet)],
    /// Input parameter types from `FnHead::inputs` in call argument order.
    pub(crate) inputs: &'a [PTy],
    /// Portable type table indexed by `inputs`.
    pub(crate) input_tys: PTys<'a>,
}

impl<'a> FnEffectSummary<'a> {
    /// An unmarked summary with no generic parameter effect bounds.
    pub(crate) const fn unmarked(inputs: &'a [PTy], input_tys: PTys<'a>) -> Self {
        Self { declared: ItemRow::Unmarked, param_effects: &[], pointer_bounds: &[], inputs, input_tys }
    }

    /// Whether a generic or pointer parameter needs a call-site effect check.
    pub(crate) fn has_param_bounds(&self) -> bool {
        !self.param_effects.is_empty() || !self.pointer_bounds.is_empty()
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

    /// Resolve the formal slot first. Only generic bounds need a type parameter index.
    pub(crate) fn arg_bound(&self, arg: u32, callee: ItemKey) -> Result<Option<EffectSet>, EffectDriverError> {
        if let Ok(i) = self.pointer_bounds.binary_search_by_key(&arg, |&(slot, _)| slot)
            && let Some(&(_, bound)) = self.pointer_bounds.get(i)
        {
            return Ok(Some(bound));
        }
        if self.param_effects.is_empty() {
            return Ok(None);
        }
        let Some(arg_ix) = usize::try_from(arg).ok() else {
            return Ok(None);
        };
        let Some(&input_ty) = self.inputs.get(arg_ix) else {
            return Ok(None);
        };
        let Some(param_ix) = resolve_param_index(self.input_tys, input_ty)? else {
            return Ok(None);
        };
        match self.param_row(param_ix) {
            ItemRow::Unmarked => Ok(None),
            ItemRow::Declared(Declared::Bound(bound) | Declared::Exact(bound))
            | ItemRow::Trusted { bound, .. } => Ok(Some(bound)),
            ItemRow::Malformed(error) => Err(EffectDriverError::MalformedParamMark { callee, param: param_ix, error }),
        }
    }
}

/// Identity of a body instance scanned and solved by [`blaze_effects`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum EffectInst {
    /// A function, method, or associated-item body, optionally specialized with interned type
    /// arguments living in [`EffectProvider::store_tys`].
    Item { key: ItemKey, args: Option<List> },
    /// Closure expression `ordinal` inside `owner`'s body (`PNode::Closure`), optionally carrying
    /// `owner`'s specialized type arguments living in [`EffectProvider::store_tys`].
    Closure { owner: ItemKey, ordinal: u32, args: Option<List> },
}

impl PartialOrd for EffectInst {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for EffectInst {
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        let key_of = |i: EffectInst| match i {
            EffectInst::Item { key, args } => (0u8, key, 0u32, args.map(|l| (l.start, l.len))),
            EffectInst::Closure { owner, ordinal, args } => (1u8, owner, ordinal, args.map(|l| (l.start, l.len))),
        };
        key_of(*self).cmp(&key_of(*other))
    }
}

impl EffectInst {
    /// Unspecialized item body instance.
    pub(crate) const fn item(key: ItemKey) -> Self {
        Self::Item { key, args: None }
    }

    /// Item body instance with optional specialized type arguments in `store_tys`.
    pub(crate) const fn item_with_args(key: ItemKey, args: Option<List>) -> Self {
        Self::Item { key, args }
    }

    /// Unspecialized closure body instance.
    pub(crate) const fn closure(owner: ItemKey, ordinal: u32) -> Self {
        Self::Closure { owner, ordinal, args: None }
    }

    /// Closure body instance with optional specialized owner type arguments in `store_tys`.
    pub(crate) const fn closure_with_args(owner: ItemKey, ordinal: u32, args: Option<List>) -> Self {
        Self::Closure { owner, ordinal, args }
    }

    /// The item key owning this body (`key` for an item, `owner` for a closure).
    pub(crate) const fn owner_key(self) -> ItemKey {
        match self {
            EffectInst::Item { key, .. } | EffectInst::Closure { owner: key, .. } => key,
        }
    }

    /// Interned specialized type arguments living in `store_tys`, if any.
    pub(crate) const fn type_args(self) -> Option<List> {
        match self {
            EffectInst::Item { args, .. } | EffectInst::Closure { args, .. } => args,
        }
    }

    /// Strips specialized type arguments so multiple specializations share one cached body IR.
    pub(crate) const fn unspecialized(self) -> Self {
        match self {
            EffectInst::Item { key, .. } => EffectInst::Item { key, args: None },
            EffectInst::Closure { owner, ordinal, .. } => EffectInst::Closure { owner, ordinal, args: None },
        }
    }
}

/// A dependency not yet materialized that the driver must build before retrying effect checking.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum EffectNeed {
    /// Function head summary (`FnHead::authority`, `effect_type_params`, `inputs`) for `ItemKey`.
    Head(ItemKey),
    /// Verified body or cached effect summary for `EffectInst`.
    Body(EffectInst),
    /// Mutability / `Freeze` classification of `static` item `ItemKey`.
    Static(ItemKey),
    /// Drop glue target for ADT `ItemKey`.
    DropGlue(ItemKey),
    /// ADT field layout needed for `transmute` pointer-freedom and `UnsafeCell` checks.
    Adt(ItemKey),
    /// Resolve a call (`Callee::Method` or generic `Callee::FnItem`) from `caller`'s body type
    /// table, copying concrete arguments into `store_tys` and resolving trait impls.
    ResolveCall {
        caller: EffectInst,
        callee: ItemKey,
        args: List,
        is_method: bool,
    },
    /// Resolve a `PNode::FnDef(callee, args)` whose arguments already live in `store_tys`.
    ResolveStoreCall {
        callee: ItemKey,
        args: List,
    },
    /// Evaluate a `const` item's scalar bit pattern (`ConstKind::Item`) for constant assert /
    /// dead-branch folding.
    ConstItem(ItemKey),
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
    MissingAirType(AirTy),
    MissingItem(ItemId),
    MissingCalleeArgs(Range),
    MissingDropWithMethod,
}

impl fmt::Display for EffectDriverError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            EffectDriverError::MissingAirType(ty) => write!(f, "missing AIR type {ty:?}"),
            EffectDriverError::MissingItem(item) => write!(f, "missing AIR item {item:?}"),
            EffectDriverError::MissingCalleeArgs(args) => write!(f, "missing AIR call arguments {args:?}"),
            EffectDriverError::MissingDropWithMethod => f.write_str("missing the DropWith lang trait method"),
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

/// Terminal failure of [`check_body_effects_with_solver`]; never silently treated as clean (rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum EffectCheckError {
    Driver(EffectDriverError),
    DerefOfNonPointer { inst: EffectInst, place: PlaceId, ty: AirTy },
    IndexOfNonArray { inst: EffectInst, place: PlaceId, ty: AirTy },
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
                write!(f, "{inst:?}: deref of non-pointer place {place:?} of type t{}", ty.0)
            }
            EffectCheckError::IndexOfNonArray { inst, place, ty } => {
                write!(f, "{inst:?}: index of non-array place {place:?} of type t{}", ty.0)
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
    fn drop_with_method(&self) -> Option<ItemKey>;
    /// Only the sysroot's range and resolved iterator method with the scanner's Option tags.
    fn is_range_adt(&self, adt: ItemKey) -> bool;
    fn is_range_next(&self, caller: EffectInst, method: ItemKey, args: List) -> bool;
    /// Function effect summary for `key`, or `None` if `key` has no function head.
    fn fn_summary(&self, key: ItemKey) -> Result<Answer<Option<FnEffectSummary<'_>>, EffectNeed>, EffectDriverError>;

    /// Mutability / `Freeze` classification of `static` item `key`.
    fn static_kind(&self, key: ItemKey) -> Result<Answer<StaticKind, EffectNeed>, EffectDriverError>;

    /// Resolves a direct fn item, trait method, or intrinsic call to its [`Target`].
    fn resolve_callee(&self, callee: EffectCallee) -> Result<Answer<Target<EffectInst>, EffectNeed>, EffectDriverError>;

    /// Resolves a call occurring inside `caller`, allowing trait-method impl selection and generic
    /// type-argument specialization using `caller`'s body type table and `caller.type_args()`.
    fn resolve_call_in(
        &self,
        _caller: EffectInst,
        callee: EffectCallee,
    ) -> Result<Answer<Target<EffectInst>, EffectNeed>, EffectDriverError> {
        self.resolve_callee(callee)
    }

    /// Resolves a `PNode::FnDef(key, args)` whose `args` already live in [`Self::store_tys`].
    fn resolve_store_fn_def(
        &self,
        key: ItemKey,
        args: List,
    ) -> Result<Answer<Target<EffectInst>, EffectNeed>, EffectDriverError> {
        self.resolve_callee(EffectCallee::FnItem { key, args })
    }

    /// Shared store portable type table holding `EffectInst::type_args()` and `adt_fields()` types.
    fn store_tys(&self) -> PTys<'_> {
        PTys::EMPTY
    }

    /// Whether `adt` is the `owned_box` (`Box<T>`) lang item (`Shape::Boxed`).
    fn is_box_adt(&self, _adt: ItemKey) -> bool {
        false
    }

    /// Whether `adt` is the `non_null` (`core::ptr::NonNull<T>`) lang item.
    fn is_non_null_adt(&self, _adt: ItemKey) -> bool {
        false
    }

    /// Whether `adt` is the `unsafe_cell` (`core::cell::UnsafeCell<T>`) lang item.
    fn is_unsafe_cell_adt(&self, _adt: ItemKey) -> bool {
        false
    }

    /// Whether `adt` is `core::num::nonzero::NonZero<T>` (always pointer-free: `ZeroablePrimitive`
    /// is sealed to primitive integers and `char`).
    fn is_nonzero_adt(&self, _adt: ItemKey) -> bool {
        false
    }

    /// Whether `adt` is `core::sync::atomic::Atomic<T>` (pointer-free whenever `T` is pointer-free).
    fn is_atomic_adt(&self, _adt: ItemKey) -> bool {
        false
    }

    /// Whether `adt` is `core::mem::MaybeUninit<T>` (`#[lang = "maybe_uninit"]`).
    fn is_maybe_uninit_adt(&self, _adt: ItemKey) -> bool {
        false
    }

    /// Whether `adt` is `core::mem::ManuallyDrop<T>` (`#[lang = "manually_drop"]`).
    fn is_manually_drop_adt(&self, _adt: ItemKey) -> bool {
        false
    }

    /// Evaluates a `const` item (`ConstKind::Item`) to its scalar bit pattern if statically known.
    fn const_item_scalar(
        &self,
        _key: ItemKey,
    ) -> Result<Answer<Option<u128>, EffectNeed>, EffectDriverError> {
        Ok(Answer::Have(None))
    }

    /// Fields of ADT `adt` (whose `field.ty` handles live in [`Self::store_tys`]), or `None` if
    /// unavailable after an attempted load.
    fn adt_fields(
        &self,
        _adt: ItemKey,
    ) -> Result<Answer<Option<&[blaze_typeck::Field]>, EffectNeed>, EffectDriverError> {
        Ok(Answer::Have(None))
    }

    /// Whether `key` is one of the `Fn::call` / `FnMut::call_mut` / `FnOnce::call_once` lang trait
    /// methods (dispatched through [`EffectFacts::callable`] on `args[0]`).
    fn is_fn_trait_method(&self, _key: ItemKey) -> bool {
        false
    }

    /// Whether this item is declared on a trait, including receiverless associated functions.
    fn is_trait_method(&self, key: ItemKey) -> bool;

    /// Whether `key` is `core::intrinsics::transmute` or `transmute_unchecked` (pure on
    /// pointer-free scalars/ADTs/arrays, shared-to-shared Freeze refs, and `NonNull` <-> `*mut`).
    fn is_transmute_intrinsic(&self, _key: ItemKey) -> bool {
        false
    }

    /// Whether `key` is `core::intrinsics::const_eval_select` (dispatched at runtime to `G`, the
    /// third type parameter `args[2]`).
    fn is_const_eval_select_intrinsic(&self, _key: ItemKey) -> bool {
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

    /// Formats a human-readable name for body instance `inst` into `out`.
    fn format_inst(&self, inst: EffectInst, out: &mut dyn Write) {
        match inst {
            EffectInst::Item { key: k, .. } => {
                let _ = write!(out, "item#{:x}", k.0);
            }
            EffectInst::Closure { owner, ordinal, .. } => {
                let _ = write!(out, "item#{:x}::{{closure#{ordinal}}}", owner.0);
            }
        }
    }

    /// Formats a human-readable name for item `key` (such as a `static`) into `out`.
    fn format_item(&self, key: ItemKey, out: &mut dyn Write) {
        let _ = write!(out, "item#{:x}", key.0);
    }

    /// The refusal that prevented this body's effect scan, if the driver attempted it.
    fn body_refusal(&self, inst: EffectInst) -> Option<&dyn fmt::Display>;
}

/// A direct AIR call resolved into the effect provider's item and type tables.
#[derive(Clone, Copy)]
pub(crate) enum EffectCallee {
    FnItem { key: ItemKey, args: List },
    Method { key: ItemKey, args: List },
    Intrinsic { key: ItemKey, args: List },
}

/// Callable provenance retained when AIR erases a callback's row or coerces
/// a function item or closure to a pointer.
#[derive(Clone, Copy)]
pub(crate) enum Callback {
    Bound(EffectSet),
    Reified(AirTy),
}

pub(crate) struct EffectAir<'a> {
    /// The defining body's target travels with its AIR, including cached callees.
    pub layout: blaze_ty::TargetLayout,
    pub air: crate::guarded::Covariant<'a, blaze_build::LoweredAir<Alloc<'a>>>,
    pub ground: blaze_typeck::PortableTys<'a>,
    pub calls: Covariant<'a, CapVec<(Range, List)>>,
    pub callbacks: Covariant<'a, CapVec<(AirTy, Callback)>>,
    pub drops: Covariant<'a, CapVec<((AirTy, AirTy), List)>>,
}

#[derive(Clone, Copy)]
pub(crate) struct EffectAirView<'a> {
    pub layout: blaze_ty::TargetLayout,
    pub body: VerifiedAirBody<'a>,
    pub ground: PTys<'a>,
    pub ground_types: &'a [PTy],
    pub calls: &'a [(Range, List)],
    pub callbacks: &'a [(AirTy, Callback)],
    pub drops: &'a [((AirTy, AirTy), List)],
}

impl EffectAir<'_> {
    pub fn view(&self) -> Result<EffectAirView<'_>, blaze_typeck::typed_body::BodyError> {
        Ok(EffectAirView {
            layout: self.layout,
            body: self.air.body.verify()?,
            ground: self.ground.view(),
            ground_types: &self.air.ground_types,
            calls: &self.calls,
            callbacks: &self.callbacks,
            drops: &self.drops,
        })
    }
}

/// What [`EffectBodies::ask_body`] returns for one body instance.
pub(crate) enum BodyOrSummary<'s> {
    /// The root body, scanned with the summary passed to [`check_body_effects_with_solver`].
    RootBody(EffectAirView<'s>),
    /// A callee or closure body to scan, together with its portable type table and effect summary.
    Body {
        body: EffectAirView<'s>,
        summary: FnEffectSummary<'s>,
    },
    /// A previously settled summary loaded from a cached `EffectSummary` record.
    Summary(Summary<EffectInst>),
}

/// Supplies verified bodies or cached summaries for instances reached during effect solving.
pub(crate) trait EffectBodies {
    fn ask_body(
        &mut self,
        inst: EffectInst,
    ) -> Result<Answer<BodyOrSummary<'_>, EffectNeed>, EffectDriverError>;
}

/// Portable type table namespace for [`CheckedEffectFacts`]: handles from the scanned body's own
/// table vs handles living in [`EffectProvider::store_tys`] (`EffectInst::type_args()` and ADT
/// field signatures).
#[derive(Clone, Copy, PartialEq, Eq)]
enum TySpace {
    Body,
    Store,
}

/// Maximum ADT generic arguments unpacked on the stack while checking `transmute` pointer-freedom
/// or `UnsafeCell` reachability (rule 18).
const MAX_ADT_ENV_ARGS: usize = 16;

/// Answers scanner questions from verified AIR with the frontend's grounded type identities.
pub(crate) struct CheckedEffectFacts<'b, 's, 'p, P: EffectProvider> {
    air: EffectAirView<'b>,
    inst: EffectInst,
    owner: ItemKey,
    owner_summary: FnEffectSummary<'s>,
    store_tys: PTys<'p>,
    type_args: &'p [PTy],
    provider: &'p P,
}

impl<'b, 's, 'p, P: EffectProvider> CheckedEffectFacts<'b, 's, 'p, P> {
    pub(crate) fn from_parts(
        air: EffectAirView<'b>,
        inst: EffectInst,
        owner_summary: FnEffectSummary<'s>,
        provider: &'p P,
    ) -> Self {
        let store_tys = provider.store_tys();
        let type_args = inst
            .type_args()
            .and_then(|l| store_tys.list(l).ok())
            .unwrap_or(&[]);
        Self { air, inst, owner: inst.owner_key(), owner_summary, store_tys, type_args, provider }
    }

    fn item_key(&self, item: ItemId) -> Result<ItemKey, EffectDriverError> {
        self.air.body.view().refs.get(item.index()).map(|r| ItemKey(r.fingerprint().0))
            .ok_or(EffectDriverError::MissingItem(item))
    }

    fn ground_ty(&self, ty: AirTy) -> Result<PTy, EffectDriverError> {
        self.air.ground_types.get(ty.index()).copied().ok_or(EffectDriverError::MissingAirType(ty))
    }

    fn scalar_node(&self, ty: AirTy) -> Option<(PNode, u8)> {
        let Ok((_, _, node)) = self.ground_ty(ty).and_then(|ty| self.resolve_in(TySpace::Body, ty, &[])) else {
            return None;
        };
        let Ok(bits) = u8::try_from(self.air.layout.ptr_bits()) else { return None };
        Some((node, bits))
    }

    fn node(&self, ty: PTy) -> Result<PNode, EffectDriverError> {
        self.air.ground.node(ty).map_err(|_| EffectDriverError::MissingType(ty))
    }

    fn ty_list(&self, list: List) -> Result<&'b [PTy], EffectDriverError> {
        self.air.ground.list(list).map_err(|_| EffectDriverError::MissingTypeList(list))
    }

    fn call_target(&self, callee: Callee) -> Result<EffectCallee, EffectDriverError> {
        let (item, args) = match callee {
            Callee::FnItem { item, args }
            | Callee::Method { item, args }
            | Callee::Intrinsic { item, args } => (item, args),
            Callee::Value(_) | Callee::WitnessMethod { .. } => return Err(EffectDriverError::ValueCalleeDirectly),
        };
        let key = self.item_key(item)?;
        let args = if args.is_empty() {
            List::EMPTY
        } else {
            self.air.calls.iter().find_map(|&(range, list)| (range == args).then_some(list))
                .ok_or(EffectDriverError::MissingCalleeArgs(args))?
        };
        Ok(match callee {
            Callee::Intrinsic { .. } => EffectCallee::Intrinsic { key, args },
            // AIR's call form describes the syntax. `f(...)` and `T::default()` can both
            // carry a trait item even though neither was written with a method receiver.
            Callee::Method { .. } => EffectCallee::Method { key, args },
            Callee::FnItem { .. } if self.provider.is_trait_method(key) => EffectCallee::Method { key, args },
            Callee::FnItem { .. } => EffectCallee::FnItem { key, args },
            Callee::Value(_) | Callee::WitnessMethod { .. } => return Err(EffectDriverError::ValueCalleeDirectly),
        })
    }

    fn node_in(&self, space: TySpace, ty: PTy) -> Result<PNode, EffectDriverError> {
        match space {
            TySpace::Body => self.node(ty),
            TySpace::Store => self.store_tys.get(ty).copied().ok_or(EffectDriverError::MissingType(ty)),
        }
    }

    fn list_in(&self, space: TySpace, list: List) -> Result<&[PTy], EffectDriverError> {
        match space {
            TySpace::Body => self.ty_list(list),
            TySpace::Store => self.store_tys.list(list).map_err(|_| EffectDriverError::MissingTypeList(list)),
        }
    }

    fn resolve_in(
        &self,
        mut space: TySpace,
        mut ty: PTy,
        env: &[(TySpace, PTy)],
    ) -> Result<(TySpace, PTy, PNode), EffectDriverError> {
        let mut active_env = env;
        for _ in 0..MAX_TYPE_UNWRAP_DEPTH {
            let node = self.node_in(space, ty)?;
            if let PNode::Pat(base, _) = node {
                ty = base;
                continue;
            }
            if let PNode::Param(ix) = node {
                if let Ok(i) = usize::try_from(ix) {
                    if let Some(&(next_space, next_ty)) = active_env.get(i) {
                        space = next_space;
                        ty = next_ty;
                        // Once substituted from an ADT's field env, fall back to the
                        // instance's own `type_args` for any outer params inside `next_ty`.
                        active_env = &[];
                        continue;
                    }
                    if space == TySpace::Body {
                        if let Some(&inst_ty) = self.type_args.get(i) {
                            space = TySpace::Store;
                            ty = inst_ty;
                            continue;
                        }
                    }
                }
            }
            return Ok((space, ty, node));
        }
        Err(EffectDriverError::TypeCycle(ty))
    }

    fn is_pointer_free(
        &self,
        space: TySpace,
        ty: PTy,
        env: &[(TySpace, PTy)],
        depth: usize,
    ) -> Result<Answer<bool, EffectNeed>, EffectDriverError> {
        if depth >= MAX_TYPE_UNWRAP_DEPTH {
            return Ok(Answer::Have(false));
        }
        let (sp, _, node) = self.resolve_in(space, ty, env)?;
        match node {
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::FnDef(_, _)
            | PNode::ConstValue { .. }
            | PNode::ConstParam(_) => Ok(Answer::Have(true)),
            PNode::Tuple(list) => {
                let elems = self.list_in(sp, list)?;
                for i in 0..elems.len() {
                    if let Some(&elem) = elems.get(i) {
                        match self.is_pointer_free(sp, elem, &[], depth + 1)? {
                            Answer::Have(true) => {}
                            other @ (Answer::Have(false) | Answer::Need(_)) => return Ok(other),
                        }
                    }
                }
                Ok(Answer::Have(true))
            }
            PNode::Array(elem, _) => self.is_pointer_free(sp, elem, &[], depth + 1),
            PNode::Adt(adt, args) => {
                if self.provider.is_nonzero_adt(adt) {
                    return Ok(Answer::Have(true));
                }
                if self.provider.is_atomic_adt(adt) {
                    let list = self.list_in(sp, args)?;
                    return match list.get(0).copied() {
                        Some(inner) => self.is_pointer_free(sp, inner, &[], depth + 1),
                        None => Ok(Answer::Have(false)),
                    };
                }
                let fields = match self.provider.adt_fields(adt)? {
                    Answer::Have(Some(f)) => f,
                    Answer::Have(None) => return Ok(Answer::Have(false)),
                    Answer::Need(need) => return Ok(Answer::Need(need)),
                };
                if fields.is_empty() {
                    return Ok(Answer::Have(true));
                }
                let list = self.list_in(sp, args)?;
                let mut child_env = [(TySpace::Body, PTy(0)); MAX_ADT_ENV_ARGS];
                let Some(child) = child_env.get_mut(..list.len()) else {
                    return Ok(Answer::Have(false));
                };
                for (slot, &arg) in child.iter_mut().zip(list) {
                    *slot = (sp, arg);
                }
                for f in fields {
                    match self.is_pointer_free(TySpace::Store, f.ty, child, depth + 1)? {
                        Answer::Have(true) => {}
                        other @ (Answer::Have(false) | Answer::Need(_)) => return Ok(other),
                    }
                }
                Ok(Answer::Have(true))
            }
            PNode::Record(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..) | PNode::Ptr(..)
            | PNode::Slice(..) | PNode::Pat(..) | PNode::FnPtr(..) | PNode::Closure { .. }
            | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. }
            | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::Dynamic(..) | PNode::ExTrait(..)
            | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => Ok(Answer::Have(false)),
        }
    }

    fn ty_has_unsafe_cell(
        &self,
        space: TySpace,
        ty: PTy,
        env: &[(TySpace, PTy)],
        depth: usize,
    ) -> Result<Answer<bool, EffectNeed>, EffectDriverError> {
        if depth >= MAX_TYPE_UNWRAP_DEPTH {
            return Ok(Answer::Have(true));
        }
        let (sp, _, node) = self.resolve_in(space, ty, env)?;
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
            | PNode::FnPtr(_, _)
            | PNode::FnDef(_, _)
            | PNode::ConstValue { .. }
            | PNode::ConstParam(_)
            | PNode::Foreign(_) => Ok(Answer::Have(false)),
            PNode::Array(elem, _) | PNode::Slice(elem) => self.ty_has_unsafe_cell(sp, elem, &[], depth + 1),
            PNode::Tuple(list) => {
                let elems = self.list_in(sp, list)?;
                for i in 0..elems.len() {
                    if let Some(&elem) = elems.get(i) {
                        match self.ty_has_unsafe_cell(sp, elem, &[], depth + 1)? {
                            Answer::Have(false) => {}
                            other @ (Answer::Have(true) | Answer::Need(_)) => return Ok(other),
                        }
                    }
                }
                Ok(Answer::Have(false))
            }
            PNode::Adt(adt, args) => {
                if self.provider.is_unsafe_cell_adt(adt) {
                    return Ok(Answer::Have(true));
                }
                let fields = match self.provider.adt_fields(adt)? {
                    Answer::Have(Some(f)) => f,
                    Answer::Have(None) => return Ok(Answer::Have(true)),
                    Answer::Need(need) => return Ok(Answer::Need(need)),
                };
                if fields.is_empty() {
                    return Ok(Answer::Have(false));
                }
                let list = self.list_in(sp, args)?;
                let mut child_env = [(TySpace::Body, PTy(0)); MAX_ADT_ENV_ARGS];
                let Some(child) = child_env.get_mut(..list.len()) else {
                    return Ok(Answer::Have(true));
                };
                for (slot, &arg) in child.iter_mut().zip(list) {
                    *slot = (sp, arg);
                }
                for f in fields {
                    match self.ty_has_unsafe_cell(TySpace::Store, f.ty, child, depth + 1)? {
                        Answer::Have(false) => {}
                        other @ (Answer::Have(true) | Answer::Need(_)) => return Ok(other),
                    }
                }
                Ok(Answer::Have(false))
            }
            PNode::Record(..) | PNode::Union(..) | PNode::OutRef(..) | PNode::Pat(..)
            | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
            | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::Dynamic(..)
            | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) => Ok(Answer::Have(true)),
        }
    }

    /// Structural equality of two resolved types across `TySpace::Body` and `TySpace::Store`
    /// (bounded by `MAX_TYPE_UNWRAP_DEPTH`).
    fn tys_equal(
        &self,
        s1: TySpace,
        t1: PTy,
        s2: TySpace,
        t2: PTy,
        depth: usize,
    ) -> Result<bool, EffectDriverError> {
        if depth >= MAX_TYPE_UNWRAP_DEPTH {
            return Ok(false);
        }
        let (sp1, rt1, n1) = self.resolve_in(s1, t1, &[])?;
        let (sp2, rt2, n2) = self.resolve_in(s2, t2, &[])?;
        if sp1 == sp2 && rt1 == rt2 {
            return Ok(true);
        }
        match (n1, n2) {
            (PNode::Bool, PNode::Bool)
            | (PNode::Char, PNode::Char)
            | (PNode::Str, PNode::Str)
            | (PNode::Never, PNode::Never) => Ok(true),
            (PNode::Int(a), PNode::Int(b)) => Ok(a == b),
            (PNode::Uint(a), PNode::Uint(b)) => Ok(a == b),
            (PNode::Float(a), PNode::Float(b)) => Ok(a == b),
            (PNode::Param(a), PNode::Param(b)) => Ok(a == b),
            (PNode::ConstParam(a), PNode::ConstParam(b)) => Ok(a == b),
            (PNode::Foreign(a), PNode::Foreign(b)) => Ok(a == b),
            (PNode::Ref(m1, a), PNode::Ref(m2, b)) | (PNode::Ptr(m1, a), PNode::Ptr(m2, b)) => {
                Ok(m1 == m2 && self.tys_equal(sp1, a, sp2, b, depth + 1)?)
            }
            (PNode::Slice(a), PNode::Slice(b)) => self.tys_equal(sp1, a, sp2, b, depth + 1),
            (PNode::Array(a1, l1), PNode::Array(a2, l2)) => {
                Ok(self.tys_equal(sp1, a1, sp2, a2, depth + 1)?
                    && self.tys_equal(sp1, l1, sp2, l2, depth + 1)?)
            }
            (PNode::Tuple(l1), PNode::Tuple(l2)) => {
                let e1 = self.list_in(sp1, l1)?;
                let e2 = self.list_in(sp2, l2)?;
                if e1.len() != e2.len() {
                    return Ok(false);
                }
                for i in 0..e1.len() {
                    let (Some(x), Some(y)) = (e1.get(i).copied(), e2.get(i).copied()) else { return Ok(false) };
                    if !self.tys_equal(sp1, x, sp2, y, depth + 1)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (PNode::Adt(k1, l1), PNode::Adt(k2, l2)) if k1 == k2 => {
                let e1 = self.list_in(sp1, l1)?;
                let e2 = self.list_in(sp2, l2)?;
                if e1.len() != e2.len() {
                    return Ok(false);
                }
                for i in 0..e1.len() {
                    let (Some(x), Some(y)) = (e1.get(i).copied(), e2.get(i).copied()) else { return Ok(false) };
                    if !self.tys_equal(sp1, x, sp2, y, depth + 1)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (
                PNode::ConstValue { ty: ty1, bits: b1 },
                PNode::ConstValue { ty: ty2, bits: b2 },
            ) => Ok(b1 == b2 && self.tys_equal(sp1, ty1, sp2, ty2, depth + 1)?),
            (PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
             | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
             | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..)
             | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..)
             | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
             | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
             | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::Dynamic(..)
             | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..), _) => Ok(false),
        }
    }

    /// Whether a single-field transparent wrapper ADT `(adt_sp, adt, args)` directly wraps
    /// `(other_sp, other_ty)` as its sole payload (e.g. `NonZero<T>`, `Atomic<T>`,
    /// `MaybeUninit<T>`, `ManuallyDrop<T>`, or any 1-field ADT wrapping `T`, even when `T` is a
    /// generic `Param`).
    fn is_single_field_wrap_of(
        &self,
        adt_sp: TySpace,
        adt: ItemKey,
        args: List,
        other_sp: TySpace,
        other_ty: PTy,
    ) -> Result<Answer<bool, EffectNeed>, EffectDriverError> {
        if self.provider.is_nonzero_adt(adt)
            || self.provider.is_atomic_adt(adt)
            || self.provider.is_maybe_uninit_adt(adt)
            || self.provider.is_manually_drop_adt(adt)
        {
            let list = self.list_in(adt_sp, args)?;
            if let Some(inner) = list.get(0).copied() {
                return Ok(Answer::Have(self.tys_equal(adt_sp, inner, other_sp, other_ty, 0)?));
            }
        }
        let fields = match self.provider.adt_fields(adt)? {
            Answer::Have(Some(f)) => f,
            Answer::Have(None) => return Ok(Answer::Have(false)),
            Answer::Need(need) => return Ok(Answer::Need(need)),
        };
        let [field] = fields else { return Ok(Answer::Have(false)) };
        let list = self.list_in(adt_sp, args)?;
        let mut child_env = [(TySpace::Body, PTy(0)); MAX_ADT_ENV_ARGS];
        let Some(child) = child_env.get_mut(..list.len()) else {
            return Ok(Answer::Have(false));
        };
        for (slot, &arg) in child.iter_mut().zip(list) {
            *slot = (adt_sp, arg);
        }
        let (fs, ft, _) = self.resolve_in(TySpace::Store, field.ty, child)?;
        Ok(Answer::Have(self.tys_equal(fs, ft, other_sp, other_ty, 0)?))
    }

    fn transmute_is_pure(&self, src: PTy, dst: PTy) -> Result<Answer<bool, EffectNeed>, EffectDriverError> {
        self.transmute_is_pure_in(TySpace::Body, src, TySpace::Body, dst, 0)
    }

    fn transmute_is_pure_in(
        &self,
        src_sp: TySpace,
        src: PTy,
        dst_sp: TySpace,
        dst: PTy,
        depth: usize,
    ) -> Result<Answer<bool, EffectNeed>, EffectDriverError> {
        if depth >= MAX_TYPE_UNWRAP_DEPTH {
            return Ok(Answer::Have(false));
        }
        let (ss, st, sn) = self.resolve_in(src_sp, src, &[])?;
        let (ds, dt, dn) = self.resolve_in(dst_sp, dst, &[])?;

        // 1. Destination holds no pointers (scalars, unit enums like `Alignment`, transparent
        //    scalar wrappers like `NonZero<usize>`, owned `Atomic*` of scalars, tuples/arrays of
        //    pointer-free types). This also covers pointer-to-address extraction (`*const () ->
        //    usize` in `const_ptr::addr`, `NonNull<T> -> NonZero<usize>` in `NonNull::addr`):
        //    converting to a pointer-free value cannot fabricate a pointer or mutate memory.
        let dst_pf = match self.is_pointer_free(ds, dt, &[], 0)? {
            Answer::Have(v) => v,
            Answer::Need(need) => return Ok(Answer::Need(need)),
        };
        if dst_pf {
            return Ok(Answer::Have(true));
        }

        // 2. Shared-to-shared reference reinterpretation (`&str -> &[u8]`, `&[u8] -> &str`, etc.)
        //    where neither pointee contains `UnsafeCell`.
        if let (PNode::Ref(Mutbl::Not, p1), PNode::Ref(Mutbl::Not, p2)) = (sn, dn) {
            let c1 = match self.ty_has_unsafe_cell(ss, p1, &[], 0)? {
                Answer::Have(v) => v,
                Answer::Need(need) => return Ok(Answer::Need(need)),
            };
            if !c1 {
                let c2 = match self.ty_has_unsafe_cell(ds, p2, &[], 0)? {
                    Answer::Have(v) => v,
                    Answer::Need(need) => return Ok(Answer::Need(need)),
                };
                if !c2 {
                    return Ok(Answer::Have(true));
                }
            }
        }

        // 3. Exclusive-to-exclusive reference reinterpretation (`&mut T -> &mut U`).
        if matches!((sn, dn), (PNode::Ref(Mutbl::Mut, _), PNode::Ref(Mutbl::Mut, _))) {
            return Ok(Answer::Have(true));
        }

        // 4. `NonNull<T>` <-> `*mut T` / `&mut T` (`NonNull::as_ptr`, `NonNull::from_mut`),
        //    and `*const T` / `&T` -> `NonNull<T>` (`NonNull::from_ref`) when `T` holds no
        //    `UnsafeCell`.
        if let (PNode::Adt(adt, _), PNode::Ptr(Mutbl::Mut, _)) = (sn, dn) {
            if self.provider.is_non_null_adt(adt) {
                return Ok(Answer::Have(true));
            }
        }
        if let (PNode::Ptr(Mutbl::Mut, _) | PNode::Ref(Mutbl::Mut, _), PNode::Adt(adt, _)) = (sn, dn) {
            if self.provider.is_non_null_adt(adt) {
                return Ok(Answer::Have(true));
            }
        }
        if let (PNode::Ptr(Mutbl::Not, p) | PNode::Ref(Mutbl::Not, p), PNode::Adt(adt, _)) = (sn, dn) {
            if self.provider.is_non_null_adt(adt) {
                return match self.ty_has_unsafe_cell(ss, p, &[], 0)? {
                    Answer::Have(has_cell) => Ok(Answer::Have(!has_cell)),
                    Answer::Need(need) => Ok(Answer::Need(need)),
                };
            }
        }

        // 5. Element-wise array transmute (`[T; N] -> [MaybeUninit<T>; N]` in `[T; N]::into_iter`,
        //    `[MaybeUninit<T>; N] -> [T; N]` in `MaybeUninit::array_assume_init`).
        if let (PNode::Array(e1, _), PNode::Array(e2, _)) = (sn, dn) {
            return self.transmute_is_pure_in(ss, e1, ds, e2, depth + 1);
        }

        // 6. Generic single-field / transparent wrapper unwrap/wrap (`NonZero<T> <-> T`,
        //    `MaybeUninit<T> <-> T`, `ManuallyDrop<T> <-> T`, `UnsafeCell<T> <-> T` by value)
        //    even when `T` is an unspecialized `Param`.
        if let PNode::Adt(adt, args) = sn {
            match self.is_single_field_wrap_of(ss, adt, args, ds, dt)? {
                Answer::Have(true) => return Ok(Answer::Have(true)),
                Answer::Need(need) => return Ok(Answer::Need(need)),
                Answer::Have(false) => {}
            }
        }
        if let PNode::Adt(adt, args) = dn {
            match self.is_single_field_wrap_of(ds, adt, args, ss, st)? {
                Answer::Have(true) => return Ok(Answer::Have(true)),
                Answer::Need(need) => return Ok(Answer::Need(need)),
                Answer::Have(false) => {}
            }
        }

        Ok(Answer::Have(false))
    }

    fn callable_in(
        &self,
        mut space: TySpace,
        mut ty: PTy,
    ) -> Result<Answer<Target<EffectInst>, EffectNeed>, EffectDriverError> {
        for _ in 0..MAX_TYPE_UNWRAP_DEPTH {
            let (sp, _, node) = self.resolve_in(space, ty, &[])?;
            space = sp;
            match node {
                PNode::Ref(_, inner) => ty = inner,
                PNode::Closure { owner, ordinal, args } => {
                    let closure_args = if space == TySpace::Store && args.len != 0 {
                        Some(args)
                    } else if owner == self.owner {
                        self.inst.type_args()
                    } else {
                        None
                    };
                    return Ok(Answer::Have(Target::Body(EffectInst::closure_with_args(
                        owner,
                        ordinal,
                        closure_args,
                    ))));
                }
                PNode::FnDef(key, args) => {
                    return match space {
                        TySpace::Body => self.provider.resolve_call_in(self.inst, EffectCallee::FnItem { key, args }),
                        TySpace::Store => self.provider.resolve_store_fn_def(key, args),
                    };
                }
                PNode::FnPtr(..) => return Ok(Answer::Have(Target::Unseen(Unseen::FnPtr))),
                PNode::Param(ix) => {
                    return match self.owner_summary.param_row(ix) {
                        ItemRow::Unmarked => Ok(Answer::Have(Target::Unseen(Unseen::Generic))),
                        ItemRow::Declared(Declared::Bound(row) | Declared::Exact(row))
                        | ItemRow::Trusted { bound: row, .. } => {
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
                PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..)
                | PNode::Str | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..)
                | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..)
                | PNode::Pat(..) | PNode::Adt(..) | PNode::Future(..) | PNode::Coroutine { .. }
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                | PNode::ConstValue { .. } | PNode::ConstParam(..) | PNode::ExTrait(..)
                | PNode::ExProj { .. } | PNode::ExAuto(..) | PNode::Foreign(..) => return Ok(Answer::Have(Target::Unseen(Unseen::FnPtr))),
            }
        }
        Err(EffectDriverError::TypeCycle(ty))
    }

    fn resolve_param_ty(&self, ty: PTy) -> Result<(PTy, PNode), EffectDriverError> {
        let mut cur = ty;
        for _ in 0..MAX_TYPE_UNWRAP_DEPTH {
            let node = self.node(cur)?;
            let PNode::Pat(base, _) = node else { return Ok((cur, node)) };
            cur = base;
        }
        Err(EffectDriverError::TypeCycle(ty))
    }
}

impl<P: EffectProvider> EffectFacts for CheckedEffectFacts<'_, '_, '_, P> {
    type Inst = EffectInst;
    type Need = EffectNeed;
    type Error = EffectDriverError;

    fn shape(&self, mut ty: AirTy) -> Result<Answer<Shape, Self::Need>, Self::Error> {
        let view = self.air.body.view();
        for _ in 0..MAX_TYPE_UNWRAP_DEPTH {
            use PortableTy as T;
            let shape = match view.tys.get(ty).ok_or(EffectDriverError::MissingAirType(ty))? {
                T::Pattern { base, .. } => { ty = base; continue; }
                T::SharedRef(pointee) => Shape::Ref { mutable: false, pointee },
                T::MutRef(pointee) | T::OutRef(pointee) => Shape::Ref { mutable: true, pointee },
                T::RawConst(pointee) => Shape::Ptr { mutable: false, pointee },
                T::RawMut(pointee) => Shape::Ptr { mutable: true, pointee },
                T::Array(elem, _) | T::ArrayGeneric(elem, _) | T::Slice(elem) => Shape::Elem(elem),
                T::Adt { item, args } if self.provider.is_box_adt(self.item_key(item)?) => {
                    let pointee = view.tys.list(args).and_then(|mut args| args.next())
                        .ok_or(EffectDriverError::MissingAirType(ty))?;
                    Shape::Boxed { pointee }
                }
                T::Unit | T::Bool | T::Char | T::Str | T::Never | T::FnDef { .. }
                | T::ConstValue { .. } | T::ConstParam(_) | T::Foreign(_)
                | T::I8 | T::I16 | T::I32 | T::I64 | T::I128 | T::Isize
                | T::U8 | T::U16 | T::U32 | T::U64 | T::U128 | T::Usize
                | T::BitInt { .. }
                | T::F16 | T::F32 | T::F64 | T::F128 => Shape::Scalar,
                T::Tuple(_) | T::Adt { .. } | T::FnPtr { .. } | T::Closure { .. } | T::Coroutine { .. }
                | T::Future { .. } | T::DynTrait(_) | T::Param(_) | T::Opaque { .. } | T::Alias { .. }
                | T::ExTrait { .. } | T::ExProjection { .. } | T::ExAuto(_) | T::Record { .. }
                | T::Union(_) | T::Capability(_) | T::Secret(_) => Shape::Other,
            };
            return Ok(Answer::Have(shape));
        }
        Err(EffectDriverError::TypeCycle(self.ground_ty(ty)?))
    }

    fn static_kind(&self, item: ItemId) -> Result<Answer<StaticKind, Self::Need>, Self::Error> {
        self.provider.static_kind(self.item_key(item)?)
    }

    fn callee(&self, callee: Callee) -> Result<Answer<Target<Self::Inst>, Self::Need>, Self::Error> {
        if let Callee::WitnessMethod { .. } = callee {
            return Ok(Answer::Have(Target::Unseen(Unseen::Generic)));
        }
        let callee = self.call_target(callee)?;
        match callee {
            EffectCallee::Method { key, args } if self.provider.is_fn_trait_method(key) => {
                let list = self.ty_list(args)?;
                if let Some(self_ty) = list.get(0).copied() {
                    return self.callable_in(TySpace::Body, self_ty);
                }
                self.provider.resolve_call_in(self.inst, callee)
            }
            EffectCallee::FnItem { key, args } | EffectCallee::Intrinsic { key, args }
                if self.provider.is_const_eval_select_intrinsic(key) =>
            {
                // `const_eval_select<ARG, F, G, RET>`: at runtime always invokes `G` (arg #2).
                let list = self.ty_list(args)?;
                if let Some(rt_fn_ty) = list.get(2).copied() {
                    return self.callable_in(TySpace::Body, rt_fn_ty);
                }
                self.provider.resolve_call_in(self.inst, callee)
            }
            EffectCallee::FnItem { key, args } | EffectCallee::Intrinsic { key, args }
                if self.provider.is_transmute_intrinsic(key) =>
            {
                let list = self.ty_list(args)?;
                let row = if let (Some(src), Some(dst)) = (list.get(0).copied(), list.get(1).copied()) {
                    match self.transmute_is_pure(src, dst)? {
                        Answer::Have(true) => EffectSet::PURE,
                        Answer::Have(false) => EffectSet::STATE,
                        Answer::Need(need) => return Ok(Answer::Need(need)),
                    }
                } else {
                    EffectSet::STATE
                };
                Ok(Answer::Have(Target::Row { row, from: RowFrom::Intrinsic }))
            }
            EffectCallee::Method { key, args } => {
                // If `Self` is an uninstantiated type parameter of this body that carries an
                // explicit effect bound (`impl<#[blaze::pure] P: Plants>`, `fn f<#[blaze::pure] Y>`),
                // honor that bound directly for any trait method call on `Self`.
                let list = self.ty_list(args)?;
                if let Some(mut cur_ty) = list.get(0).copied() {
                    let mut cur_sp = TySpace::Body;
                    for _ in 0..MAX_TYPE_UNWRAP_DEPTH {
                        let (sp, _, node) = self.resolve_in(cur_sp, cur_ty, &[])?;
                        cur_sp = sp;
                        match node {
                            PNode::Ref(_, inner) => cur_ty = inner,
                            PNode::Param(ix) if cur_sp == TySpace::Body => {
                                match self.owner_summary.param_row(ix) {
                                    ItemRow::Declared(Declared::Bound(row) | Declared::Exact(row))
                                    | ItemRow::Trusted { bound: row, .. } => {
                                        return Ok(Answer::Have(Target::Row { row, from: RowFrom::Bound }));
                                    }
                                    ItemRow::Malformed(error) => {
                                        return Err(EffectDriverError::MalformedParamMark {
                                            callee: self.owner,
                                            param: ix,
                                            error,
                                        });
                                    }
                                    ItemRow::Unmarked => break,
                                }
                            }
                            PNode::Bool | PNode::Char | PNode::Int(..) | PNode::Uint(..) | PNode::Float(..) | PNode::Str
                            | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..)
                            | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..)
                            | PNode::Pat(..) | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..)
                            | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                            | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer
                            | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
                            | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. }
                            | PNode::ExAuto(..) | PNode::Foreign(..) => break,
                        }
                    }
                }
                self.provider.resolve_call_in(self.inst, EffectCallee::Method { key, args })
            }
            EffectCallee::FnItem { .. } | EffectCallee::Intrinsic { .. } => {
                self.provider.resolve_call_in(self.inst, callee)
            }
        }
    }

    fn callable(&self, ty: AirTy) -> Result<Answer<Target<Self::Inst>, Self::Need>, Self::Error> {
        // The ABI header is shared by unrelated callbacks. Only a frozen
        // operand traced to a bounded input carries its declared row.
        if let Ok(i) = self.air.callbacks.binary_search_by_key(&ty.0, |&(id, _)| id.0)
            && let Some(&(_, callback)) = self.air.callbacks.get(i)
        {
            return match callback {
                Callback::Bound(row) => Ok(Answer::Have(Target::Row { row, from: RowFrom::FnPtrType })),
                Callback::Reified(original) => self.callable_in(TySpace::Body, self.ground_ty(original)?),
            };
        }
        self.callable_in(TySpace::Body, self.ground_ty(ty)?)
    }

    fn drop_glue(&self, ty: AirTy, style: DropStyle) -> Result<Answer<Option<Target<Self::Inst>>, Self::Need>, Self::Error> {
        if let DropStyle::Contextual { context, is_bump_alloc, needs_drop } = style {
            if is_bump_alloc && !needs_drop {
                return Ok(Answer::Have(None));
            }
            let key = self.provider.drop_with_method().ok_or(EffectDriverError::MissingDropWithMethod)?;
            let args = self.air.drops.iter().find_map(|&(pair, args)| (pair == (ty, context)).then_some(args))
                .ok_or(EffectDriverError::MissingAirType(context))?;
            return self.provider.resolve_call_in(self.inst, EffectCallee::Method { key, args })
                .map(|answer| match answer {
                    Answer::Have(target) => Answer::Have(Some(target)),
                    Answer::Need(need) => Answer::Need(need),
                });
        }
        let ground = self.ground_ty(ty)?;
        let mut cur = ground;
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
                    let elems = self.ty_list(list)?;
                    if elems.is_empty() {
                        return Ok(Answer::Have(None));
                    }
                    return self.provider.drop_glue_compound(resolved_ty);
                }
                PNode::Array(elem, _) | PNode::Slice(elem) => cur = elem,
                PNode::Adt(adt, args) => return self.provider.drop_glue(adt, args),
                PNode::Record(..) | PNode::Union(..) | PNode::OutRef(..) | PNode::Pat(..)
                | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..)
                | PNode::Alias { .. } | PNode::Opaque(..) | PNode::Infer | PNode::Error
                | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..) => return self.provider.drop_glue_compound(resolved_ty),
            }
        }
        Err(EffectDriverError::TypeCycle(ground))
    }

    fn bound(&self, callee: Callee, arg: u32) -> Result<Answer<Option<EffectSet>, Self::Need>, Self::Error> {
        let key = match callee {
            Callee::FnItem { item, .. } | Callee::Method { item, .. } => self.item_key(item)?,
            Callee::Intrinsic { .. } | Callee::Value(_) | Callee::WitnessMethod { .. } => return Ok(Answer::Have(None)),
        };
        let summary = match self.provider.fn_summary(key)? {
            Answer::Have(Some(s)) => s,
            Answer::Have(None) => return Ok(Answer::Have(None)),
            Answer::Need(need) => return Ok(Answer::Need(need)),
        };
        Ok(Answer::Have(summary.arg_bound(arg, key)?))
    }

    fn is_finite_iterator(&self, ty: AirTy) -> bool {
        // A user-defined Step can leave the lower bound unchanged.
        let Ok((space, _, PNode::Adt(key, args))) =
            self.ground_ty(ty).and_then(|ty| self.resolve_in(TySpace::Body, ty, &[]))
        else { return false };
        let Ok(&[step]) = self.list_in(space, args) else { return false };
        self.provider.is_range_adt(key)
            && matches!(self.resolve_in(space, step, &[]), Ok((_, _, PNode::Int(_) | PNode::Uint(_) | PNode::Char)))
    }

    fn is_iterator_next(&self, callee: Callee) -> bool {
        let Ok(EffectCallee::Method { key, args }) = self.call_target(callee) else {
            return false;
        };
        self.provider.is_range_next(self.inst, key, args)
    }

    fn int_width(&self, ty: AirTy) -> Option<(bool, u32)> {
        let (node, bits) = self.scalar_node(ty)?;
        match node {
            PNode::Int(int) => Some((true, u32::from(int.bit_width(bits)))),
            PNode::Uint(uint) => Some((false, u32::from(uint.bit_width(bits)))),
            PNode::Bool | PNode::Char | PNode::Float(..) | PNode::Str | PNode::Never | PNode::Tuple(..)
            | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..) | PNode::OutRef(..)
            | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..) | PNode::Adt(..)
            | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. } | PNode::Future(..)
            | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. } | PNode::Opaque(..)
            | PNode::Infer | PNode::Error | PNode::ConstValue { .. } | PNode::ConstParam(..)
            | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(..)
            | PNode::Foreign(..) => None,
        }
    }

    fn const_item_scalar(&self, item: ItemId) -> Result<Answer<Option<u128>, Self::Need>, Self::Error> {
        self.provider.const_item_scalar(self.item_key(item)?)
    }

    fn const_param_scalar(&self, index: u32) -> Option<u128> {
        let ty = *self.type_args.get(usize::try_from(index).ok()?)?;
        let PNode::ConstValue { bits, .. } = self.store_tys.get(ty).copied()? else { return None };
        Some(bits)
    }

    fn type_size(&self, ty: AirTy) -> Option<u64> {
        let (node, bits) = self.scalar_node(ty)?;
        match node {
            PNode::Bool => Some(1),
            PNode::Int(int) => Some(u64::from(int.storage_bytes(bits))),
            PNode::Uint(uint) => Some(u64::from(uint.storage_bytes(bits))),
            PNode::Char | PNode::Float(blaze_typeck::FloatTy::F32) => Some(4),
            PNode::Float(blaze_typeck::FloatTy::F64) => Some(8),
            PNode::Float(blaze_typeck::FloatTy::F16 | blaze_typeck::FloatTy::F128)
            | PNode::Str | PNode::Never | PNode::Tuple(..) | PNode::Record(..) | PNode::Union(..) | PNode::Ref(..)
            | PNode::OutRef(..) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(..) | PNode::Pat(..)
            | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
            | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(..) | PNode::Alias { .. }
            | PNode::Opaque(..) | PNode::Infer | PNode::Error | PNode::ConstValue { .. }
            | PNode::ConstParam(..) | PNode::Dynamic(..) | PNode::ExTrait(..) | PNode::ExProj { .. }
            | PNode::ExAuto(..) | PNode::Foreign(..) => None,
        }
    }
}

/// One formatted effect violation (either on the owner's declared row or on an argument passed to
/// a bounded generic parameter).
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct EffectFinding<'a> {
    /// Primary item-relative span in the checked body (`Span::default()` when no site exists, e.g.
    /// a stale declaration).
    pub(crate) span: Span,
    pub(crate) word: EffectSet,
    pub(crate) chain: Option<Covariant<'a, CapVec<Step<EffectInst>>>>,
    /// Human-readable diagnostic message naming the violation, site span, and full witness chain.
    pub(crate) message: Covariant<'a, String>,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(core::mem::size_of::<EffectFinding<'static>>() <= 80);

/// Verdict of [`check_body_effects_with_solver`] for one checked body.
#[derive(Debug)]
pub(crate) enum EffectCheckOutcome<'a> {
    /// Body satisfies its effective declaration (or has none) and all
    /// bounded-parameter call arguments satisfy their bounds.
    Clean,
    /// An effect attribute on the owner function or one of its type parameters is malformed.
    Malformed(MarkError),
    /// One or more effect violations with formatted witness chains.
    Violations(Covariant<'a, CapVec<EffectFinding<'a>>>),
    /// A dependency is not materialized yet; build it and retry.
    Need(EffectNeed),
    /// Terminal driver, scanner, or solver error.
    Error(EffectCheckError),
}

/// Both the pre-lowering gate and the solver must treat omission as `/ {}` in Blaze.
pub(super) fn effective_declared(declared: ItemRow, blaze_edition: Option<edition::BlazeEdition>) -> ItemRow {
    let forces_explicit_effects = blaze_driver::edition::effect_edition(blaze_edition).is_pure_by_default();
    match declared {
        ItemRow::Unmarked if forces_explicit_effects => ItemRow::Declared(Declared::Exact(EffectSet::PURE)),
        ItemRow::Unmarked | ItemRow::Declared(_) | ItemRow::Malformed(_) | ItemRow::Trusted { .. } => declared,
    }
}

/// Checks the owner's effective row and calls to effect-bounded generic functions.
/// Unmarked legacy bodies without bounded callees skip scanning and solving.
/// Keeps settled summaries across needs so deep call graphs are scanned once.
pub(crate) fn check_body_effects_with_solver<'a, 'b, P, B>(
    solver: &mut Solver<EffectInst>,
    root: EffectInst,
    callees: &[ItemKey],
    owner_summary: FnEffectSummary<'b>,
    blaze_edition: Option<edition::BlazeEdition>,
    provider: &'b P,
    bodies: &mut B,
) -> EffectCheckOutcome<'a> using alloc: Alloc<'a>
where
    P: EffectProvider,
    B: EffectBodies,
{
    let declaration = match effective_declared(owner_summary.declared, blaze_edition) {
        ItemRow::Malformed(err) => return EffectCheckOutcome::Malformed(err),
        ItemRow::Declared(declared) => Some(declared),
        ItemRow::Trusted { bound, trusted } if !bound.union(trusted).contains(EffectSet::HOST_ALL) => {
            Some(Declared::Bound(bound))
        }
        ItemRow::Unmarked | ItemRow::Trusted { .. } => None,
    };
    if let Some(err) = owner_summary.first_malformed_param() {
        return EffectCheckOutcome::Malformed(err);
    }

    let any_bounded_callee = match has_bounded_callee(callees, provider) {
        Ok(Answer::Have(has)) => has,
        Ok(Answer::Need(need)) => return EffectCheckOutcome::Need(need),
        Err(e) => return EffectCheckOutcome::Error(EffectCheckError::Driver(e)),
    };

    // Zero-cost fast path for unmarked or fully-trusted code that calls no effect-bounded generic
    // function.
    if declaration.is_none() && !any_bounded_callee {
        return EffectCheckOutcome::Clean;
    }

    let mut src = DriverSource {
        root,
        owner_summary,
        provider,
        bodies,
        need_root_bound_args: any_bounded_callee,
    };

    let result = if declaration.is_some() {
        solver.solve(root, &mut src)
    } else {
        // Only scan the root to collect bounded arguments, skipping unrelated callees.
        solver.ensure_known(root, &mut src)
    };
    match result {
        Ok(Answer::Have(())) => {}
        Ok(Answer::Need(need)) => return EffectCheckOutcome::Need(need),
        Err(e) => return EffectCheckOutcome::Error(EffectCheckError::from_solve(e)),
    }
    let mut declared_violation = None;
    if let Some(declared) = declaration
        && let Some(summary) = solver.summary(root)
        && let Err(v) = check_declared(&judge(summary), declared)
    {
        declared_violation = Some((declared, v));
    }

    let root_bound_args = guard(CapVec::from_slice(solver.bound_args(root)), alloc);
    for ba in root_bound_args.0.iter() {
        if let Target::Body(inst) | Target::Allocator(inst) = ba.value {
            match solver.solve(inst, &mut src) {
                Ok(Answer::Have(())) => {}
                Ok(Answer::Need(need)) => return EffectCheckOutcome::Need(need),
                Err(e) => return EffectCheckOutcome::Error(EffectCheckError::from_solve(e)),
            }
        }
    }

    let arg_violations = match check_bound_args(root_bound_args.0.as_slice(), |i| solver.summary(i)) {
        Ok(vs) => Covariant::new(vs, alloc),
        Err(unsolved) => return EffectCheckOutcome::Error(EffectCheckError::UnsolvedBoundArg(unsolved)),
    };

    if declared_violation.is_none() && arg_violations.is_empty() {
        return EffectCheckOutcome::Clean;
    }

    let count = arg_violations.len() + usize::from(declared_violation.is_some());
    let mut findings = Covariant::new(CapVec::with_capacity(count.min(4096)), alloc);
    if let Some((declared, violation)) = declared_violation {
        let written = (owner_summary.declared != ItemRow::Unmarked).then_some(declared);
        findings.push(format_declared_finding(root, written, violation, solver, provider));
    }
    for v in arg_violations.iter() {
        findings.push(format_arg_finding(root, *v, solver, provider));
    }
    EffectCheckOutcome::Violations(findings)
}

/// Peels `PNode::Ref` and `PNode::Pat` wrappers (bounded by [`MAX_TYPE_UNWRAP_DEPTH`]) to check
/// whether `ty` names a generic type parameter `PNode::Param(ix)`.
/// Fails closed on missing nodes or wrapper-depth exhaustion so parameter effect bounds can never
/// be silently erased.
fn resolve_param_index(tys: PTys<'_>, mut ty: PTy) -> Result<Option<u32>, EffectDriverError> {
    for _ in 0..MAX_TYPE_UNWRAP_DEPTH {
        let node = *tys.get(ty).ok_or(EffectDriverError::MissingType(ty))?;
        match node {
            PNode::Param(ix) => return Ok(Some(ix)),
            PNode::Ref(_, inner) | PNode::Pat(inner, _) => ty = inner,
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Str
            | PNode::Never
            | PNode::Tuple(_)
            | PNode::Record(_, _)
            | PNode::Union(_)
            | PNode::OutRef(_)
            | PNode::Ptr(_, _)
            | PNode::Array(_, _)
            | PNode::Slice(_)
            | PNode::Adt(_, _)
            | PNode::FnDef(_, _)
            | PNode::FnPtr(_, _)
            | PNode::ConstValue { .. }
            | PNode::ConstParam(_)
            | PNode::Opaque(_, _)
            | PNode::ExAuto(_)
            | PNode::Foreign(_)
            | PNode::ExTrait(_, _)
            | PNode::Closure { .. }
            | PNode::Coroutine { .. }
            | PNode::Alias { .. }
            | PNode::ExProj { .. }
            | PNode::Dynamic(_)
            | PNode::Future(_, _, _)
            | PNode::Infer
            | PNode::Error => return Ok(None),
        }
    }
    Err(EffectDriverError::TypeCycle(ty))
}

/// Checks whether any callee carries pointer or generic parameter effect bounds.
fn has_bounded_callee<P: EffectProvider>(
    callees: &[ItemKey],
    provider: &P,
) -> Result<Answer<bool, EffectNeed>, EffectDriverError> {
    for &callee_key in callees {
        match provider.fn_summary(callee_key)? {
            Answer::Have(Some(summary)) if summary.has_param_bounds() => return Ok(Answer::Have(true)),
            Answer::Have(_) => {}
            Answer::Need(need) => return Ok(Answer::Need(need)),
        }
    }
    Ok(Answer::Have(false))
}

struct DriverSource<'b, 'm, P: EffectProvider, B: EffectBodies> {
    root: EffectInst,
    owner_summary: FnEffectSummary<'b>,
    provider: &'b P,
    bodies: &'m mut B,
    need_root_bound_args: bool,
}

impl<P: EffectProvider, B: EffectBodies> Source for DriverSource<'_, '_, P, B> {
    type Inst = EffectInst;
    type Need = EffectNeed;
    type Error = EffectCheckError;

    fn ask(&mut self, inst: EffectInst) -> Result<Answer<Known<EffectInst>, EffectNeed>, EffectCheckError> using alloc: Alloc<'_> {
        let got = match self.bodies.ask_body(inst) {
            Ok(Answer::Have(b)) => b,
            Ok(Answer::Need(need)) => return Ok(Answer::Need(need)),
            Err(e) => return Err(EffectCheckError::Driver(e)),
        };
        let (declared, scanned) = match got {
            BodyOrSummary::RootBody(body) => {
                let facts = CheckedEffectFacts::from_parts(body, self.root, self.owner_summary, self.provider);
                (self.owner_summary.declared, scan(body.body, &facts))
            }
            BodyOrSummary::Body { body, summary } => {
                let facts = CheckedEffectFacts::from_parts(body, inst, summary, self.provider);
                (summary.declared, scan(body.body, &facts))
            }
            BodyOrSummary::Summary(summary) => {
                if inst == self.root && self.need_root_bound_args {
                    blaze_own::DropWith::drop_with(summary, alloc);
                    return Ok(Answer::Need(EffectNeed::Body(self.root)));
                }
                return Ok(Answer::Have(Known::Summary(summary)));
            }
        };
        match scanned {
            Ok(Answer::Have(mut s)) => {
                if let ItemRow::Trusted { trusted, .. } = declared {
                    s.trusted = trusted;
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
    written: Option<Declared>,
    violation: Violation<EffectInst>,
    solver: &Solver<EffectInst>,
    provider: &P,
) -> EffectFinding<'a> using alloc: Alloc<'a> {
    let steps = violation.witness.zip(violation.word.first())
        .map(|(first, word_ix)| Covariant::new(chain(root, first, word_ix, |i| solver.summary(i)), alloc));
    let span = violation.witness.map_or(Span::default(), |w| w.at);
    let mut msg = Covariant::new(String::new(), alloc);
    msg.push('`');
    provider.format_inst(root, &mut msg);
    msg.push_str("` violates ");
    match written {
        Some(declared) => format_declared(declared, &mut msg),
        None => msg.push_str("implicit pure row `/ {}`"),
    }
    msg.push_str(": ");
    match violation.error {
        EffectError::UndeclaredEffects { missing } => {
            msg.push_str("performs undeclared `");
            format_effect_row(missing, &mut msg);
            msg.push('`');
        }
        EffectError::UnfulfilledEffects { extra } => {
            msg.push_str("declared `");
            format_effect_row(extra, &mut msg);
            msg.push_str("` never occurs (stale mark)");
        }
        other @ (EffectError::FnPtrEffectMismatch { .. } | EffectError::FnHeaderIncompatible) => {
            let _ = write!(msg, "{other}");
        }
    }
    format_chain(steps.as_deref().map(CapVec::as_slice), provider, &mut msg);
    EffectFinding {
        span,
        word: violation.word,
        chain: steps,
        message: msg,
    }
}

fn format_arg_finding<'a, P: EffectProvider>(
    owner: EffectInst,
    violation: ArgViolation<EffectInst>,
    solver: &Solver<EffectInst>,
    provider: &P,
) -> EffectFinding<'a> using alloc: Alloc<'a> {
    let steps = match (violation.arg.value, violation.witness.zip(violation.extra.first())) {
        (Target::Body(callee_inst) | Target::Allocator(callee_inst), Some((first, word_ix))) => {
            Some(Covariant::new(chain(callee_inst, first, word_ix, |i| solver.summary(i)), alloc))
        }
        (Target::Body(_) | Target::Allocator(_), None) | (Target::Row { .. } | Target::Unseen(_), _) => None,
    };
    let mut msg = Covariant::new(String::new(), alloc);
    msg.push('`');
    provider.format_inst(owner, &mut msg);
    let _ = write!(
        msg,
        "` @{}..{}: argument #{} violates parameter bound `",
        violation.arg.at.lo, violation.arg.at.hi, violation.arg.arg
    );
    format_effect_row(violation.arg.bound, &mut msg);
    msg.push_str("` with disallowed `");
    format_effect_row(violation.extra, &mut msg);
    msg.push('`');
    match violation.arg.value {
        Target::Body(inst) | Target::Allocator(inst) => {
            msg.push_str(" in `");
            provider.format_inst(inst, &mut msg);
            msg.push('`');
        }
        Target::Row { row, from } => {
            msg.push_str(" (argument has `");
            format_effect_row(row, &mut msg);
            msg.push_str("` from ");
            format_row_from(from, &mut msg);
            msg.push(')');
        }
        Target::Unseen(why) => {
            let _ = write!(msg, " ({why})");
        }
    }
    format_chain(steps.as_deref().map(CapVec::as_slice), provider, &mut msg);
    EffectFinding {
        span: violation.arg.at,
        word: violation.extra.first().and_then(EffectSet::bit).unwrap_or(EffectSet::PURE),
        chain: steps,
        message: msg,
    }
}

fn format_declared(declared: Declared, out: &mut Covariant<'_, String>) using alloc: Alloc<'_> {
    let row = match declared {
        Declared::Exact(row) => row,
        Declared::Bound(bound) => {
            out.push_str("declared bound ");
            bound
        }
    };
    out.push('`');
    format_effect_row(row, out);
    out.push('`');
}

fn format_effect_row(set: EffectSet, out: &mut Covariant<'_, String>) using alloc: Alloc<'_> {
    let caps = set.capability_bits();
    if !caps.is_pure() {
        let mut separator = "using (";
        for (name, bit) in EffectSet::WORDS {
            if caps.contains(bit) {
                out.push_str(separator);
                out.push_str(name);
                separator = ", ";
            }
        }
        out.push_str(") ");
    }
    set.intrinsic_only().emit_canonical(|s| out.push_str(s));
}

fn format_chain<'a, P: EffectProvider>(
    steps: Option<&[Step<EffectInst>]>,
    provider: &P,
    out: &mut Covariant<'a, String>,
) using alloc: Alloc<'a> {
    let Some(steps) = steps else { return };
    out.push_str("; chain: ");
    for (idx, step) in steps.iter().enumerate() {
        if idx > 0 {
            out.push_str(" -> ");
        }
        provider.format_inst(step.body, out);
        let _ = write!(out, " @{}..{} (", step.witness.at.lo, step.witness.at.hi);
        format_cause(step.witness.cause, provider, out);
        if matches!(step.witness.cause, Cause::Unseen(Unseen::NoBody)) {
            if let Some(refusal) = provider.body_refusal(step.body) {
                let _ = write!(out, ": {refusal}");
            }
        }
        out.push(')');
    }
}

fn format_cause<P: EffectProvider>(cause: Cause<EffectInst>, provider: &P, out: &mut Covariant<'_, String>) using alloc: Alloc<'_> {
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

fn format_op<P: EffectProvider>(op: Op, provider: &P, out: &mut Covariant<'_, String>) using alloc: Alloc<'_> {
    match op {
        Op::SharedToMut => out.push_str("shared-to-mutable pointer cast (`*const T as *mut T` / `UnsafeCell::get`)"),
        Op::MutableStatic(key) => {
            out.push_str("access to `static mut ");
            provider.format_item(ItemKey(key.0), out);
            out.push('`');
        }
        Op::InteriorStatic(key) => {
            out.push_str("access to interior-mutable `static ");
            provider.format_item(ItemKey(key.0), out);
            out.push('`');
        }
        Op::ThreadLocal => out.push_str("access to `#[thread_local]` static"),
        Op::IntToPtr => out.push_str("integer-to-pointer cast (`from_exposed_addr` / `transmute`)"),
        Op::Transmute => out.push_str("pointer-bearing `transmute`"),
        Op::Assert => out.push_str("runtime panic check (assert)"),
        Op::Abort => out.push_str("abort (`terminate`)"),
        Op::Loop => out.push_str("unbounded loop"),
        Op::Suspend => out.push_str("coroutine suspension (`suspend`)"),
    }
}

fn format_row_from(from: RowFrom, out: &mut Covariant<'_, String>) using alloc: Alloc<'_> {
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
mod unmarked_tests {
    use super::{
        BodyOrSummary, EffectAirView, EffectBodies, EffectCallee, EffectCheckOutcome,
        EffectDriverError, EffectInst, EffectNeed, EffectProvider, FnEffectSummary,
        check_body_effects_with_solver, format_declared,
    };
    use crate::guarded::Covariant;
    use blaze_effects::EffectSet;
    use blaze_effects::check::Declared;
    use blaze_effects::facts::{Answer, StaticKind, Target};
    use blaze_effects::scan::{Cause, Op};
    use blaze_effects::solve::Solver;
    use blaze_own::Alloc;
    use blaze_own::cap::String;
    use blaze_typeck::typed_body::{
        AirBodyBuilder, BlockDecl, BlockKind, Local, LocalDecl, LocalKind, Place, PortableTy,
        PortableTys, Range, Span, Statement, StmtKind,
    };
    use blaze_typeck::{ItemKey, PTys};
    use edition::BlazeEdition;

    const OWNER: ItemKey = ItemKey(1);
    const SITE: Span = Span { lo: 7, hi: 11 };

    #[test]
    fn declarations_separate_capabilities_from_intrinsic_rows() {
        let alloc = Alloc::global();
        with alloc = alloc {
            for (declared, expected) in [
                (Declared::Exact(EffectSet::PURE), "`/ {}`"),
                (Declared::Exact(EffectSet::STATE), "`/ {state}`"),
                (Declared::Bound(EffectSet::PURE_BOUND), "declared bound `using (alloc) / {panic, diverge}`"),
                (Declared::Exact(EffectSet::CAPABILITY_MASK), "`using (alloc, fs, net) / {}`"),
            ] {
                let mut out = Covariant::new(String::new(), alloc);
                format_declared(declared, &mut out);
                assert_eq!(out.as_str(), expected);
            }
        }
    }

    struct NoCallees;

    impl EffectProvider for NoCallees {
        fn is_range_adt(&self, _: ItemKey) -> bool {
            false
        }

        fn is_range_next(&self, _: EffectInst, _: ItemKey, _: blaze_typeck::List) -> bool {
            false
        }

        fn drop_with_method(&self) -> Option<ItemKey> {
            None
        }

        fn fn_summary(&self, key: ItemKey) -> Result<Answer<Option<FnEffectSummary<'_>>, EffectNeed>, EffectDriverError> {
            Ok(Answer::Need(EffectNeed::Head(key)))
        }

        fn static_kind(&self, key: ItemKey) -> Result<Answer<StaticKind, EffectNeed>, EffectDriverError> {
            Ok(Answer::Need(EffectNeed::Static(key)))
        }

        fn resolve_callee(&self, callee: EffectCallee) -> Result<Answer<Target<EffectInst>, EffectNeed>, EffectDriverError> {
            let key = match callee {
                EffectCallee::FnItem { key, .. } | EffectCallee::Method { key, .. }
                | EffectCallee::Intrinsic { key, .. } => key,
            };
            Ok(Answer::Need(EffectNeed::Head(key)))
        }

        fn is_trait_method(&self, _key: ItemKey) -> bool {
            false
        }

        fn body_refusal(&self, _inst: EffectInst) -> Option<&dyn core::fmt::Display> {
            None
        }
    }

    struct Root<'a> {
        view: EffectAirView<'a>,
        requested: bool,
    }

    impl EffectBodies for Root<'_> {
        fn ask_body(&mut self, inst: EffectInst) -> Result<Answer<BodyOrSummary<'_>, EffectNeed>, EffectDriverError> {
            assert_eq!(inst, EffectInst::item(OWNER));
            self.requested = true;
            Ok(Answer::Have(BodyOrSummary::RootBody(self.view)))
        }
    }

    #[test]
    fn pointer_integer_facts_follow_each_scanned_body() {
        use blaze_effects::facts::EffectFacts;
        use blaze_ty::{PtrBytes, TargetLayout};
        use blaze_typeck::{IntTy, List, PNode, UintTy};

        let alloc = Alloc::global();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let unit = types.push(PortableTy::Unit);
            let signed = types.push(PortableTy::Isize);
            let unsigned = types.push(PortableTy::Usize);
            let fixed = types.push(PortableTy::U64);
            let mut builder = AirBodyBuilder::new(types);
            builder.locals.push(LocalDecl {
                ty: unit, kind: LocalKind::Return, mutable: false, drop_context: None, region_alloc: false,
            });
            builder.places.push(Place { local: Local(0), ty: unit, parent: None, projection: None });
            builder.statements.push(Statement { kind: StmtKind::Return, span: SITE });
            builder.blocks.push(BlockDecl { stmts: Range { start: 0, end: 1 }, kind: BlockKind::Normal });
            let body = Covariant::new(builder.finish(), alloc);
            let mut ground = blaze_typeck::PortableTys::new_in(alloc);
            let ground_types = [
                PNode::Tuple(List::EMPTY), PNode::Int(IntTy::Isize),
                PNode::Uint(UintTy::Usize), PNode::Uint(UintTy::U64),
            ].map(|node| crate::must_ok(ground.intern(node), "effect scalar type"));
            let summary = FnEffectSummary::unmarked(&[], ground.view());
            for (width, bits, bytes) in [(PtrBytes::B4, 32, 4), (PtrBytes::B8, 64, 8)] {
                let view = EffectAirView {
                    layout: TargetLayout::new(width),
                    body: crate::must_ok(body.verify(), "verify effect scalar fixture"),
                    ground: ground.view(),
                    ground_types: &ground_types,
                    calls: &[], callbacks: &[], drops: &[],
                };
                let facts = super::CheckedEffectFacts::from_parts(view, EffectInst::item(OWNER), summary, &NoCallees);
                assert_eq!(facts.int_width(signed), Some((true, bits)));
                assert_eq!(facts.int_width(unsigned), Some((false, bits)));
                assert_eq!(facts.type_size(signed), Some(bytes));
                assert_eq!(facts.type_size(unsigned), Some(bytes));
                assert_eq!(facts.int_width(fixed), Some((false, 64)));
                assert_eq!(facts.type_size(fixed), Some(8));
            }
        }
    }

    fn check_unmarked(kind: StmtKind, edition: Option<BlazeEdition>) -> (EffectCheckOutcome<'static>, bool) {
        let alloc = Alloc::global();
        with alloc = alloc {
            let mut types = PortableTys::new();
            let unit = types.push(PortableTy::Unit);
            let mut builder = AirBodyBuilder::new(types);
            builder.locals.push(LocalDecl {
                ty: unit, kind: LocalKind::Return, mutable: false, drop_context: None, region_alloc: false,
            });
            builder.places.push(Place { local: Local(0), ty: unit, parent: None, projection: None });
            builder.statements.push(Statement { kind, span: SITE });
            builder.blocks.push(BlockDecl { stmts: Range { start: 0, end: 1 }, kind: BlockKind::Normal });
            let body = Covariant::new(builder.finish(), alloc);
            let view = EffectAirView {
                layout: blaze_ty::TargetLayout::new(blaze_ty::PtrBytes::B8),
                body: crate::must_ok(body.verify(), "verify single-block effect fixture"),
                ground: PTys::EMPTY,
                ground_types: &[],
                calls: &[],
                callbacks: &[],
                drops: &[],
            };
            let mut bodies = Root { view, requested: false };
            let mut solver = Covariant::new(Solver::new(), alloc);
            let summary = FnEffectSummary::unmarked(&[], PTys::EMPTY);
            let outcome = check_body_effects_with_solver(
                &mut solver, EffectInst::item(OWNER), &[], summary, edition, &NoCallees, &mut bodies,
            );
            (outcome, bodies.requested)
        }
    }

    #[test]
    fn unmarked_impure_body_rejected_under_blaze_2026_11_with_witness_chain() {
        for edition in [BlazeEdition::Blaze2026_11, BlazeEdition::Blaze2027] {
            let (outcome, requested) = check_unmarked(StmtKind::Terminate, Some(edition));
            assert!(requested);
            let EffectCheckOutcome::Violations(findings) = outcome else {
                panic!("expected implicit purity violation for {edition:?}, got {outcome:?}");
            };
            assert_eq!(findings.len(), 1);
            let finding = crate::must_some(findings.first(), "panic finding");
            assert_eq!(finding.word, EffectSet::PANIC);
            assert_eq!(finding.span, SITE);
            assert!(finding.message.contains("/ {}"));
            let chain = crate::must_some(finding.chain.as_ref(), "panic witness chain");
            let step = crate::must_some(chain.first(), "primitive panic witness");
            assert_eq!(step.body, EffectInst::item(OWNER));
            assert_eq!(step.witness.at, SITE);
            assert_eq!(step.witness.cause, Cause::Op(Op::Abort));
        }
    }

    #[test]
    fn unmarked_pure_body_passes_under_blaze_2026_11() {
        let (outcome, requested) = check_unmarked(StmtKind::Return, Some(BlazeEdition::Blaze2026_11));
        assert!(requested);
        assert!(matches!(outcome, EffectCheckOutcome::Clean));
    }

    #[test]
    fn unmarked_impure_body_keeps_legacy_fast_path_under_rust_edition() {
        let (outcome, requested) = check_unmarked(StmtKind::Terminate, None);
        assert!(!requested);
        assert!(matches!(outcome, EffectCheckOutcome::Clean));
    }
}

#[cfg(test)]
mod param_unwrap_tests {
    use super::{EffectDriverError, FnEffectSummary, MAX_TYPE_UNWRAP_DEPTH};
    use blaze_effects::EffectSet;
    use blaze_effects::check::Declared;
    use blaze_effects::marks::ItemRow;
    use blaze_own::Alloc;
    use blaze_typeck::{ItemKey, Mutbl, PNode, PTy, PortableTys};

    #[test]
    fn arg_bound_fails_closed_at_unwrap_cap_and_on_missing_node() {
        let mut tys = PortableTys::new_in(Alloc::global());
        let p0 = crate::must_ok(tys.intern(PNode::Param(0)), "Param(0)");
        let bool_ty = crate::must_ok(tys.intern(PNode::Bool), "bool");

        let mut wrapped = p0;
        let mut depth15 = p0;
        let mut depth16 = p0;
        for depth in 1..=MAX_TYPE_UNWRAP_DEPTH {
            wrapped = crate::must_ok(tys.intern(PNode::Ref(Mutbl::Not, wrapped)), "ref");
            if depth == MAX_TYPE_UNWRAP_DEPTH - 1 {
                depth15 = wrapped;
            }
            if depth == MAX_TYPE_UNWRAP_DEPTH {
                depth16 = wrapped;
            }
        }
        let depth17 = crate::must_ok(tys.intern(PNode::Ref(Mutbl::Not, depth16)), "ref 17");
        let missing = PTy(u32::MAX - 1);

        let inputs = [depth15, depth16, depth17, bool_ty, missing];
        let bounds = [(0u32, ItemRow::Declared(Declared::Bound(EffectSet::PURE)))];
        let summary = FnEffectSummary {
            declared: ItemRow::Unmarked,
            param_effects: &bounds,
            pointer_bounds: &[],
            inputs: &inputs,
            input_tys: tys.view(),
        };
        let callee = ItemKey(0x9999);

        assert_eq!(summary.arg_bound(0, callee), Ok(Some(EffectSet::PURE)));
        assert!(matches!(summary.arg_bound(1, callee), Err(EffectDriverError::TypeCycle(_))));
        assert!(matches!(summary.arg_bound(2, callee), Err(EffectDriverError::TypeCycle(_))));
        assert_eq!(summary.arg_bound(3, callee), Ok(None));
        assert_eq!(summary.arg_bound(4, callee), Err(EffectDriverError::MissingType(missing)));
    }
}
