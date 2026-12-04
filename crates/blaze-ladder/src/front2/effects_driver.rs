//! Front-end driver for `blaze-effects` (`docs/plan/design/effect-check.md`).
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

use blaze_body::{Callee, Place, Span, TyListRef, Verified};
use blaze_effects::check::{
    ArgViolation, Declared, Step, Violation, chain, check_bound_args, check_declared, judge,
};
use blaze_effects::facts::{Answer, EffectFacts, RowFrom, Shape, StaticKind, Target, Unseen};
use blaze_effects::marks::{ItemRow, MarkError};
use blaze_effects::scan::{BoundArg, Cause, Op, ScanError, scan};
use blaze_effects::solve::{Known, SolveError, Solver, Source, Summary};
use blaze_effects::{EffectError, EffectSet};
use blaze_own::{AString, AVec, Alloc, String, Vec};
use blaze_typeck::{BodyView, Checked, FnPtrHeader, ItemKey, List, Mutbl, PNode, PTy, PTys};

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
            ItemRow::Declared(Declared::Bound(bound) | Declared::Exact(bound))
            | ItemRow::Trusted { bound, .. } => Ok(Some(bound)),
            ItemRow::Malformed(error) => Err(EffectDriverError::MalformedParamMark { callee, param: param_ix, error }),
        }
    }
}

/// Identity of a body instance scanned and solved by [`blaze_effects`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum EffectInst {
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
    /// Function head summary (`FnHead::effects`, `effect_type_params`, `inputs`) for `ItemKey`.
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

    /// Resolves a call occurring inside `caller`, allowing trait-method impl selection and generic
    /// type-argument specialization using `caller`'s body type table and `caller.type_args()`.
    fn resolve_call_in(
        &self,
        _caller: EffectInst,
        callee: Callee,
    ) -> Result<Answer<Target<EffectInst>, EffectNeed>, EffectDriverError> {
        self.resolve_callee(callee)
    }

    /// Resolves a `PNode::FnDef(key, args)` whose `args` already live in [`Self::store_tys`].
    fn resolve_store_fn_def(
        &self,
        key: ItemKey,
        args: List,
    ) -> Result<Answer<Target<EffectInst>, EffectNeed>, EffectDriverError> {
        self.resolve_callee(Callee::FnItem { key, args })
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

    /// Declared effect set carried by a `fn(..)` pointer header, if any.
    fn fn_ptr_effects(&self, _header: FnPtrHeader) -> Option<EffectSet> {
        None
    }

    /// Formats a human-readable name for body instance `inst` into `out`.
    fn format_inst(&self, inst: EffectInst, out: &mut AString<'_>) {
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

/// Portable type table namespace for [`CheckedEffectFacts`]: handles from the scanned body's own
/// table vs handles living in [`EffectProvider::store_tys`] (`EffectInst::type_args()` and ADT
/// field signatures).
#[derive(Clone, Copy, PartialEq, Eq)]
enum TySpace {
    Body,
    Store,
}

enum SpaceList<'b, 's, 'p> {
    Body(TyListRef<'b, 's>),
    Store(&'p [PTy]),
}

impl SpaceList<'_, '_, '_> {
    fn len(&self) -> usize {
        match self {
            SpaceList::Body(l) => l.len(),
            SpaceList::Store(s) => s.len(),
        }
    }

    fn get(&self, index: usize) -> Option<PTy> {
        match self {
            SpaceList::Body(l) => l.get(index),
            SpaceList::Store(s) => s.get(index).copied(),
        }
    }
}

/// Maximum ADT generic arguments unpacked on the stack while checking `transmute` pointer-freedom
/// or `UnsafeCell` reachability (rule 18).
const MAX_ADT_ENV_ARGS: usize = 16;

/// [`blaze_effects::facts::EffectFacts`] adapter over a verified [`blaze_body::Body`]'s type
/// overlay, `blaze_typeck::{BodyView, Checked, PTys}`, and an [`EffectProvider`].
pub(crate) struct CheckedEffectFacts<'b, 's, 'p, P: EffectProvider> {
    body: Verified<'b>,
    inst: EffectInst,
    owner: ItemKey,
    tys: PTys<'s>,
    owner_summary: FnEffectSummary<'s>,
    store_tys: PTys<'p>,
    type_args: &'p [PTy],
    provider: &'p P,
}

impl<'b, 's, 'p, P: EffectProvider> CheckedEffectFacts<'b, 's, 'p, P> {
    /// Builds facts for the checked body `body_view` / `checked` with its verified IR overlay and
    /// head `owner_summary`.
    pub(crate) fn from_checked(
        body: Verified<'b>,
        body_view: BodyView<'_>,
        checked: &'s Checked<'_>,
        owner_summary: FnEffectSummary<'s>,
        provider: &'p P,
    ) -> Self {
        Self {
            body,
            inst: EffectInst::item(body_view.owner),
            owner: body_view.owner,
            tys: checked.types.view(),
            owner_summary,
            store_tys: provider.store_tys(),
            type_args: &[],
            provider,
        }
    }

    /// Builds facts from a verified body, instance identity, portable type table, and function
    /// effect summary (for callee bodies and closure bodies).
    pub(crate) fn from_parts(
        body: Verified<'b>,
        inst: EffectInst,
        tys: PTys<'s>,
        owner_summary: FnEffectSummary<'s>,
        provider: &'p P,
    ) -> Self {
        let store_tys = provider.store_tys();
        let type_args = inst
            .type_args()
            .and_then(|l| store_tys.list(l).ok())
            .unwrap_or(&[]);
        Self { body, inst, owner: inst.owner_key(), tys, owner_summary, store_tys, type_args, provider }
    }

    fn node(&self, ty: PTy) -> Result<PNode, EffectDriverError> {
        self.body.ty(&self.tys, ty).map_err(|_| EffectDriverError::MissingType(ty))
    }

    fn ty_list(&self, list: List) -> Result<TyListRef<'b, 's>, EffectDriverError> {
        self.body.ty_list(&self.tys, list).map_err(|_| EffectDriverError::MissingTypeList(list))
    }

    fn node_in(&self, space: TySpace, ty: PTy) -> Result<PNode, EffectDriverError> {
        match space {
            TySpace::Body => self.node(ty),
            TySpace::Store => self.store_tys.get(ty).copied().ok_or(EffectDriverError::MissingType(ty)),
        }
    }

    fn list_in(&self, space: TySpace, list: List) -> Result<SpaceList<'b, 's, 'p>, EffectDriverError> {
        match space {
            TySpace::Body => Ok(SpaceList::Body(self.ty_list(list)?)),
            TySpace::Store => self
                .store_tys
                .list(list)
                .map(SpaceList::Store)
                .map_err(|_| EffectDriverError::MissingTypeList(list)),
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
            match node {
                PNode::Pat(base, _) => ty = base,
                PNode::Param(ix) => {
                    if let Some(i) = usize::try_from(ix).ok() {
                        if let Some(&(next_space, next_ty)) = active_env.get(i) {
                            space = next_space;
                            ty = next_ty;
                            // Once substituted from an ADT's field env, fall back to the
                            // instance's own `type_args` for any outer params inside `next_ty`.
                            active_env = &[];
                            continue;
                        }
                        if space == TySpace::Body
                            && let Some(&inst_ty) = self.type_args.get(i)
                        {
                            space = TySpace::Store;
                            ty = inst_ty;
                            continue;
                        }
                    }
                    return Ok((space, ty, node));
                }
                other => return Ok((space, ty, other)),
            }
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
                    if let Some(elem) = elems.get(i) {
                        match self.is_pointer_free(sp, elem, &[], depth + 1)? {
                            Answer::Have(true) => {}
                            other => return Ok(other),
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
                    return match list.get(0) {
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
                if list.len() > MAX_ADT_ENV_ARGS {
                    return Ok(Answer::Have(false));
                }
                let mut child_env = [(TySpace::Body, PTy(0)); MAX_ADT_ENV_ARGS];
                for i in 0..list.len() {
                    if let Some(a) = list.get(i) {
                        child_env[i] = (sp, a);
                    }
                }
                let child = &child_env[..list.len()];
                for f in fields {
                    match self.is_pointer_free(TySpace::Store, f.ty, child, depth + 1)? {
                        Answer::Have(true) => {}
                        other => return Ok(other),
                    }
                }
                Ok(Answer::Have(true))
            }
            _ => Ok(Answer::Have(false)),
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
                    if let Some(elem) = elems.get(i) {
                        match self.ty_has_unsafe_cell(sp, elem, &[], depth + 1)? {
                            Answer::Have(false) => {}
                            other => return Ok(other),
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
                if list.len() > MAX_ADT_ENV_ARGS {
                    return Ok(Answer::Have(true));
                }
                let mut child_env = [(TySpace::Body, PTy(0)); MAX_ADT_ENV_ARGS];
                for i in 0..list.len() {
                    if let Some(a) = list.get(i) {
                        child_env[i] = (sp, a);
                    }
                }
                let child = &child_env[..list.len()];
                for f in fields {
                    match self.ty_has_unsafe_cell(TySpace::Store, f.ty, child, depth + 1)? {
                        Answer::Have(false) => {}
                        other => return Ok(other),
                    }
                }
                Ok(Answer::Have(false))
            }
            _ => Ok(Answer::Have(true)),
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
                    let (Some(x), Some(y)) = (e1.get(i), e2.get(i)) else { return Ok(false) };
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
                    let (Some(x), Some(y)) = (e1.get(i), e2.get(i)) else { return Ok(false) };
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
            _ => Ok(false),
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
            if let Some(inner) = list.get(0) {
                return Ok(Answer::Have(self.tys_equal(adt_sp, inner, other_sp, other_ty, 0)?));
            }
        }
        let fields = match self.provider.adt_fields(adt)? {
            Answer::Have(Some(f)) => f,
            Answer::Have(None) => return Ok(Answer::Have(false)),
            Answer::Need(need) => return Ok(Answer::Need(need)),
        };
        if fields.len() != 1 {
            return Ok(Answer::Have(false));
        }
        let list = self.list_in(adt_sp, args)?;
        if list.len() > MAX_ADT_ENV_ARGS {
            return Ok(Answer::Have(false));
        }
        let mut child_env = [(TySpace::Body, PTy(0)); MAX_ADT_ENV_ARGS];
        for i in 0..list.len() {
            if let Some(a) = list.get(i) {
                child_env[i] = (adt_sp, a);
            }
        }
        let (fs, ft, _) = self.resolve_in(TySpace::Store, fields[0].ty, &child_env[..list.len()])?;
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
        if let (PNode::Adt(adt, _), PNode::Ptr(Mutbl::Mut, _)) = (sn, dn)
            && self.provider.is_non_null_adt(adt)
        {
            return Ok(Answer::Have(true));
        }
        if let (PNode::Ptr(Mutbl::Mut, _) | PNode::Ref(Mutbl::Mut, _), PNode::Adt(adt, _)) = (sn, dn)
            && self.provider.is_non_null_adt(adt)
        {
            return Ok(Answer::Have(true));
        }
        if let (PNode::Ptr(Mutbl::Not, p) | PNode::Ref(Mutbl::Not, p), PNode::Adt(adt, _)) = (sn, dn)
            && self.provider.is_non_null_adt(adt)
        {
            return match self.ty_has_unsafe_cell(ss, p, &[], 0)? {
                Answer::Have(has_cell) => Ok(Answer::Have(!has_cell)),
                Answer::Need(need) => Ok(Answer::Need(need)),
            };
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
                        TySpace::Body => self.provider.resolve_call_in(self.inst, Callee::FnItem { key, args }),
                        TySpace::Store => self.provider.resolve_store_fn_def(key, args),
                    };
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
                _ => return Ok(Answer::Have(Target::Unseen(Unseen::FnPtr))),
            }
        }
        Err(EffectDriverError::TypeCycle(ty))
    }

    fn resolve_param_ty(&self, ty: PTy) -> Result<(PTy, PNode), EffectDriverError> {
        let mut cur = ty;
        for _ in 0..MAX_TYPE_UNWRAP_DEPTH {
            let node = self.node(cur)?;
            match node {
                PNode::Pat(base, _) => cur = base,
                other => return Ok((cur, other)),
            }
        }
        Err(EffectDriverError::TypeCycle(ty))
    }
}

impl<P: EffectProvider> EffectFacts for CheckedEffectFacts<'_, '_, '_, P> {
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
                let elems = self.ty_list(list)?;
                if elems.is_empty() { Shape::Scalar } else { Shape::Other }
            }
            PNode::Ref(mutbl, pointee) => Shape::Ref { mutbl, pointee },
            PNode::OutRef(pointee) => Shape::Ref { mutbl: Mutbl::Mut, pointee },
            PNode::Ptr(mutbl, pointee) => Shape::Ptr { mutbl, pointee },
            PNode::Array(elem, _) | PNode::Slice(elem) => Shape::Elem(elem),
            PNode::Adt(key, args) => {
                if self.provider.is_box_adt(key) {
                    let elems = self.ty_list(args)?;
                    if let Some(pointee) = elems.get(0) {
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
            Callee::Method { key, args } if self.provider.is_fn_trait_method(key) => {
                let list = self.ty_list(args)?;
                if let Some(self_ty) = list.get(0) {
                    return self.callable_in(TySpace::Body, self_ty);
                }
                self.provider.resolve_call_in(self.inst, callee)
            }
            Callee::FnItem { key, args } | Callee::Intrinsic { key, args }
                if self.provider.is_const_eval_select_intrinsic(key) =>
            {
                // `const_eval_select<ARG, F, G, RET>`: at runtime always invokes `G` (arg #2).
                let list = self.ty_list(args)?;
                if let Some(rt_fn_ty) = list.get(2) {
                    return self.callable_in(TySpace::Body, rt_fn_ty);
                }
                self.provider.resolve_call_in(self.inst, callee)
            }
            Callee::FnItem { key, args } | Callee::Intrinsic { key, args }
                if self.provider.is_transmute_intrinsic(key) =>
            {
                let list = self.ty_list(args)?;
                let row = if let (Some(src), Some(dst)) = (list.get(0), list.get(1)) {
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
            Callee::Method { key, args } => {
                // If `Self` is an uninstantiated type parameter of this body that carries an
                // explicit effect bound (`impl<#[blaze::pure] P: Plants>`, `fn f<#[blaze::pure] Y>`),
                // honor that bound directly for any trait method call on `Self`.
                let list = self.ty_list(args)?;
                if let Some(mut cur_ty) = list.get(0) {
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
                            _ => break,
                        }
                    }
                }
                self.provider.resolve_call_in(self.inst, Callee::Method { key, args })
            }
            Callee::FnItem { .. } | Callee::Intrinsic { .. } => {
                self.provider.resolve_call_in(self.inst, callee)
            }
        }
    }

    fn callable(&self, ty: PTy) -> Result<Answer<Target<Self::Inst>, Self::Need>, Self::Error> {
        self.callable_in(TySpace::Body, ty)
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
                    let elems = self.ty_list(list)?;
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

    fn int_width(&self, ty: PTy) -> Option<(bool, u32)> {
        let (_, node) = self.resolve_param_ty(ty).ok()?;
        match node {
            PNode::Int(blaze_typeck::IntTy::I8) => Some((true, 8)),
            PNode::Int(blaze_typeck::IntTy::I16) => Some((true, 16)),
            PNode::Int(blaze_typeck::IntTy::I32) => Some((true, 32)),
            PNode::Int(blaze_typeck::IntTy::I64 | blaze_typeck::IntTy::Isize) => Some((true, 64)),
            PNode::Int(blaze_typeck::IntTy::I128) => Some((true, 128)),
            PNode::Uint(blaze_typeck::UintTy::U8) => Some((false, 8)),
            PNode::Uint(blaze_typeck::UintTy::U16) => Some((false, 16)),
            PNode::Uint(blaze_typeck::UintTy::U32) => Some((false, 32)),
            PNode::Uint(blaze_typeck::UintTy::U64 | blaze_typeck::UintTy::Usize) => Some((false, 64)),
            PNode::Uint(blaze_typeck::UintTy::U128) => Some((false, 128)),
            _ => None,
        }
    }

    fn const_item_scalar(&self, key: ItemKey) -> Result<Answer<Option<u128>, Self::Need>, Self::Error> {
        self.provider.const_item_scalar(key)
    }

    fn const_param_scalar(&self, index: u32) -> Option<u128> {
        let ty = *self.type_args.get(usize::try_from(index).ok()?)?;
        match self.store_tys.get(ty).copied()? {
            PNode::ConstValue { bits, .. } => Some(bits),
            _ => None,
        }
    }

    fn type_size(&self, ty: PTy) -> Option<u64> {
        let (_, _, node) = self.resolve_in(TySpace::Body, ty, &[]).ok()?;
        match node {
            PNode::Bool | PNode::Int(blaze_typeck::IntTy::I8) | PNode::Uint(blaze_typeck::UintTy::U8) => Some(1),
            PNode::Int(blaze_typeck::IntTy::I16) | PNode::Uint(blaze_typeck::UintTy::U16) => Some(2),
            PNode::Char
            | PNode::Int(blaze_typeck::IntTy::I32)
            | PNode::Uint(blaze_typeck::UintTy::U32)
            | PNode::Float(blaze_typeck::FloatTy::F32) => Some(4),
            PNode::Int(blaze_typeck::IntTy::I64 | blaze_typeck::IntTy::Isize)
            | PNode::Uint(blaze_typeck::UintTy::U64 | blaze_typeck::UintTy::Usize)
            | PNode::Float(blaze_typeck::FloatTy::F64) => Some(8),
            PNode::Int(blaze_typeck::IntTy::I128) | PNode::Uint(blaze_typeck::UintTy::U128) => Some(16),
            _ => None,
        }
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
    let mut solver = Solver::new(alloc);
    check_body_effects_with_solver(&mut solver, body_view, checked, owner_summary, provider, bodies, alloc)
}

/// Resumable version of [`check_body_effects`] that preserves `solver`'s cached scans and settled
/// SCC summaries across [`EffectCheckOutcome::Need`] rounds so deep call graphs resolve in O(N)
/// scans instead of O(N^2).
pub(crate) fn check_body_effects_with_solver<'a, 'b, 'c, P, B>(
    solver: &mut Solver<'a, EffectInst>,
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

    let all_trusted = matches!(
        owner_summary.declared,
        ItemRow::Trusted { bound, trusted } if bound.union(trusted).contains(EffectSet::HOST_ALL)
    );

    // Zero-cost fast path for unmarked or fully-trusted code that calls no effect-bounded generic
    // function.
    if (owner_summary.declared == ItemRow::Unmarked || all_trusted) && !any_bounded_callee {
        return EffectCheckOutcome::Clean;
    }

    let root = EffectInst::item(body_view.owner);
    let mut src = DriverSource {
        root,
        body_view,
        checked,
        owner_summary,
        provider,
        bodies,
        alloc,
        need_root_bound_args: any_bounded_callee,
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
        ItemRow::Trusted { bound, trusted } if !bound.union(trusted).contains(EffectSet::HOST_ALL) => {
            let declared = Declared::Bound(bound);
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
        ItemRow::Unmarked | ItemRow::Trusted { .. } => {
            // Only scan the root body to collect its bounded call arguments; avoid solving
            // unrelated unmarked callees of this body.
            match solver.ensure_known(root, &mut src) {
                Ok(Answer::Have(())) => {}
                Ok(Answer::Need(need)) => return EffectCheckOutcome::Need(need),
                Err(e) => return EffectCheckOutcome::Error(EffectCheckError::from_solve(e)),
            }
        }
        ItemRow::Malformed(err) => return EffectCheckOutcome::Malformed(err),
    }

    let mut root_bound_args: AVec<'a, BoundArg<EffectInst>> = Vec::new_in(alloc);
    root_bound_args.extend_from_slice(solver.bound_args(root));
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
        findings.push(format_declared_finding(root, declared, violation, solver, provider, alloc));
    }
    for v in arg_violations.iter() {
        findings.push(format_arg_finding(root, *v, solver, provider, alloc));
    }
    EffectCheckOutcome::Violations(findings)
}

/// Runs [`check_body_effects_with_solver`] on a `pure fn` (`sig::PURE`) or `! {}` body and, when
/// effect-clean, bridges the settled summary into [`blaze_typeck::rules::pure_inline::check_blaze_pure`]
/// to mint a deterministic [`blaze_typeck::rules::pure_inline::PureProof`] witness.
///
/// Returns `(outcome, Some(proof))` iff `outcome` is [`EffectCheckOutcome::Clean`],
/// `owner_summary.declared` demands strict purity (`EffectSet::PURE`), and `check_blaze_pure`
/// accepts the settled body effects.
pub(crate) fn check_pure_fn_with_solver<'a, 'b, 'c, P, B>(
    solver: &mut Solver<'a, EffectInst>,
    body_view: BodyView<'b>,
    checked: &'b Checked<'c>,
    owner_summary: FnEffectSummary<'b>,
    body_hash: u64,
    provider: &'b P,
    bodies: &mut B,
    alloc: Alloc<'a>,
) -> (EffectCheckOutcome<'a>, Option<blaze_typeck::rules::pure_inline::PureProof>)
where
    P: EffectProvider,
    B: EffectBodies<'a>,
{
    let outcome = check_body_effects_with_solver(
        solver,
        body_view,
        checked,
        owner_summary,
        provider,
        bodies,
        alloc,
    );
    if !matches!(outcome, EffectCheckOutcome::Clean) {
        return (outcome, None);
    }
    let strict_pure = matches!(
        owner_summary.declared,
        ItemRow::Declared(Declared::Bound(row) | Declared::Exact(row)) if row.is_pure()
    );
    if !strict_pure {
        return (outcome, None);
    }
    let root = EffectInst::item(body_view.owner);
    let settled = solver.summary(root).map_or(EffectSet::PURE, |s| judge(s).row);
    let input = blaze_typeck::rules::pure_inline::PureCheckInput {
        item: body_view.owner,
        body_hash,
        effects: settled,
        mutable_statics: &[],
        capability_params: &[],
        inline_asm_exprs: &[],
        callees: &[],
    };
    let proof = blaze_typeck::rules::pure_inline::check_blaze_pure(&input, alloc).ok();
    (outcome, proof)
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
        let (declared, scanned) = match got {
            BodyOrSummary::RootBody(body) => {
                let facts = CheckedEffectFacts::from_checked(
                    body,
                    self.body_view,
                    self.checked,
                    self.owner_summary,
                    self.provider,
                );
                (self.owner_summary.declared, scan(body, &facts, self.alloc))
            }
            BodyOrSummary::Body { body, tys, summary } => {
                let facts = CheckedEffectFacts::from_parts(body, inst, tys, summary, self.provider);
                (summary.declared, scan(body, &facts, self.alloc))
            }
            BodyOrSummary::Summary(summary) => {
                if inst == self.root && self.need_root_bound_args {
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
            row.emit_canonical(|s| out.push_str(s));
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
        Op::Suspend => out.push_str("coroutine suspension (`suspend`)"),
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
    const NOALLOC_ROW: ItemRow = ItemRow::Declared(Declared::Bound(EffectSet::HOST_ALL.difference(EffectSet::ALLOC)));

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
            for_indices_loops: &[],
            mut_method_bases: &[],
            requires: &[],
            ensures: &[],
            ensures_ret: None,
            region_stmts: &[],
            with_stmts: &[],
            with_blocks: &[],
            pat_regions: &[],
            expr_regions: &[],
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
            bounds_elided: Vec::new_in(alloc),
            findings: Vec::new_in(alloc),
            undecided: Vec::new_in(alloc),
            inferred_output: None,
            suspends: false,
            call_using_args: Vec::new_in(alloc),
            local_region_owners: Vec::new_in(alloc),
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
                | K_MAP_SELF_CALL => Target::Body(EffectInst::item(key)),
                _ => Target::Unseen(Unseen::Foreign),
            };
            Ok(Answer::Have(target))
        }

        fn format_inst(&self, inst: EffectInst, out: &mut AString<'_>) {
            let name = match inst {
                EffectInst::Item { key: K_CELL_SET, .. } => "Cell::set",
                EffectInst::Item { key: K_BUMP, .. } => "bump",
                EffectInst::Item { key: K_OUTER, .. } => "outer",
                EffectInst::Item { key: K_BUMP_MUT, .. } => "bump_mut",
                EffectInst::Item { key: K_TOUCH_STATIC, .. } => "touch_static",
                EffectInst::Item { key: K_ALLOC_WRAPPER, .. } => "alloc_wrapper",
                EffectInst::Item { key: K_ALLOC_HELPER, .. } => "alloc_helper",
                EffectInst::Item { key: K_MAP, .. } => "map",
                EffectInst::Item { key: K_CALLER_IMPURE, .. } => "caller_impure",
                EffectInst::Item { key: K_CALLER_PURE, .. } => "caller_pure",
                EffectInst::Item { key: K_MAP_SELF_CALL, .. } => "map_self",
                EffectInst::Closure { owner: K_CALLER_IMPURE, ordinal: 0, .. } => "caller_impure::{closure#0}",
                EffectInst::Closure { owner: K_CALLER_PURE, ordinal: 0, .. } => "caller_pure::{closure#0}",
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
        let mut bodies = TestBodies::new(EffectInst::item(K_UNMARKED), &[], alloc);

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
            EffectInst::item(K_BUMP_MUT),
            &[(EffectInst::item(K_BUMP_MUT), BUMP_MUT_BODY)],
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
            EffectInst::item(K_OUTER),
            &[
                (EffectInst::item(K_OUTER), OUTER_BODY),
                (EffectInst::item(K_BUMP), BUMP_BODY),
                (EffectInst::item(K_CELL_SET), CELL_SET_BODY),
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
            &[EffectInst::item(K_OUTER), EffectInst::item(K_BUMP), EffectInst::item(K_CELL_SET)]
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
            EffectInst::item(K_TOUCH_STATIC),
            &[(EffectInst::item(K_TOUCH_STATIC), TOUCH_STATIC_BODY)],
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
            EffectInst::item(K_ALLOC_WRAPPER),
            &[
                (EffectInst::item(K_ALLOC_WRAPPER), ALLOC_WRAPPER_BODY),
                (EffectInst::item(K_ALLOC_HELPER), ALLOC_HELPER_BODY),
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
        assert_eq!(findings[0].chain[0].body, EffectInst::item(K_ALLOC_WRAPPER));
        assert_eq!(findings[0].chain[1].body, EffectInst::item(K_ALLOC_HELPER));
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
            EffectInst::item(K_CALLER_IMPURE),
            &[
                (EffectInst::item(K_CALLER_IMPURE), CALLER_IMPURE_BODY),
                (EffectInst::closure(K_CALLER_IMPURE, 0), IMPURE_CLOSURE_BODY),
                (EffectInst::item(K_CELL_SET), CELL_SET_BODY),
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
        assert_eq!(f.chain[0].body, EffectInst::closure(K_CALLER_IMPURE, 0));
        assert_eq!(f.chain[1].body, EffectInst::item(K_CELL_SET));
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
            EffectInst::item(K_CALLER_PURE),
            &[
                (EffectInst::item(K_CALLER_PURE), CALLER_PURE_BODY),
                (EffectInst::closure(K_CALLER_PURE, 0), PURE_CLOSURE_BODY),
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
            EffectInst::item(K_MAP_SELF_CALL),
            &[(EffectInst::item(K_MAP_SELF_CALL), MAP_SELF_CALL_BODY)],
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
            EffectInst::item(K_MAP_SELF_CALL),
            &[(EffectInst::item(K_MAP_SELF_CALL), MAP_SELF_CALL_BODY)],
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

    #[test]
    fn foreign_table_and_core_arch_intrinsics_honest_effect_checking() {
        const K_PTHREAD_SELF: ItemKey = ItemKey(0x201);
        const K_READ: ItemKey = ItemKey(0x202);
        const K_MALLOC: ItemKey = ItemKey(0x203);
        const K_CRC32CD: ItemKey = ItemKey(0x204);
        const K_ROOT: ItemKey = ItemKey(0x210);

        struct ForeignTableWorld<'a> {
            tys: PortableTys<'a>,
        }

        impl EffectProvider for ForeignTableWorld<'_> {
            fn fn_summary(&self, _key: ItemKey) -> Result<Answer<Option<FnEffectSummary<'_>>, EffectNeed>, EffectDriverError> {
                Ok(Answer::Have(Some(FnEffectSummary::unmarked(&[], self.tys.view()))))
            }

            fn static_kind(&self, _key: ItemKey) -> Result<Answer<StaticKind, EffectNeed>, EffectDriverError> {
                Ok(Answer::Have(StaticKind::Frozen))
            }

            fn resolve_callee(&self, callee: Callee) -> Result<Answer<Target<EffectInst>, EffectNeed>, EffectDriverError> {
                let Callee::FnItem { key, .. } = callee else {
                    return Ok(Answer::Have(Target::Unseen(Unseen::Foreign)));
                };
                let target = match key {
                    K_PTHREAD_SELF => Target::Row {
                        row: blaze_effects::foreign_effect_row("pthread_self").expect("pthread_self"),
                        from: RowFrom::Foreign,
                    },
                    K_READ => Target::Row {
                        row: blaze_effects::foreign_effect_row("read").expect("read"),
                        from: RowFrom::Foreign,
                    },
                    K_MALLOC => Target::Row {
                        row: blaze_effects::foreign_effect_row("malloc").expect("malloc"),
                        from: RowFrom::Foreign,
                    },
                    K_CRC32CD => Target::Row {
                        row: blaze_effects::core_arch_intrinsic_effect_row("___crc32cd").expect("___crc32cd"),
                        from: RowFrom::Intrinsic,
                    },
                    _ => Target::Unseen(Unseen::Foreign),
                };
                Ok(Answer::Have(target))
            }

            fn format_inst(&self, inst: EffectInst, out: &mut AString<'_>) {
                let _ = write!(out, "{inst:?}");
            }

            fn format_item(&self, key: ItemKey, out: &mut AString<'_>) {
                let _ = write!(out, "item#{:x}", key.0);
            }
        }

        let h = heap();
        let alloc = h.alloc();
        let world = ForeignTableWorld { tys: make_types(alloc) };
        let noalloc_nopanic_nonblocking = ItemRow::Declared(Declared::Bound(
            EffectSet::HOST_ALL
                .difference(EffectSet::ALLOC)
                .difference(EffectSet::PANIC)
                .difference(EffectSet::BLOCK),
        ));
        let nonblocking = ItemRow::Declared(Declared::Bound(EffectSet::HOST_ALL.difference(EffectSet::BLOCK)));
        let noalloc = ItemRow::Declared(Declared::Bound(EffectSet::HOST_ALL.difference(EffectSet::ALLOC)));

        // 1. Non-blocking OS query (`pthread_self`) passes `noalloc + nopanic + nonblocking`.
        const CALL_PTHREAD: &str = "local _0: t0 return\nbb0:\n  call fn k201<0,0>() -> _0 then bb1 unwind continue @0..14\nbb1:\n  return\n";
        let checked = make_checked(&[], alloc);
        let mut bodies = TestBodies::new(EffectInst::item(K_ROOT), &[(EffectInst::item(K_ROOT), CALL_PTHREAD)], alloc);
        let res = check_body_effects(
            make_body_view(K_ROOT),
            &checked,
            FnEffectSummary { declared: noalloc_nopanic_nonblocking, param_effects: &[], inputs: &[], input_tys: checked.types.view() },
            &world,
            &mut bodies,
            alloc,
        );
        assert!(matches!(res, EffectCheckOutcome::Clean), "pthread_self should pass: {res:?}");

        // 2. Pure `core_arch` CRC32 intrinsic (`___crc32cd`) passes `#[blaze::pure]`.
        const CALL_CRC32: &str = "local _0: t0 return\nbb0:\n  call fn k204<0,0>() -> _0 then bb1 unwind continue @0..11\nbb1:\n  return\n";
        let mut bodies = TestBodies::new(EffectInst::item(K_ROOT), &[(EffectInst::item(K_ROOT), CALL_CRC32)], alloc);
        let res = check_body_effects(
            make_body_view(K_ROOT),
            &checked,
            FnEffectSummary { declared: PURE_ROW, param_effects: &[], inputs: &[], input_tys: checked.types.view() },
            &world,
            &mut bodies,
            alloc,
        );
        assert!(matches!(res, EffectCheckOutcome::Clean), "___crc32cd should be pure: {res:?}");

        // 3. Blocking syscall (`read`) is refused by `#[blaze::nonblocking]` with BLOCK.
        const CALL_READ: &str = "local _0: t0 return\nbb0:\n  call fn k202<0,0>() -> _0 then bb1 unwind continue @0..6\nbb1:\n  return\n";
        let mut bodies = TestBodies::new(EffectInst::item(K_ROOT), &[(EffectInst::item(K_ROOT), CALL_READ)], alloc);
        let res = check_body_effects(
            make_body_view(K_ROOT),
            &checked,
            FnEffectSummary { declared: nonblocking, param_effects: &[], inputs: &[], input_tys: checked.types.view() },
            &world,
            &mut bodies,
            alloc,
        );
        let EffectCheckOutcome::Violations(findings) = res else {
            panic!("blocking `read` must fail nonblocking check, got {res:?}");
        };
        assert_eq!(findings.len(), 1);
        assert_eq!(findings[0].word, EffectSet::BLOCK);

        // 4. Allocating C call (`malloc`) is refused by `#[blaze::noalloc]` with ALLOC.
        const CALL_MALLOC: &str = "local _0: t0 return\nbb0:\n  call fn k203<0,0>() -> _0 then bb1 unwind continue @0..8\nbb1:\n  return\n";
        let mut bodies = TestBodies::new(EffectInst::item(K_ROOT), &[(EffectInst::item(K_ROOT), CALL_MALLOC)], alloc);
        let res = check_body_effects(
            make_body_view(K_ROOT),
            &checked,
            FnEffectSummary { declared: noalloc, param_effects: &[], inputs: &[], input_tys: checked.types.view() },
            &world,
            &mut bodies,
            alloc,
        );
        let EffectCheckOutcome::Violations(findings) = res else {
            panic!("allocating `malloc` must fail noalloc check, got {res:?}");
        };
        assert_eq!(findings.len(), 1);
        assert_eq!(findings[0].word, EffectSet::ALLOC);
    }

    #[test]
    fn wave1_pure_fn_rejects_fs_net_alloc_panic_and_mints_pure_proof_for_pure_body() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        const K_ROOT: ItemKey = ItemKey(0x300);
        const K_FS_OP: ItemKey = ItemKey(0x301);
        const K_NET_OP: ItemKey = ItemKey(0x302);
        const K_ALLOC_OP: ItemKey = ItemKey(0x303);
        const K_PANIC_OP: ItemKey = ItemKey(0x304);
        const K_PURE_OP: ItemKey = ItemKey(0x305);

        struct CapEffectWorld;

        impl EffectProvider for CapEffectWorld {
            fn fn_summary(
                &self,
                _key: ItemKey,
            ) -> Result<Answer<Option<FnEffectSummary<'_>>, EffectNeed>, EffectDriverError> {
                Ok(Answer::Have(None))
            }

            fn static_kind(&self, _key: ItemKey) -> Result<Answer<StaticKind, EffectNeed>, EffectDriverError> {
                Ok(Answer::Have(StaticKind::Frozen))
            }

            fn resolve_callee(&self, callee: Callee) -> Result<Answer<Target<EffectInst>, EffectNeed>, EffectDriverError> {
                let Callee::FnItem { key, .. } = callee else {
                    return Ok(Answer::Have(Target::Unseen(Unseen::FnPtr)));
                };
                let row = match key {
                    K_FS_OP => EffectSet::FS,
                    K_NET_OP => EffectSet::NET,
                    K_ALLOC_OP => EffectSet::ALLOC,
                    K_PANIC_OP => EffectSet::PANIC,
                    K_PURE_OP => EffectSet::PURE,
                    _ => return Ok(Answer::Have(Target::Unseen(Unseen::NoBody))),
                };
                Ok(Answer::Have(Target::Row { row, from: RowFrom::Foreign }))
            }

            fn format_inst(&self, inst: EffectInst, out: &mut AString<'_>) {
                let _ = write!(out, "{inst:?}");
            }

            fn format_item(&self, key: ItemKey, out: &mut AString<'_>) {
                let _ = write!(out, "item#{:x}", key.0);
            }
        }

        let world = CapEffectWorld;
        let checked = make_checked(&[], alloc);

        // Build `pure fn` ItemRow via `MarksReader::read_sig_pure` (matching Wave 1 `sig::PURE`).
        let mut pure_mr = blaze_effects::MarksReader::new();
        pure_mr.read_sig_pure();
        let sig_pure_row = pure_mr.finish();
        assert_eq!(sig_pure_row, ItemRow::Declared(Declared::Bound(EffectSet::PURE)));

        // 1. Pure body calling a pure leaf passes `check_pure_fn_with_solver` and mints `PureProof`.
        const CALL_PURE: &str = "local _0: t0 return\nbb0:\n  call fn k305<0,0>() -> _0 then bb1 unwind continue @0..9\nbb1:\n  return\n";
        let mut bodies = TestBodies::new(EffectInst::item(K_ROOT), &[(EffectInst::item(K_ROOT), CALL_PURE)], alloc);
        let mut solver = Solver::new(alloc);
        let (outcome, proof) = check_pure_fn_with_solver(
            &mut solver,
            make_body_view(K_ROOT),
            &checked,
            FnEffectSummary { declared: sig_pure_row, param_effects: &[], inputs: &[], input_tys: checked.types.view() },
            0x5151_1234,
            &world,
            &mut bodies,
            alloc,
        );
        assert!(matches!(outcome, EffectCheckOutcome::Clean), "pure body must pass: {outcome:?}");
        let proof = proof.expect("pure fn with pure body must mint PureProof");
        assert_eq!(proof.item(), K_ROOT);
        assert!(proof.can_hoist_across_stores());

        // 2. `pure fn` calling Fs / Net / Alloc / Panic callees is rejected with the exact effect bit.
        let cases: [(&str, EffectSet); 4] = [
            ("local _0: t0 return\nbb0:\n  call fn k301<0,0>() -> _0 then bb1 unwind continue @0..7\nbb1:\n  return\n", EffectSet::FS),
            ("local _0: t0 return\nbb0:\n  call fn k302<0,0>() -> _0 then bb1 unwind continue @0..8\nbb1:\n  return\n", EffectSet::NET),
            ("local _0: t0 return\nbb0:\n  call fn k303<0,0>() -> _0 then bb1 unwind continue @0..10\nbb1:\n  return\n", EffectSet::ALLOC),
            ("local _0: t0 return\nbb0:\n  call fn k304<0,0>() -> _0 then bb1 unwind continue @0..10\nbb1:\n  return\n", EffectSet::PANIC),
        ];
        for (body_src, expected_effect) in cases {
            let mut bodies = TestBodies::new(EffectInst::item(K_ROOT), &[(EffectInst::item(K_ROOT), body_src)], alloc);
            let mut solver = Solver::new(alloc);
            let (outcome, proof) = check_pure_fn_with_solver(
                &mut solver,
                make_body_view(K_ROOT),
                &checked,
                FnEffectSummary { declared: sig_pure_row, param_effects: &[], inputs: &[], input_tys: checked.types.view() },
                0x5151_5678,
                &world,
                &mut bodies,
                alloc,
            );
            assert_eq!(proof, None, "impure body must never mint PureProof");
            let EffectCheckOutcome::Violations(findings) = outcome else {
                panic!("pure fn calling {expected_effect} must fail, got {outcome:?}");
            };
            assert_eq!(findings.len(), 1);
            assert_eq!(findings[0].word, expected_effect);
        }

        // 3. Wave 1 `! {Fs}` row allows `Fs` calls and rejects `Net` calls.
        let mut fs_mr = blaze_effects::MarksReader::new();
        fs_mr.read_sig_effect_row(EffectSet::FS, false);
        let fs_only_row = fs_mr.finish();

        let mut bodies_fs = TestBodies::new(EffectInst::item(K_ROOT), &[(EffectInst::item(K_ROOT), cases[0].0)], alloc);
        let res_fs = check_body_effects(
            make_body_view(K_ROOT),
            &checked,
            FnEffectSummary { declared: fs_only_row, param_effects: &[], inputs: &[], input_tys: checked.types.view() },
            &world,
            &mut bodies_fs,
            alloc,
        );
        assert!(matches!(res_fs, EffectCheckOutcome::Clean), "! {{Fs}} calling Fs must pass: {res_fs:?}");

        let mut bodies_net = TestBodies::new(EffectInst::item(K_ROOT), &[(EffectInst::item(K_ROOT), cases[1].0)], alloc);
        let res_net = check_body_effects(
            make_body_view(K_ROOT),
            &checked,
            FnEffectSummary { declared: fs_only_row, param_effects: &[], inputs: &[], input_tys: checked.types.view() },
            &world,
            &mut bodies_net,
            alloc,
        );
        let EffectCheckOutcome::Violations(net_findings) = res_net else {
            panic!("! {{Fs}} calling Net must fail, got {res_net:?}");
        };
        assert_eq!(net_findings.len(), 1);
        assert_eq!(net_findings[0].word, EffectSet::NET);
    }
}
