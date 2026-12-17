//! Borrow and move facts shared by structural AIR emission and region lowering.

#![forbid(unsafe_code)]

use blaze_flow::flow::Origin;
use blaze_own::cap::BrandedVec;
use blaze_own::{BrandedAlloc, LinearGuard, Vec};
use core::alloc::Allocator;

use crate::region_facts::{
    ClauseView, ColView, Outlives, ParamsView, RegionFacts, RegionsUnread, SigRegions, UnreadWhy,
};
use crate::regions::{Arity, MOST_REGION_STEPS, NotKnown, Region, Unknown, region_arity};
use crate::{Checked, ExprId, FloatTy, IntTy, ItemKey, List, Mutbl, Name, PNode, PTy, PTys, UintTy};

/// What the lowering needs to know about an ADT (flow.md section 7, question (e)).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdtFacts {
    /// A `Copy` impl exists; the type is `Copy` when its type arguments are (the derive's rule).
    pub copy: bool,
    /// The type implements `Drop` (its fields cannot be moved out).
    pub drop_impl: bool,
    /// Dropping it may run code (a `Drop` impl, or a field that does).
    pub needs_drop: bool,
    /// How many lifetime parameters its head declares: one origin position each, in declared
    /// order, each invariant (blaze-ladder front2 lifetimes.rs `Grain::PerParam`).
    pub lifetimes: u32,
    pub union: bool,
    pub is_enum: bool,
    pub is_box: bool,
}

/// How a field's declared type begins, for a pattern that peels references under the field
/// ([`Facts::field_lead`]). The Reference, "Binding modes": a non-reference pattern (a struct,
/// tuple struct, tuple or slice pattern) met by a reference derefs it and makes the default
/// binding mode `ref` (`ref mut` for a `&mut` met under a move mode). The type the subpattern
/// meets is the field's declared type at the ADT's type arguments, which the type checker's
/// record does not hold (it records the subpattern's type AFTER its peels, rules/pat.rs
/// `step_pat`, not `pat_adjustments`): this is what lets the lowering rebuild it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FieldLead {
    /// Declared as the ADT's type parameter `i` (`Some(T)`'s field): the field's type is the
    /// `i`th type argument, whatever references it holds.
    Param(u32),
    /// Declared `&'a T` or `&'a mut T` (`mutbl`), whose referent is the ADT's type parameter
    /// `param` (`Some`), or a type whose head is no reference, type parameter, projection,
    /// opaque type or trait object (`None`: after this one peel the subpattern meets its own
    /// type).
    Ref { mutbl: Mutbl, param: Option<u32> },
    /// Declared as a type whose head is no reference, type parameter, projection, opaque type
    /// or trait object (an ADT, a tuple, a scalar, an array): nothing to peel there.
    Plain,
    /// Any other declared type (a projection or an opaque type that may normalize to a
    /// reference, two references over a non-parameter): its peels are not read.
    Unread,
}

/// What stands at one stretch of origin positions of a field's DECLARED type, in the order the
/// lowering counts positions (`npos`: pre-order, a reference's own before its referent's, an
/// ADT's lifetimes before its arguments'; one for a trait object, an opaque type or an alias),
/// for [`Facts::field_regions`]. The field's type is its declared type at the ADT's arguments
/// (the Reference, "Generic parameters": a generic item's fields are its declared field types
/// with every parameter substituted), so each of its positions IS one of the value's: a
/// field's region is no fresh region the borrow check may choose.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FieldRegion {
    /// One position: the ADT's lifetime parameter `i`, in declared order.
    Lifetime(u32),
    /// One position: `'static` (written, or a trait object's default with no bound: the
    /// Reference, "Default trait object lifetimes").
    Static,
    /// Every position of the ADT's type argument `i` (its index in the record's argument
    /// list, as [`Facts::field_param`] counts it), in that argument's own order: a field
    /// declared as the parameter `T`, or `T` standing anywhere in it.
    Arg(u32),
    /// One position: a lifetime bound by a fn-pointer type of the field's written type
    /// (`f: fn(&u8)`, sig.rs `Region::Bound`, numbered within the field), no region of the
    /// value's: an existential origin of the field's place, one per number (lane B15).
    Bound(u32),
}

/// The outer constructor shape of a trait impl's `Self` type (used to match projections on
/// the caller's own enclosing trait impl `Self`, e.g. `Zip<A, B>::Item` or `(&T0, &T1)::Item`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SelfShape {
    Adt(ItemKey),
    Ref(Mutbl),
    Ptr(Mutbl),
    Tuple(u32),
    Bool,
    Char,
    Int(IntTy),
    Uint(UintTy),
    Float(FloatTy),
    Str,
    Slice,
    Array,
}

/// The enclosing trait impl of the body owner, when the body is a method of a trait impl
/// whose `Self` type has a matchable outer constructor (`Adt`, `Ref`, or `Tuple`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OwnerTraitImpl {
    pub imp: ItemKey,
    pub trait_: ItemKey,
    pub generics: u32,
    pub self_shape: SelfShape,
    /// `true` when `imp` is the body owner's own enclosing impl (whose lifetime and type parameter
    /// indices `0..` coincide with the body's leading parameters); `false` for a supertrait impl.
    pub is_enclosing: bool,
}

/// Metadata for a trait fn's RPITIT opaque (`-> impl Trait` or `async fn` in a trait, RFC 3425):
/// maps the opaque back to its trait, synthetic associated type name, trait fn, method name,
/// trait generic count (including `Self`), and optional default `Twin` opaque key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RpititOpaque {
    pub trait_: ItemKey,
    pub name: Name,
    pub trait_fn: ItemKey,
    pub fn_name: Name,
    pub trait_types: u32,
    pub default_twin: Option<ItemKey>,
}

/// What the lowering needs to know about a callee's signature (flow.md section 7, heads).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CalleeFacts {
    /// The signature writes a lifetime (`'a`, `'static`): its relations need the heads' lifetime
    /// part, not built; such a call is refused.
    pub writes_lifetimes: bool,
    /// The first input is `&self` or `&mut self`: elided outputs take its lifetime.
    pub self_ref: bool,
    /// A C-variadic foreign fn (`extern "C" fn(..., ...)`): calls may pass extra trailing
    /// arguments beyond the declared formal inputs (each carrying no lifetime slots).
    pub c_variadic: bool,
}

/// The facts the type checker's record does not hold (flow.md section 7: the named questions).
///
/// Required answers carry the facts that the checked record does not hold. Optional facts
/// document their unread behavior. The signature view ([`Facts::sig`]) is derived from
/// [`Facts::regions`].
pub trait Facts {
    fn adt(&self, adt: ItemKey) -> Option<AdtFacts>;
    fn callee(&self, item: ItemKey) -> Option<CalleeFacts>;
    /// The head records' regions (D148, flow.md "Lifetimes are produced once and carried beside
    /// the types"): every lifetime of a declared type the lowering reads comes from here, never
    /// from a text. Not known: [`NoRegions`], every item's regions unread, so a call that
    /// carries a lifetime is refused by name (`Form::RegionsUnread`), never guessed.
    fn regions(&self) -> &dyn RegionFacts;
    /// The type table the columns of [`Facts::regions`] are laid over (each `ColView::ty`, its
    /// declared types): the head records' (front2 `Store::tys`), never the checked record's,
    /// whose `PTy`s number other types. `None`: the columns were laid over the checked record's
    /// own table (the fixtures import their declared heads into it, region_fixture.rs).
    /// Every declared type of a column is read in this table and only here
    /// (`Lower::head_node`); a count of the body's own types is compared with it, never a
    /// `PTy` of one table read in the other.
    fn region_tys(&self) -> Option<PTys<'_>>;
    /// The lifetime part of `item`'s signature (flow.md, "What the signature must say (H1)"),
    /// read from [`Facts::regions`]: the body's own gives its placeholders and what is known
    /// among them; a callee's is instantiated at each call, each `Param` and each `Late` one
    /// fresh origin a call. `Err`: not read, and why (the one refusal, `Form::RegionsUnread`).
    /// Not to be answered another way: there is one source of a fn's regions.
    fn sig(&self, item: ItemKey) -> Result<SigLife<'_>, RegionsUnread> {
        self.regions().sig(item).map(SigLife::new)
    }
    /// The variance of each generic parameter of ADT `adt` (the Reference, "Subtyping and
    /// Variance": an ADT is variant in a parameter as its fields are), its lifetime parameters
    /// first, then its type parameters, in head order (variance.rs). A slice shorter than the
    /// parameters leaves the rest invariant, as `None` leaves every one (the sound answer).
    /// Whoever answers files the read of what the variances were computed from (rule 21).
    fn adt_variances(&self, adt: ItemKey) -> Option<&[Variance]>;
    /// The bounds the body owner's signature types imply, and its impl's header types (RFC
    /// 1214: a fn assumes its inputs and output well-formed, an impl its header), whole: every
    /// reference's `T: 'r` and every ADT's requirements, declared and inferred (RFC 2093),
    /// split componentwise, in the owner's numbering: `(type parameter, region)` and
    /// `(long, short)`. `None`: not computed (nothing beyond what `signature` reads itself).
    /// Whoever answers files the reads it was computed from (rule 21).
    fn implied_bounds(&self) -> Option<(&[(u32, Region)], &[(Region, Region)])>;
    /// Whether the body is a constant initializer: a `const` or `static` item's, or an
    /// associated const's (the Reference, "Destructors", "Temporary lifetime extension": "The
    /// temporary scopes for expressions in `const` and `static` items and in `const` blocks are
    /// extended to the end of the program"; rustc region.rs `resolve_body`). Its extending
    /// borrows' temporaries are `'static` (lib.rs `STATIC_EXTENDED`). Asked because such an item's
    /// head is a fn of no inputs (blaze-ladder heads.rs), so the head alone cannot tell it from
    /// `fn f() -> &'static S`, whose `&mk()` is E0515. `false`: a fn's body (every fixture's
    /// owner); whoever lowers item bodies answers it from the owner's kind.
    fn constant_initializer(&self) -> bool;
    /// Whether the regions a fn-pointer type's binder binds ([`Region::Late`]) are read as
    /// bound: the body's own an existential origin each, a call
    /// through a fn-pointer parameter instantiating them afresh. `false` is the control of
    /// lane B15 (rule 23, front2 `FactsPlant::FnBindersFree`): every one read as FREE, a
    /// placeholder of the body's like a named lifetime, taken at a call from the parameter's
    /// own position, as a reading that knew no binder would. Every implementor but that
    /// control answers `true`.
    fn fn_binders(&self) -> bool;
    /// Whether the caller checks each closure's BODY on its own (its captures as inputs of
    /// their modes). The lowering makes a closure expression the borrows and moves of its
    /// captures and does not descend into its body; while nothing checks that body, a body
    /// holding a closure is refused (`Form::Closure { why: ClosureRefused::BodiesUnchecked }`:
    /// not checked, never accepted), which is what `false` says.
    fn closure_bodies_checked(&self) -> bool;
    /// The requirements closure `closure`'s own check put on the flow that makes it
    /// ([`Requirement`]: relations among the closure value's regions its body needs; closure.rs
    /// [`requirement`]): each is emitted as a constraint at the closure expression, so one the
    /// owner cannot prove is the owner's finding at the closure's range. The caller checks a
    /// closure's flow BEFORE the flow that holds its expression and answers with what it found;
    /// empty: nothing required (or the closure not checked yet: then its outlives results must
    /// still be refused, never dropped). An async block's requirements are asked the same way,
    /// by the block's expression (coroutine.rs `LoweredAsync::externals`; `closure_value` makes
    /// both values and emits both).
    fn closure_requirements(&self, closure: ExprId) -> &[Requirement];
    /// Whether the caller checks each async block's BODY on its own (`lower_async`). The
    /// lowering makes an async block expression the borrows and moves of its captures (as a
    /// closure's) and does not descend into its body; while nothing checks that body, a body
    /// holding an async block is refused (`Form::AsyncBlock`), which is what `false` says.
    fn async_bodies_checked(&self) -> bool;
    /// Whether the caller checks each inline `const { .. }` block's BODY as a flow of its own
    /// (`lower_const_block`). The owner's flow takes the block's value as a constant and does
    /// not descend into it (the Reference, "Const blocks": the block is an anonymous constant,
    /// so it names none of the owner's locals and its value borrows nothing of the owner's);
    /// while nothing checks that body, a body holding one is refused
    /// (`Form::ConstBlockBodyUnchecked`: not checked, never accepted), which is what `false`
    /// says. The default is that refusing answer: only a caller that checks those bodies says
    /// `true` (front2 borrows_nested.rs `NestedFacts`).
    fn const_block_bodies_checked(&self) -> bool {
        false
    }
    /// Whether `ty` (a type of the body's record, `Checked::types`) implements `Future`. An
    /// `.await`'s operand must: the future it holds is then the operand itself (the library's
    /// `impl<F: Future> IntoFuture for F`, core/src/future/into_future.rs). `None`: not known,
    /// and such an `.await` is refused (`Form::AwaitOperand`). A future of this body
    /// (`PNode::Future`) or a coroutine (`PNode::Coroutine`) is not asked.
    fn is_future(&self, ty: PTy) -> Option<bool>;
    /// The generic shape of callee `item`'s head ([`read_shape`]): where its generic
    /// parameters stand among its positions. With [`Facts::sig`], a call whose type arguments
    /// carry origins is related by the instantiated signature (generic_call.rs); `None`: such
    /// a call keeps the one origin of `unify_call`.
    fn shape(&self, item: ItemKey) -> Option<Shape<'_>>;
    /// Whether trait `trait_`, the principal of a trait object of the body's record, declares
    /// a lifetime parameter. `Some(false)` lets an unsized coercion to that object relate the
    /// source's positions into the object lifetime one way (`Lower::unsize_to_object`);
    /// `None` (not known) or `Some(true)` keeps the coarse relation, every position equal.
    /// Whoever answers files the read of the trait's text in the body's read list (rule 21).
    fn object_trait_lifetimes(&self, trait_: ItemKey) -> Option<bool>;
    /// The type-outlives bounds callee `item` declares (`T: 'a`; generic_call.rs
    /// [`CallBounds`]). With [`Facts::sig`] and [`Facts::shape`], a call whose type arguments
    /// carry origins, or whose head writes lifetimes, is related by the instantiated
    /// signature. `None`: not known, and such a call keeps `unify_call`'s one origin, or is
    /// refused `Form::CallWritesLifetimes` when the head writes lifetimes.
    fn call_bounds(&self, item: ItemKey) -> Option<CallBounds<'_>>;
    /// How many lifetime parameters trait `trait_` declares: the own slots of a clause's trait
    /// reference and of a trait object's principal, as the one region counter counts them
    /// (blaze-typeck regions.rs `Arity::trait_lifetimes`). Read by the one call rule
    /// (one_call.rs) only. `None`: not known, and a call whose types hold the trait is refused
    /// by the one rule with the count named (`Refused::Count`), never counted as 0.
    fn trait_lifetimes(&self, trait_: ItemKey) -> Option<u32>;
    /// For `<_ as trait_>::name`: the trait's lifetime arguments plus a GAT's own lifetimes
    /// (`Arity::alias_lifetimes`). As [`Facts::trait_lifetimes`].
    fn alias_lifetimes(&self, trait_: ItemKey, name: Name) -> Option<u32>;
    /// Whether EVERY proof of trait `trait_` relates no region, whatever its instance: no impl
    /// may be written for it, and its builtin rule reads no lifetime (`Sized` and its kin,
    /// `Destruct`; front2 borrows.rs `BorrowLangs::relates_nothing` quotes core). Read by the
    /// one call rule only (one_call.rs `CallSel`, blaze-borrow relate.rs `tie_of`): such a
    /// clause asks no selection. `false`, the provided answer: not known, and the clause is
    /// tied through what selected it, or refused by name (stricter, never looser). Whoever
    /// answers `true` files the read of the trait (rule 21; a lang item of the toolchain).
    fn trait_relates_nothing(&self, trait_: ItemKey) -> bool {
        let _ = trait_;
        false
    }
    /// Whether `trait_` is an auto trait (`Send`, `Sync`, `Unpin`, `Freeze`, etc.).
    fn is_auto_trait(&self, trait_: ItemKey) -> bool {
        let _ = trait_;
        false
    }
    /// Whether `trait_` is one of the callable traits (`Fn`, `FnMut`, `FnOnce`: lang items `fn`,
    /// `fn_mut`, `fn_once`). Used by `call_through_value` to locate a generic parameter's or
    /// trait object's callable signature in the owner's clause or signature columns.
    fn is_fn_trait(&self, trait_: ItemKey) -> bool {
        let _ = trait_;
        false
    }
    /// Whether `adt` is the `core::pin::Pin` lang item, whose pointer can wrap a future.
    fn is_pin_adt(&self, _adt: ItemKey) -> bool {
        false
    }
    /// Whether `trait_` is `core::future::Future`.
    fn is_future_trait(&self, trait_: ItemKey) -> bool {
        let _ = trait_;
        false
    }
    /// Whether `trait_` is the compiler's `TryAsDynCompatible` lang trait (`lang("try_as_dyn")`).
    fn is_try_as_dyn_trait(&self, _trait_: ItemKey) -> bool {
        false
    }
    /// Whether `trait_` is `core::future::IntoFuture`.
    fn is_into_future_trait(&self, trait_: ItemKey) -> bool {
        let _ = trait_;
        false
    }
    /// The `AssocTyDef::item` key of associated type `trait_::name` (whose head record holds its
    /// item bounds such as `type Searcher<'a>: Searcher<'a>` or `type Structural: UniqueSet`).
    fn assoc_item(&self, trait_: ItemKey, name: Name) -> Option<ItemKey> {
        let _ = (trait_, name);
        None
    }
    /// If the body owner is a method of a trait impl `impl<..> Trait for SelfTy` (where `SelfTy`
    /// is an `Adt`, `Ref`, or `Tuple`), returns the [`OwnerTraitImpl`] for `trait_` (either `Trait`
    /// itself or a supertrait of `Trait` with a unique impl for `SelfTy`) so `blaze-borrow` can
    /// normalize projections on the enclosing impl's own `Self` (e.g. `Cycle<I>::Item`,
    /// `Zip<A, B>::Item`, `(&T0, &T1)::Item`, `Cloned<I>::Item`) even when the call site has no
    /// explicit selection row.
    fn owner_trait_impl(&self, trait_: ItemKey) -> Option<OwnerTraitImpl> {
        let _ = trait_;
        None
    }
    /// The unique `Deref` impl for ADT `adt`, when known (`answer_impls(Deref, Adt(adt))` has
    /// exactly one impl). Used by overloaded deref lowering to map `Deref::Target` positions
    /// precisely from `Self` without unifying unrelated generic parameters (e.g. `Vec<T, A>`'s
    /// allocator lifetime).
    fn deref_impl(&self, adt: ItemKey) -> Option<ItemKey> {
        let _ = adt;
        None
    }
    /// Whether `<T as trait_>::name` is a compiler-builtin zero-slot associated type
    /// (`DiscriminantKind::Discriminant`, `Pointee::Metadata`).
    fn is_zero_slot_builtin_assoc(&self, trait_: ItemKey, name: Name) -> bool {
        let _ = (trait_, name);
        false
    }
    /// If `opaque` is an RPITIT opaque of a trait fn, returns its [`RpititOpaque`] metadata so
    /// `blaze-borrow` can normalize concrete RPITIT calls through the selected impl's method.
    fn rpitit_opaque(&self, opaque: ItemKey) -> Option<RpititOpaque> {
        let _ = opaque;
        None
    }
    /// The impl method key overriding `fn_name` in trait impl `imp`, if overridden.
    fn impl_fn(&self, imp: ItemKey, fn_name: Name) -> Option<ItemKey> {
        let _ = (imp, fn_name);
        None
    }
    /// Declared or inferred partial-borrow field view (`&self.{a, mut b}`, `&T.{a, mut b}`,
    /// `&self.{.. - b}`, or private-method inferred view) for parameter `param` of `callee`.
    fn callee_param_view(&self, callee: ItemKey, param: u16) -> Option<crate::FieldView> {
        let _ = (callee, param);
        None
    }
    /// The trait bounds with lifetime arguments of fn `item` ([`Ties`]): a callee's tie its
    /// trait lifetimes to what the call's arguments answer them with, the body's own say what
    /// its type parameters answer them with (trait_ties.rs). Whoever answers files the read of
    /// the fn's text and each trait's header in the body's read list (rule 21). `None`: not
    /// known, and a callee's trait lifetimes are fresh per call as before piece RB8.
    fn ties(&self, item: ItemKey) -> Option<Ties<'_>>;
    /// The index of field `name` of `variant`.
    fn field(&self, adt: ItemKey, variant: u32, name: Name) -> Option<u32>;
    /// The type parameter field `field` of `variant` is declared as, when its declared type is
    /// a bare one (`Some(T)`'s field is `T`): its index among the ADT's type arguments. `None`:
    /// not known or another type, and a constructor call filling it keeps `unify_call`'s one
    /// origin.
    fn field_param(&self, adt: ItemKey, variant: u32, field: u32) -> Option<u32>;
    /// How field `field` of `variant`'s DECLARED type begins ([`FieldLead`]): what a pattern
    /// that peels references under that field (`Some(Cmd::Hello { who })` against
    /// `Option<&Cmd>`, a field declared `&'a E` matched by `E::V(x)`) peels. `None`: not known,
    /// and only a field [`Facts::field_param`] names is taken; a peeling pattern under any
    /// other field is refused (`Form::PeelUnderAdtField`). Whoever answers files the read of
    /// the ADT's field types in the body's read list (rule 21).
    fn field_lead(&self, adt: ItemKey, variant: u32, field: u32) -> Option<FieldLead>;
    /// Where each origin position of field `field` of `variant`'s DECLARED type stands among
    /// the ADT's own ([`FieldRegion`], in the field type's position order). With it, a field
    /// of an ADT place is a place of exactly those positions (`Lower::field_slot`), and a
    /// struct literal relates each field's value into its own positions only, as a tuple's
    /// element goes into its own; without it (`None`), a field stands for all of the ADT's
    /// positions, and a literal goes through `unify_call`'s one origin, which ties distinct
    /// lifetime parameters together (`Buffered<'f, 'a>`'s `held: Bytes<'a>` took `'f`).
    /// Whoever answers files the read of the ADT's field types in the body's read list
    /// (rule 21), and gives no row for a field whose declared type holds a projection, an
    /// opaque type or an alias (its positions after normalizing are not the declared ones).
    fn field_regions(&self, adt: ItemKey, variant: u32, field: u32) -> Option<&[FieldRegion]>;
    /// For each type argument of `adt` (the record's argument list, as
    /// [`Facts::field_param`] counts it), whether its `Copy` impl needs that argument to be
    /// `Copy`: `[false]` for `impl<T: ?Sized> Copy for NonNull<T>`, every `true` for a derived
    /// `Copy` (the derive bounds every type parameter by `Copy`). `None`: not read, and every
    /// argument must be `Copy` (the derive's rule, [`AdtFacts::copy`]). Only an impl whose
    /// bounds are nothing but `Copy` on parameters (or none) may be answered: a bound the
    /// lowering does not check (`T: Tr`) gives `None`. Whoever answers files the read of the
    /// impl's header in the body's read list (rule 21).
    fn copy_args(&self, adt: ItemKey) -> Option<&[bool]>;
    /// Whether the instantiated type `ty` (in the body's own `PTys` table) implements `Copy`,
    /// consulted when an ADT's `Copy` impl has clauses beyond simple per-argument `T: Copy`
    /// bounds (`Facts::copy_args(k)` returned `None`, e.g. `impl<T: ?Sized, I: Invariants<Aliasing = Shared>> Copy for Ptr<'_, T, I>`
    /// or `impl<'a, T: 'a> Copy for OutlivesToken<'a, T>`).
    /// `Some(InstCopy::Yes)` proves `ty: Copy`; `Some(InstCopy::No)` proves `ty: !Copy`;
    /// `Some(InstCopy::IfOutlives(obs))` proves `ty: Copy` iff every outlives obligation in `obs`
    /// holds on the place's live origins; `Some(InstCopy::Unknown)` reports an incomplete or
    /// budget-exhausted proof and refuses the body instead of falling back to derive-style checks;
    /// `None` falls back to checking every generic argument.
    fn inst_is_copy(&self, _ty: PTy) -> Option<InstCopy<'_>> {
        None
    }
    /// For each generic argument of `adt` (the record's argument list, as
    /// [`Facts::copy_args`] counts it), whether `adt`'s drop glue drops a value of that
    /// argument: `[false]` for `slice::Iter<'a, T>` (holds `NonNull<T>`, `*const T`,
    /// `PhantomData<&'a T>`), `[true]` for `Option<T>`. Read only when
    /// [`AdtFacts::needs_drop`] is `false`. `None`: not read; every argument is taken as
    /// dropped and the step noted (`Form::DropFactUnread`, `Lowered::coarse`). A row of
    /// another length than the type's arguments is refused (`Form::DropFactUnaligned`).
    fn drop_args(&self, _adt: ItemKey) -> Option<&[bool]> {
        None
    }
    /// Whether the instantiated type `ty` (in the body's own `PTys` table) actually needs drop,
    /// overriding an ADT's uninstantiated structural `needs_drop: true` (e.g. `Flatten<I>` or
    /// `Split<'a, P>` whose generic `PNode::Alias` field resolves to a non-dropping type at this
    /// concrete instantiation). Only consulted when `f.needs_drop && !f.drop_impl`.
    /// `None`: not known; taken as `true` and the step noted (`Form::DropFactUnread`,
    /// `Lowered::coarse`).
    fn inst_needs_drop(&self, _ty: PTy) -> Option<bool> {
        None
    }
    /// For each generic argument of `adt`, whether dropping `adt` may directly inspect arbitrary
    /// lifetimes inside that argument via a non-`#[may_dangle]` `Drop` impl (RFC 1327):
    /// `[true]` for `BufWriter<W>` (and `struct Outer<W>(BufWriter<W>)`), `[false, true]` for
    /// `Arc<T, A>` / `Vec<T, A>` / `Box<T, A>` (`#[may_dangle] T`), `[false, false]` for
    /// `Map<S, F>` (holds `Arc<F>`). `None`: not read; every dropped argument is taken as
    /// strict (but a `Box`'s `#[may_dangle] T`) and the step noted (`Form::DropFactUnread`,
    /// `Lowered::coarse`): taking it as glue could accept an invalid drop. A row of another
    /// length than the type's arguments is refused (`Form::DropFactUnaligned`).
    fn drop_strict(&self, _adt: ItemKey) -> Option<&[bool]> {
        None
    }
    /// For each declared lifetime parameter `0..lifetimes` of `adt`, whether dropping `adt` may
    /// observe that lifetime (via a `Drop` impl, a dropping field whose drop observes it, a
    /// strict `Drop` arg, or a trait object/opaque/alias in a dropping field). `None` for an ADT
    /// with a `Drop` impl: every lifetime observed, RFC 1327's rule for a lifetime that is not
    /// `#[may_dangle]` (the answerer does not read `#[may_dangle]` on lifetimes yet). `None` for
    /// structural drop glue: not read; every lifetime taken as observed and the step noted
    /// (`Form::DropFactUnread`, `Lowered::coarse`). A row of another length than the ADT's
    /// lifetimes is refused (`Form::DropFactUnaligned`).
    fn drop_lifetimes(&self, _adt: ItemKey) -> Option<&[bool]> {
        None
    }
    /// The number of fields of `variant`.
    fn field_count(&self, adt: ItemKey, variant: u32) -> Option<u32>;
    /// Whether the body's generic parameter `index` is bounded by `Copy`.
    fn param_copy(&self, index: u32) -> bool;
    /// Whether a projection `PNode::Alias` in this body is bounded by `Copy` (via its
    /// associated type item's bounds or the body owner's `where` clauses).
    fn alias_copy(&self, _alias: PTy) -> bool {
        false
    }
}

/// One extra outlives obligation required by an instantiated ADT's `Copy` impl beyond what the
/// ADT's own well-formedness guarantees (e.g. `impl<'a, T: 'a> Copy for OutlivesToken<'a, T>` or
/// `impl<'a, T: Marker<'a>> Copy for Marked<'a, T>`).
/// A lifetime index of `u32::MAX` denotes `'static`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CopyOutlives {
    /// ADT lifetime slot `long` must outlive ADT lifetime slot `short`.
    Region { long: u32, short: u32 },
    /// ADT lifetime slot `long` inside a `fn(...)` pointer must outlive ADT lifetime slot `short`
    /// unless `long` is a higher-ranked late-bound `fn`-pointer origin (`is_fn_ptr_late_origin`).
    FnPtrRegion { long: u32, short: u32 },
    /// Every origin and type parameter inside ADT type argument `arg` must outlive ADT lifetime
    /// slot `region`.
    Arg { arg: u32, region: u32 },
    /// ADT lifetime slot `slot` must equal the enclosing owner's region `owner_region` (`u32::MAX`
    /// for `'static`, else `Region::Param(owner_region)`).
    SlotEqOwner { slot: u32, owner_region: u32 },
    /// Enclosing owner type parameter `param` must outlive ADT lifetime slot `region` (`u32::MAX`
    /// for `'static`).
    Param { param: u32, region: u32 },
}

/// Instantiated `Copy` answer for [`Facts::inst_is_copy`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InstCopy<'a> {
    /// Proved `Copy` unconditionally for this instantiation.
    Yes,
    /// Proved not `Copy` for this instantiation.
    No,
    /// All non-outlives clauses hold; `Copy` holds iff every obligation holds on the place's live
    /// origins and the body's known outlives bounds.
    IfOutlives(&'a [CopyOutlives]),
    /// Conditional `Copy` evaluation hit an incomplete fact or solver bound; lowering refuses the
    /// body with `Form::Bound` rather than falling back to derive-style argument checking.
    Unknown,
}

/// One fn's signature regions as the lowering takes them: the column laid over
/// `FnPtr(inputs.., output)` (its root has no slot of its own; child `k` is input `k`, the
/// last child the output), the lifetime parameters and their declared outlives clauses, and
/// an async fn's written output.
#[derive(Clone, Copy, Debug)]
pub struct SigLife<'s> {
    regions: SigRegions<'s>,
}

impl<'s> SigLife<'s> {
    /// The view of `regions`.
    pub fn new(regions: SigRegions<'s>) -> SigLife<'s> {
        SigLife { regions }
    }

    /// The head record's regions this view reads.
    pub fn regions(&self) -> SigRegions<'s> {
        self.regions
    }

    /// Whether the column is laid as a signature's: a root with no slot of its own and at
    /// least the output as a child. A column that is not is malformed, never read.
    pub fn well_formed(&self) -> bool {
        self.regions.col.own().is_empty() && self.regions.col.children() >= 1
    }

    /// How many inputs the column lays.
    pub fn inputs(&self) -> u32 {
        self.regions.col.children().saturating_sub(1)
    }

    /// Input `k`'s slots, in its type's pre-order; `None` past the inputs.
    pub fn input(&self, k: u32) -> Option<&'s [Region]> {
        if k < self.inputs() { self.regions.col.child(k) } else { None }
    }

    /// The output's slots, in its type's pre-order.
    pub fn output(&self) -> Option<&'s [Region]> {
        self.regions.col.child(self.regions.col.children().checked_sub(1)?)
    }

    /// Every slot of the column: the inputs' in order, then the output's.
    pub fn slots(&self) -> &'s [Region] {
        self.regions.col.as_slice()
    }

    /// Whether lifetime parameter `i` is late-bound; an index the head does not declare is
    /// not one, and the lowering refuses a slot naming it (a malformed column).
    pub fn is_late(&self, i: u32) -> Option<bool> {
        if i < self.regions.params.count() { self.regions.params.is_late(i).ok() } else { None }
    }

    /// The declared outlives clauses among the fn's lifetimes and `'static`, as `(longer,
    /// shorter)`: `'a: 'b` is `(Param(a), Param(b))`.
    pub fn bounds(&self) -> &'s [(Region, Region)] {
        self.regions.params.outlives()
    }

    /// The fn's lifetime parameters (count, late-bound, outlives).
    pub fn params(&self) -> ParamsView<'s> {
        self.regions.params
    }

    /// The regions of the fn's BODY's value ([`BodyOut`]).
    pub fn body(&self) -> BodyOut<'s> {
        match self.regions.written_output {
            Some(c) => BodyOut::Async(c.as_slice()),
            None => BodyOut::Output,
        }
    }

    /// The slots of the call's value `v` ([`CallValue`]), in its type's pre-order.
    pub fn value(&self, v: CallValue<'s>) -> Option<&'s [Region]> {
        match v {
            CallValue::Returned => self.output(),
            CallValue::Awaited { slots, .. } => Some(slots),
        }
    }
}

/// Which value of a call its destination holds. The Reference, "Await expressions": the
/// value of `f(x).await` is what the future's `poll` returns in `Ready`, its
/// `Future::Output`; "Async functions": for `async fn f(x: &u8) -> T` that is `T` as
/// written (RFC 2394), instantiated at the call. So the regions of an awaited `async fn`'s
/// value are the written return type's column (`SigRegions::written_output`) instantiated
/// as the call instantiates the inputs, never every region the future captured
/// (coroutine.rs `await_done`).
#[derive(Clone, Copy)]
pub enum CallValue<'s> {
    /// The call's own value: the column's output.
    Returned,
    /// What an `.await` of the call yields, `Future::Output`: the type `ty` (in the head
    /// records' table) and its slots in the fn's numbering. An `async fn`'s written return
    /// type's column (`SigRegions::written_output`), or the `Output = T` binding of the
    /// opaque a fn returns (`impl Future<Output = T>`, its clause column's term: await_call.rs
    /// `opaque_output`).
    Awaited { ty: PTy, slots: &'s [Region] },
}

/// The regions of a body's value ([`SigLife::body`]). The Reference, "Async functions":
/// `async fn f(x: &u8) -> T` is "roughly equivalent to" `fn f<'a>(x: &'a u8) -> impl
/// Future<Output = T> + 'a`, the body an `async move` block whose value is the future's
/// `Output`: so the body's value must be a `T` as written, its regions the written return
/// type's column (RFC 2394), exactly as a fn's returned value is checked against its output.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BodyOut<'s> {
    /// A fn's body: its value is the output.
    Output,
    /// An `async fn`'s body: its value is the written return type, these its slots.
    Async(&'s [Region]),
}

/// The [`RegionFacts`] of a lowering given none: every item's regions unread, `NoHead`. A
/// call of a head whose regions are unread is refused by name (`Form::RegionsUnread`), never
/// related by a guess; what `Facts::regions` answers when its implementer gives nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoRegions;

impl NoRegions {
    fn unread(item: ItemKey) -> RegionsUnread {
        RegionsUnread { item, why: UnreadWhy::NoHead }
    }
}

impl RegionFacts for NoRegions {
    fn sig(&self, item: ItemKey) -> Result<SigRegions<'_>, RegionsUnread> {
        Err(NoRegions::unread(item))
    }
    fn clauses(&self, item: ItemKey) -> Result<&[ClauseView<'_>], RegionsUnread> {
        Err(NoRegions::unread(item))
    }
    fn outlives(&self, item: ItemKey) -> Result<&[Outlives], RegionsUnread> {
        Err(NoRegions::unread(item))
    }
    fn field(&self, adt: ItemKey, _: u32, _: u32) -> Result<ColView<'_>, RegionsUnread> {
        Err(NoRegions::unread(adt))
    }
    fn impl_header(
        &self,
        impl_: ItemKey,
    ) -> Result<(ColView<'_>, Option<ColView<'_>>), RegionsUnread> {
        Err(NoRegions::unread(impl_))
    }
    fn opaque_captures(&self, opaque: ItemKey) -> Result<u32, RegionsUnread> {
        Err(NoRegions::unread(opaque))
    }
    fn lifetime_params(&self, item: ItemKey) -> Result<ParamsView<'_>, RegionsUnread> {
        Err(NoRegions::unread(item))
    }
    fn impl_assoc(&self, impl_: ItemKey, _: crate::Name) -> Result<ColView<'_>, RegionsUnread> {
        Err(NoRegions::unread(impl_))
    }
}

/// A variance (the Reference, "Subtyping and Variance"): how a relation between two values of
/// one type relates each of their region slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Variance {
    /// Covariant: `F<Sub>` is a subtype of `F<Super>`.
    Co,
    /// Contravariant: `F<Super>` is a subtype of `F<Sub>`.
    Contra,
    /// Invariant: no subtyping, both ways.
    In,
}

impl Variance {
    /// The variance of a slot whose parent is at `self` and which is at `inner` within its
    /// parent: the product (covariant then `v` is `v`; contravariant twice is covariant;
    /// anything then invariant is invariant).
    pub const fn then(self, inner: Variance) -> Variance {
        match (self, inner) {
            (Variance::In, _) | (_, Variance::In) => Variance::In,
            (Variance::Co, v) => v,
            (Variance::Contra, Variance::Co) => Variance::Contra,
            (Variance::Contra, Variance::Contra) => Variance::Co,
        }
    }
}

/// One trait bound with lifetime arguments of a fn: the bounded generic parameter `param` (a
/// trait method's `Self` is 0), the trait, and its lifetime arguments `Ties::regions[lo..hi]`
/// in the trait's parameter order, as regions of the fn's own numbering (D148: its clause's
/// column's own slots, `RegionFacts::clauses`). `read` false: the bound is known (the head's
/// clauses hold it) but its column is not (the head's regions were not read, or the column
/// holds another count than the trait declares).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Tie {
    pub param: u32,
    pub trait_: ItemKey,
    pub lo: u32,
    pub hi: u32,
    pub read: bool,
}

/// A fn's [`Tie`] rows, borrowed from whoever holds them ([`Facts::ties`]).
#[derive(Clone, Copy, Debug)]
pub struct Ties<'s> {
    pub rows: &'s [Tie],
    pub regions: &'s [Region],
}

/// Why a callee's trait lifetime could not be tied to the caller's (legacy refusal payload).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum TieMiss {
    /// The callee's own row was not read (a bound whose arguments the reader did not parse).
    CalleeUnread,
    /// The call's argument for the bounded parameter is neither a caller type parameter nor
    /// a concrete type whose impl the record gives (e.g. a projection).
    Concrete,
    /// The call's argument for the bounded parameter is concrete, and the record holds no
    /// unique impl of the bound's trait for it (`Checked::selected`).
    NoImpl,
    /// The selected impl's header was not read (an unsupported self type, trait reference, or
    /// where clause).
    ImplUnread,
    /// The selected impl's trait reference has a different lifetime count than the callee's tie.
    ImplCount,
    /// The selected impl's self type does not line up with the call's argument's positions.
    ImplUnaligned,
    /// The selected impl has a where clause not handled by the legacy tie path.
    ImplWhere,
    /// The body's own rows are not known (`Facts::ties` of the body gave `None`).
    OwnUnknown,
    /// The body writes no bound for that parameter and trait in its own text.
    NoOwnBound,
    /// The body's own row is not read, or two of its rows name that parameter and trait.
    OwnUnread,
    /// The two rows have different numbers of lifetime arguments.
    Count,
}

/// The placeholder origin standing for "what the body's type parameter `param` outlives".
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ParamOrigin {
    pub origin: Origin,
    pub param: u32,
    /// Every bound that could make `param` outlive more was read: an `UnprovenOutlives` from
    /// `origin` is an error (E0310). `false`: it is a refusal by name, not an error.
    pub certain: bool,
}

/// One node of a head's OUTPUT type, in [`read_shape`]'s walk order (pre-order, children left
/// to right): what the destination's type must hold at the same place for the projections of
/// the output to be found in it (`Lower::proj_counts`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Skel {
    /// A reference: one child, the referent.
    Ref,
    /// A raw pointer, slice, array or pattern type: one child.
    Under,
    /// A tuple of this many elements.
    Tuple(u32),
    /// A structural record of this schema and field count.
    Record(crate::RecordSchema, u32),
    /// A structural union of this many members.
    Union(u32),
    /// A fn pointer of this many inputs and output (its list's length): they are the children.
    FnPtr(u32),
    /// The ADT `k`: its type arguments are the children.
    Adt(ItemKey),
    /// A type parameter (its argument's subtree), a trait object, a scalar: no child walked.
    Skip,
    /// A projection or an opaque type ([`Mark::Proj`], the same order): its subtree is what
    /// the type check normalized it to at the call (an opaque type: itself, one position).
    Proj,
}

/// One origin position of a head's written type, in the lowering's order (a reference, then
/// its referent; an ADT's lifetime, then its arguments left to right; a tuple's elements left
/// to right), or a generic parameter, which stands for all of its argument's positions there.
///
/// The marks consume the head's region column (D148: [`SigLife::regions`], laid by the head
/// lowering in `crate::regions` pre-order) slot for slot: each node's own slots are
/// counted by the ONE counter, `region_arity`, through the same [`Arity`] facts the column was
/// laid by, so a mark and its regions cannot disagree by construction; where they do (a fact
/// answered differently), the call is refused [`Misfit::RegionCount`], never lined up.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mark {
    /// The next region of the signature's lifetime part ([`SigLife::regions`]).
    Own,
    /// The head's generic parameter `i` (`PNode::Param(i)`): the call's `i`th type argument.
    Param(u32),
    /// A projection `<A0 as Tr<'r.., A1..>>::Name<'g..>` (`opaque` `None`) or an opaque type
    /// `impl Trait` (`opaque` its key): the next `regions` regions of the lifetime part are its
    /// own (the trait reference's and a generic associated type's lifetime arguments, an
    /// opaque's captured lifetimes) and then those written inside its arguments, all given by
    /// the column. `Shape::joins[lo..hi]` are the head's parameters its arguments name. By
    /// E0207 (and, for an opaque, by what it captures) every lifetime of the type it stands
    /// for at a call is `'static` or one of these inputs (the module doc, "PROJECTIONS",
    /// "OPEN PROJECTIONS"); a projection stands for the destination's positions where the
    /// type check normalized it, an opaque for its one position.
    Proj { lo: u32, hi: u32, regions: u32, opaque: Option<ItemKey> },
    /// A trait object `dyn Tr<..> + 'r`: its one position (the next region, the object
    /// bound), then `regions - 1` regions written inside its bounds' arguments and the head's
    /// parameters `Shape::joins[lo..hi]` named there. The caller's type holds one position for
    /// the object (lib.rs `npos`), so each inner region and each joined argument's position is
    /// that position at a call, both ways: a superset of the exact relation, never a missed one.
    Object { lo: u32, hi: u32, regions: u32 },
}

/// A head's generic shape: per input then the output, its [`Mark`]s.
#[derive(Clone, Copy, Debug)]
pub struct Shape<'s> {
    pub marks: &'s [Mark],
    /// Per input, where its marks end in `marks`; the output's are the rest.
    pub ends: &'s [u32],
    /// The parameters each projection mark names, sorted and once each per mark.
    pub joins: &'s [u32],
    /// The output's nodes ([`Skel`]): empty when the output holds no projection.
    pub skel: &'s [Skel],
}

/// The owned form [`read_shape`] fills.
pub struct ShapeBuf<A: Allocator + Copy> {
    pub marks: Vec<Mark, A>,
    pub ends: Vec<u32, A>,
    pub joins: Vec<u32, A>,
    pub skel: Vec<Skel, A>,
}

impl<A: Allocator + Copy> ShapeBuf<A> {
    pub fn new_in(alloc: A) -> ShapeBuf<A> {
        ShapeBuf {
            marks: Vec::new_in(alloc),
            ends: Vec::new_in(alloc),
            joins: Vec::new_in(alloc),
            skel: Vec::new_in(alloc),
        }
    }

    pub fn shape(&self) -> Shape<'_> {
        Shape { marks: &self.marks, ends: &self.ends, joins: &self.joins, skel: &self.skel }
    }
}

/// The type on the left of a resolved type-outlives predicate.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum OutlivesType {
    /// The generic argument at this index.
    Param(u32),
    /// The associated type of the resolved `Future` lang item.
    FutureOutput(u32),
    /// A projection whose outlives components have not been resolved.
    UnreadProjection(u32),
}

impl OutlivesType {
    pub fn param(self) -> u32 {
        match self {
            Self::Param(p) | Self::FutureOutput(p) | Self::UnreadProjection(p) => p,
        }
    }
}

/// A callee's declared type-outlives bounds, borrowed from whoever holds them
/// ([`Facts::call_bounds`]).
#[derive(Clone, Copy, Debug)]
pub struct CallBounds<'s> {
    /// Each type and the region its value must outlive.
    pub outlives: &'s [(OutlivesType, Region)],
    /// The parameters `Param(0..unread_below)` may be under a type-outlives bound the reader
    /// did not resolve (the container's region facts are not read: its parameters; a declared
    /// subject that is no parameter, its `Future::Output` or a projection over one: then
    /// `u32::MAX`): a call whose argument for one of them carries a lifetime is refused.
    pub unread_below: u32,
    /// The parameters with a trait bound, sorted: what it implies on their lifetimes is not
    /// read (`trait Tr: 'static`), so the body's own failures on them are refusals
    /// (param_outlives.rs).
    pub trait_bounded: &'s [u32],
}

/// Why [`read_shape`] gave a head no generic shape, by the input or output it met it in (`part`:
/// the input's index; the output's is the number of inputs). A call of such a head that writes
/// lifetimes is refused `CallWritesLifetimes { lacks: Shape }`; the caller words it with this
/// (rule 19).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShapeRefusal {
    /// A type of the table could not be read.
    Unknown { part: u32 },
    /// A walk limit was reached, or `index` exceeded the shape table width.
    Bound { part: u32, index: Option<usize> },
    /// An ADT whose head's lifetime count is not known.
    AdtUnknown { part: u32, adt: ItemKey },
    /// An opaque type's captured lifetimes, or a projection's trait and own lifetime
    /// arguments, are not counted by the facts given ([`Arity`] answered `NotKnown`: the
    /// opaque's or the trait's head holds no regions). Before D148 a projection was refused
    /// `OpenProjection` (its trait's text not read, a generic associated type, a self type
    /// that is no bare parameter) and an opaque `Opaque` (its captures not read): the column
    /// now gives those regions, and only a count the facts do not have is refused.
    CountUnknown { part: u32, what: Unknown },
    /// A closure, async block or coroutine type in a head.
    Unnameable { part: u32 },
    /// The head's regions were read but its type-checker head (its inputs and output) was not
    /// filed, so no shape could be read (blaze-ladder front2/borrows.rs files it, rule 19).
    NoHead,
}

/// Why a call of a head that writes lifetimes was not lined up with its instantiated signature
/// (`call_by_generic_signature` related nothing), the detail of
/// `CallLacks::Unaligned` (rule 19). `part`: the operand's index; the destination's is the
/// number of operands.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Misfit {
    /// The instantiation was not tried at this call.
    NotTried,
    /// The head's shape has `shape` inputs, its lifetime part `sig`, and the call `call`
    /// operands.
    Inputs { shape: u32, sig: u32, call: u32 },
    /// The shape's marks or the lifetime part's regions for `part` are out of order: a
    /// malformed row.
    Malformed { part: u32 },
    /// The lifetime part has another number of regions for `part` than the shape has written
    /// lifetime positions there.
    RegionCount { part: u32 },
    /// A projection in an input (its demand is the impl's to say: impl_call.rs), or two in one
    /// part, or one that holds regions of its own (its trait's lifetime arguments), or an
    /// opaque type in an input. `why`: which (rule 19).
    InputProjection { part: u32, why: InputProjectionWhy },
    /// The destination's type does not have the head's output's nodes where the output holds
    /// a projection ([`Skel`]): it is not that output instantiated and normalized, or it is a
    /// lowering temporary (`wrap`).
    Skeleton { part: u32 },
    /// The output projection's arguments hold lifetimes that are not positions (a trait
    /// object, a closure's captures), or, where the type check normalized it, a type
    /// parameter of the body. `held`: the second (a normalized type holding a parameter of
    /// the body), else the first.
    ProjectionLoose { part: u32, held: bool },
    /// The operand or destination `part` is no exact place (`exact`), or has `have` positions
    /// where the instantiated parameter has `want`.
    Positions { part: u32, want: u32, have: u32, exact: bool },
}

/// Which condition refused a projection or opaque type in a call's input
/// ([`Misfit::InputProjection`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum InputProjectionWhy {
    /// An opaque type.
    Opaque,
    /// The projection holds regions of its own (its trait's or a GAT's lifetime arguments, or
    /// lifetimes in its arguments): `regions` of them.
    OwnRegions { regions: u32 },
    /// Two or more projections in one part.
    Several,
    /// The type check's selection rows for the call are not one per projection, or this one
    /// was not a global impl.
    NotSelected,
    /// An argument of the projection holds positions, or a type the facts do not know.
    ArgumentHolds,
    /// The normalized input has a region no position denotes (a binder), or holds a type
    /// parameter of the body.
    Unplaced,
}

/// A table read's error at `part`, whatever the table's error type: [`ShapeRefusal::Unknown`].
fn unread<E>(part: u32) -> impl FnOnce(E) -> ShapeRefusal {
    move |_| ShapeRefusal::Unknown { part }
}

/// The regions written under the argument list `args` of a projection, an opaque type or a
/// trait object (their slots of the head's column, counted by the one counter through
/// `arity`), with every head parameter they name pushed to `joins`. `steps` is the walk's
/// shared budget ([`MOST_REGION_STEPS`]).
fn under<'id, A: Allocator + Copy>(
    cx: &BrandedAlloc<'id, A>,
    tys: PTys<'_>,
    args: List,
    arity: &dyn Arity,
    joins: &mut Vec<u32, A>,
    stack: &mut BrandedVec<'id, PTy>,
    steps: &mut u32,
    part: u32,
) -> Result<u32, ShapeRefusal> {
    stack.clear();
    queue_args(cx, tys, args, stack, *steps, part)?;
    let mut n = 0u32;
    while let Some(x) = stack.pop() {
        *steps += 1;
        if *steps > MOST_REGION_STEPS {
            return Err(ShapeRefusal::Bound { part, index: None });
        }
        let node = tys.node(x).map_err(unread(part))?;
        n = n.checked_add(own_slots(x, node, arity, part)?).ok_or(ShapeRefusal::Bound { part, index: None })?;
        match node {
            PNode::Param(i) => joins.push(i),
            PNode::Tuple(l)
            | PNode::Record(_, l)
            | PNode::Union(l)
            | PNode::Adt(_, l)
            | PNode::FnDef(_, l)
            | PNode::FnPtr(l, _)
            | PNode::Opaque(_, l)
            | PNode::Alias { args: l, .. }
            | PNode::Dynamic(l)
            | PNode::ExTrait(_, l) => queue_args(cx, tys, l, stack, *steps, part)?,
            PNode::ExProj { args: l, term, .. } => {
                stack.push(cx, term);
                queue_args(cx, tys, l, stack, *steps, part)?;
            }
            PNode::Ref(_, c)
            | PNode::OutRef(c)
            | PNode::Ptr(_, c)
            | PNode::Slice(c)
            | PNode::Array(c, _)
            | PNode::Pat(c, _) => stack.push(cx, c),
            PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Infer | PNode::Error => {
                return Err(ShapeRefusal::Unnameable { part });
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
            | PNode::Str | PNode::Never | PNode::ConstValue { .. } | PNode::ConstParam(_)
            | PNode::ExAuto(_) | PNode::Foreign(_) => {}
        }
    }
    Ok(n)
}

// Count pending visits before copying a list. Shared wide subtrees can otherwise
// enqueue quadratic work before even the first exhausted step is popped.
fn queue_args<'id, A: Allocator>(
    cx: &BrandedAlloc<'id, A>,
    tys: PTys<'_>,
    args: List,
    stack: &mut BrandedVec<'id, PTy>,
    steps: u32,
    part: u32,
) -> Result<(), ShapeRefusal> {
    let args = tys.list(args).map_err(unread(part))?;
    if args.len() > crate::u32_to_usize(MOST_REGION_STEPS - steps).saturating_sub(stack.len()) {
        return Err(ShapeRefusal::Bound { part, index: None });
    }
    for &arg in args.iter().rev() {
        stack.push(cx, arg);
    }
    Ok(())
}

/// `region_arity` of one node, its `NotKnown` named as the shape's refusal.
fn own_slots(t: PTy, node: PNode, arity: &dyn Arity, part: u32) -> Result<u32, ShapeRefusal> {
    region_arity(t, node, arity).map_err(|n: NotKnown| match n.what {
        Unknown::AdtLifetimes(adt) => ShapeRefusal::AdtUnknown { part, adt },
        what => ShapeRefusal::CountUnknown { part, what },
    })
}

fn shape_index(n: usize, part: u32) -> Result<u32, ShapeRefusal> {
    let Ok(index) = u32::try_from(n) else {
        return Err(ShapeRefusal::Bound { part, index: Some(n) });
    };
    Ok(index)
}

/// Sorts and dedups `joins[lo..]`; its new end.
fn dedup_from<A: Allocator>(joins: &mut Vec<u32, A>, lo: u32, part: u32) -> Result<u32, ShapeRefusal> {
    let lo = crate::u32_to_usize(lo);
    joins.get_mut(lo..).ok_or(ShapeRefusal::Unknown { part })?.sort_unstable();
    joins.dedup_range_by(lo.., |a, b| *a == *b);
    shape_index(joins.len(), part)
}

/// Reads the generic shape of a head whose erased inputs and output are `inputs` and `output`
/// in `tys`, counting each node's own region slots with the one counter (`region_arity`,
/// through `arity`: the same facts the head's region column was laid by, D148), so its marks
/// consume the column slot for slot. Refused: a closure or coroutine node, a count the facts
/// do not know ([`ShapeRefusal::AdtUnknown`], [`ShapeRefusal::CountUnknown`]). The output's
/// nodes go to `out.skel` when it holds a projection or an opaque type.
pub fn read_shape<A: Allocator + Copy>(
    tys: PTys<'_>,
    inputs: &[PTy],
    output: PTy,
    arity: &dyn Arity,
    out: &mut ShapeBuf<A>,
    alloc: A,
) -> Result<(), ShapeRefusal> {
    BrandedAlloc::scope(alloc, |cx| read_shape_in(cx, tys, inputs, output, arity, out))
}

fn read_shape_in<A: Allocator + Copy>(
    cx: &BrandedAlloc<'_, A>,
    tys: PTys<'_>,
    inputs: &[PTy],
    output: PTy,
    arity: &dyn Arity,
    out: &mut ShapeBuf<A>,
) -> Result<(), ShapeRefusal> {
    out.marks.clear();
    out.ends.clear();
    out.joins.clear();
    out.skel.clear();
    let mut projections = false;
    // The work list of [`under`], whose order does not matter (a count and a set).
    let mut scratch = LinearGuard::new(BrandedVec::<PTy>::new(), |v| v.free(cx));
    // A work list in the lowering's order: popped last first, so children go in reversed.
    let mut stack = LinearGuard::new(BrandedVec::<PTy>::new(), |v| v.free(cx));
    // RegionCol::lay charges the signature root and all its children together.
    let mut steps = 1u32;
    // A projection or object can encode many slots in a single mark. Charge
    // those slots too, independently of the budget for visiting type nodes.
    let mut remaining_slots = MOST_REGION_STEPS;
    for (j, &top) in inputs.iter().chain(core::iter::once(&output)).enumerate() {
        let part = shape_index(j, u32::MAX)?;
        let output_part = j == inputs.len();
        stack.clear();
        stack.push(cx, top);
        while let Some(t) = stack.pop() {
            steps += 1;
            if steps > MOST_REGION_STEPS {
                return Err(ShapeRefusal::Bound { part, index: None });
            }
            let node = tys.node(t).map_err(unread(part))?;
            if output_part {
                out.skel.push(match node {
                    PNode::Ref(..) | PNode::OutRef(_) => Skel::Ref,
                    PNode::Ptr(..) | PNode::Slice(_) | PNode::Pat(..) | PNode::Array(..) => {
                        Skel::Under
                    }
                    PNode::Tuple(l) => Skel::Tuple(
                        shape_index(tys.list(l).map_err(unread(part))?.len(), part)?,
                    ),
                    PNode::Record(s, l) => Skel::Record(
                        s,
                        shape_index(tys.list(l).map_err(unread(part))?.len(), part)?,
                    ),
                    PNode::Union(l) => Skel::Union(
                        shape_index(tys.list(l).map_err(unread(part))?.len(), part)?,
                    ),
                    PNode::FnPtr(l, _) => {
                        Skel::FnPtr(shape_index(tys.list(l).map_err(unread(part))?.len(), part)?)
                    }
                    PNode::Adt(k, _) => Skel::Adt(k),
                    PNode::Alias { .. } | PNode::Opaque(..) => Skel::Proj,
                    PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
                    | PNode::Str | PNode::Never | PNode::Param(_) | PNode::ConstValue { .. }
                    | PNode::ConstParam(_) | PNode::Foreign(_) | PNode::Dynamic(_) => Skel::Skip,
                    PNode::FnDef(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_)
                    | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                    | PNode::Infer | PNode::Error => return Err(ShapeRefusal::Unnameable { part }),
                });
            }
            match node {
                PNode::Ref(_, i) | PNode::OutRef(i) => {
                    remaining_slots = remaining_slots.checked_sub(1).ok_or(ShapeRefusal::Bound { part, index: None })?;
                    out.marks.push(Mark::Own);
                    stack.push(cx, i);
                }
                PNode::Ptr(_, i) | PNode::Slice(i) | PNode::Pat(i, _) | PNode::Array(i, _) => {
                    stack.push(cx, i)
                }
                // A fn pointer's positions are its inputs' then its output's (lib.rs `npos`), each
                // the next region of the lifetime part (sig.rs reads a bound one as `Bound`).
                PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) | PNode::FnPtr(l, _) => {
                    queue_args(cx, tys, l, &mut stack, steps, part)?;
                }
                PNode::Adt(_, l) => {
                    let slots = own_slots(t, node, arity, part)?;
                    remaining_slots = remaining_slots.checked_sub(slots).ok_or(ShapeRefusal::Bound { part, index: None })?;
                    for _ in 0..slots {
                        out.marks.push(Mark::Own);
                    }
                    queue_args(cx, tys, l, &mut stack, steps, part)?;
                }
                // The object bound, then what its bounds' arguments write (the column's slots
                // of the node's children: `region_arity` counts `dyn` one, its children theirs).
                PNode::Dynamic(l) => {
                    let lo = shape_index(out.joins.len(), part)?;
                    let written =
                        under(cx, tys, l, arity, &mut out.joins, &mut scratch, &mut steps, part)?;
                    let hi = dedup_from(&mut out.joins, lo, part)?;
                    let regions = written.checked_add(1).ok_or(ShapeRefusal::Bound { part, index: None })?;
                    remaining_slots = remaining_slots.checked_sub(regions).ok_or(ShapeRefusal::Bound { part, index: None })?;
                    out.marks.push(Mark::Object { lo, hi, regions });
                }
                PNode::Param(i) => out.marks.push(Mark::Param(i)),
                PNode::Alias { args, .. } | PNode::Opaque(_, args) => {
                    projections |= output_part;
                    let own = own_slots(t, node, arity, part)?;
                    let lo = shape_index(out.joins.len(), part)?;
                    let written =
                        under(cx, tys, args, arity, &mut out.joins, &mut scratch, &mut steps, part)?;
                    let hi = dedup_from(&mut out.joins, lo, part)?;
                    let regions = own.checked_add(written).ok_or(ShapeRefusal::Bound { part, index: None })?;
                    remaining_slots = remaining_slots.checked_sub(regions).ok_or(ShapeRefusal::Bound { part, index: None })?;
                    let opaque = if let PNode::Opaque(k, _) = node { Some(k) } else { None };
                    out.marks.push(Mark::Proj { lo, hi, regions, opaque });
                }
                // Bare existential predicates have no object slot. A fn item has
                // no body positions for any regions inside its generic arguments.
                PNode::FnDef(..) | PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_)
                | PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. }
                | PNode::Infer | PNode::Error => {
                    return Err(ShapeRefusal::Unnameable { part });
                }
                PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
                | PNode::Str | PNode::Never | PNode::ConstValue { .. }
                | PNode::ConstParam(_) | PNode::Foreign(_) => {}
            }
        }
        if j < inputs.len() {
            out.ends.push(shape_index(out.marks.len(), part)?);
        }
    }
    if !projections {
        out.skel.clear();
    }
    Ok(())
}

/// What a placeholder of a closure's or an async block's flow stands for in the flow that makes
/// it (its OWNER: the fn body, or the closure or async block whose body holds the expression).
/// One table for both (lane B14): an async block's captures are laid as a closure's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum External {
    /// Position `j` of the closure VALUE, counted as the owner lays it (`Lower::npos` of the
    /// closure type: each capture in row order, a capture by reference its reference first,
    /// then the captured variable's type's positions).
    Capture(u32),
    /// `'static`.
    Static,
    /// The environment's own reference (`&'env self` of an `Fn`/`FnMut`, and the reference an
    /// `FnMut` reaches a `&mut` capture through): bound per call, no position of the value.
    Env,
    /// For an async block (coroutine.rs `LoweredAsync::externals`), a position of its output:
    /// the future's type holds no position for it (see [`requirement`]).
    Sig,
    /// Signature position `k` the OWNER binds (`SigSlot::Owner`): position `k` of the
    /// closure value after its captures' (`Lower::npos` of the closure type), so a relation the
    /// body needs on it is the owner's to prove ([`Need::Sig`]).
    SigOwner(u32),
    /// A signature position no owner region stands for (`SigSlot::Late`): a region the
    /// expecting clause's `for<..>` binds, or one every call may choose. A universal region of
    /// the body: a relation the body needs on it is refused, never pushed on the owner.
    Late,
    /// A universal lifetime parameter `Region::Param(i)` of the enclosing fn (used when a
    /// closure body proves a callee bound through an enclosing `where`-clause naming `'a`).
    OwnerParam(u32),
    /// A type parameter outlives placeholder `ρ_P` of the enclosing fn (`param_origs`).
    Param(u32),
    /// The `ordinal`-th canonical higher-ranked `dyn for<..>` placeholder (`dyn_bound_placeholders`).
    DynPlaceholder(u32),
}

/// One end of a [`Requirement`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Need {
    /// Position `j` of the closure value ([`External::Capture`]).
    Capture(u32),
    Static,
    /// Signature position `k` of the closure value, after its captures' ([`External::SigOwner`]).
    Sig(u32),
    /// Universal lifetime parameter `Region::Param(i)` of the enclosing fn ([`External::OwnerParam`]).
    OwnerParam(u32),
    /// Type parameter outlives placeholder `ρ_P` of the enclosing fn ([`External::Param`]).
    Param(u32),
    /// Canonical higher-ranked `dyn for<..>` placeholder `ordinal` ([`External::DynPlaceholder`]).
    DynPlaceholder(u32),
}

impl Need {
    /// Whether this end is a signature position ([`Need::Sig`]): a requirement on one holds
    /// only where every call binds it to the value's region (closure.rs `sig_bound_here`).
    pub fn is_sig(self) -> bool {
        matches!(self, Need::Sig(_))
    }
}

/// A closure requirement (the NLL RFC, "Closures": "the closure's creator ... must prove" the
/// relations among the closure's external regions that the closure body needs and its own
/// signature does not give): `from` outlives `into`, both regions of the closure VALUE's type
/// (or `'static`), proven where the closure is made. The owner's lowering emits it as
/// `subset(from, into)` at the closure expression ([`Facts::closure_requirements`]): a
/// requirement the owner cannot prove is the owner's finding, at the closure's range.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Requirement {
    pub from: Need,
    pub into: Need,
}

/// The requirement an outlives result of the closure's flow (`UnprovenOutlives { from, into }`:
/// `from: into` needed between two placeholders, not known) puts on its owner, or `None` when it
/// cannot be stated there: an end is the environment's reference (bound per call), a universal
/// signature region ([`External::Late`]: the body must hold for every choice of it), an async
/// block's output ([`External::Sig`]), or a placeholder this flow did not name. `None` stays
/// `NestedOutlives`: not checked, never accepted.
pub fn requirement(
    externals: &[(Origin, External)],
    from: Origin,
    into: Origin,
) -> Option<Requirement> {
    let end = |o: Origin| match externals.iter().find(|(x, _)| *x == o).map(|&(_, w)| w) {
        Some(External::Capture(j)) => Some(Need::Capture(j)),
        Some(External::Static) => Some(Need::Static),
        Some(External::SigOwner(k)) => Some(Need::Sig(k)),
        Some(External::OwnerParam(i)) => Some(Need::OwnerParam(i)),
        Some(External::Param(u)) => Some(Need::Param(u)),
        Some(External::DynPlaceholder(ord)) => Some(Need::DynPlaceholder(ord)),
        Some(External::Env | External::Sig | External::Late) | None => None,
    };
    Some(Requirement { from: end(from)?, into: end(into)? })
}

/// Which drop fact of an ADT (`Form::DropFactUnread`, `Form::DropFactUnaligned`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DropFact {
    /// [`Facts::drop_args`].
    Args,
    /// [`Facts::drop_strict`].
    Strict,
    /// [`Facts::drop_lifetimes`].
    Lifetimes,
    /// [`Facts::inst_needs_drop`] of a type of the ADT.
    Instance,
}

/// Inline work stack for type walks (`npos_positions`, `positions_all_opaque`, `is_copy`,
/// `needs_drop`): zero heap allocation up to depth 16, spilling to an explicit-allocator `Vec`
/// only past 16.
pub struct TyStack<A: Allocator> {
    inline: [PTy; 16],
    len: usize,
    spill: Vec<PTy, A>,
}

impl<A: Allocator> TyStack<A> {
    fn fits(&self, steps: u32, count: usize) -> bool {
        count <= crate::u32_to_usize(MOST_REGION_STEPS - steps).saturating_sub(self.len + self.spill.len())
    }

    #[inline]
    pub fn new(root: PTy, alloc: A) -> Self {
        Self { inline: [root; 16], len: 1, spill: Vec::new_in(alloc) }
    }

    #[inline]
    pub fn push(&mut self, t: PTy) {
        if self.spill.is_empty() {
            if let Some(slot) = self.inline.get_mut(self.len) {
                *slot = t;
                self.len += 1;
                return;
            }
        }
        self.spill.push(t);
    }

    #[inline]
    pub fn extend_from_slice(&mut self, slice: &[PTy]) {
        if self.spill.is_empty() {
            if let Some(dst) = self.inline.get_mut(self.len..).and_then(|tail| tail.get_mut(..slice.len())) {
                dst.copy_from_slice(slice);
                self.len += slice.len();
                return;
            }
        }
        self.spill.extend_from_slice(slice);
    }

    #[inline]
    pub fn pop(&mut self) -> Option<PTy> {
        if let Some(t) = self.spill.pop() {
            return Some(t);
        }
        if self.len > 0 {
            self.len -= 1;
            return self.inline.get(self.len).copied();
        }
        None
    }
}

/// Builds a dense O(1) first-match index table (`u32::MAX` sentinel) from a column of row ids.
/// An empty table signals no index, including when a dense index would exceed 64 MiB
/// or a row number cannot be distinguished from the sentinel.
pub fn index_rows<T: Copy, A: Allocator>(
    col: &[T],
    len: usize,
    ix: impl Fn(T) -> usize,
    alloc: A,
) -> Vec<u32, A> {
    if col.is_empty() || len > crate::machine::MAX_BODY_NODES || col.len() > crate::u32_to_usize(u32::MAX) {
        return Vec::new_in(alloc);
    }
    let mut table = Vec::from_elem_in(u32::MAX, len, alloc);
    for (i, &k) in (0..u32::MAX).zip(col.iter()) {
        if let Some(slot) = table.get_mut(ix(k)) {
            if *slot == u32::MAX {
                *slot = i;
            }
        }
    }
    table
}

/// Why a type walk in [`pty_is_copy`] stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CopyWalkError {
    /// A type id, list id, or closure capture record was out of range.
    Malformed,
    /// An ADT's [`AdtFacts`] were missing from [`Facts::adt`].
    UnknownAdt,
    /// The type walk passed [`MOST_REGION_STEPS`].
    Bound,
    /// [`Facts::copy_args`] returned a mask whose length did not match the ADT's type arguments.
    CopyArgsUnaligned { adt: ItemKey },
}

/// How [`pty_is_copy`] checks an ADT's generic arguments once [`AdtFacts::copy`] holds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdtCopyArgs {
    /// Require every type argument of the ADT to be `Copy`.
    All,
    /// Consult [`Facts::copy_args`] to check only the arguments bounded by the ADT's `Copy` impl.
    Facts,
}

/// How [`pty_is_copy`] treats `PNode::Closure` nodes.
#[derive(Clone, Copy)]
pub enum ClosureCopy<'a, 'c> {
    /// Closures are not `Copy` (body lowering).
    Never,
    /// A closure of `owner` is `Copy` if it captures nothing by mutable reference and every
    /// by-value capture's type is `Copy`, using the precomputed CSR index over `ck.captures`
    /// (flow lowering).
    ByValueCaptures {
        owner: ItemKey,
        ck: &'a Checked<'c>,
        cap_offsets: &'a [u32],
        cap_rows: &'a [u32],
    },
}

/// Memo table, facts, and allocator for [`pty_is_copy`].
pub struct CopyWalk<'a, 'c, F: Facts, A: Allocator + Copy> {
    pub facts: &'a F,
    pub copy_memo: &'a [core::cell::Cell<u8>],
    pub adt_args: AdtCopyArgs,
    pub closures: ClosureCopy<'a, 'c>,
    pub alloc: A,
}

/// Whether `Copy` is proven, ruled out, or depends on an unresolved conditional proof.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CopyAns {
    Copy,
    NonCopy,
    InstUnknown,
}

/// Whether a value of `root` is `Copy`, memoized in `walk.copy_memo`
/// (`0` = unknown, `1` = false, `2` = true).
pub fn pty_is_copy<'a, 'c, F: Facts, A: Allocator + Copy, E>(
    walk: CopyWalk<'a, 'c, F, A>,
    root: PTy,
    node: impl Fn(PTy) -> Option<PNode>,
    list: impl Fn(List) -> Option<&'a [PTy]>,
    on_err: impl Fn(CopyWalkError) -> E,
) -> Result<bool, E> {
    match pty_is_copy_ans(walk, root, node, list, &on_err)? {
        CopyAns::Copy => Ok(true),
        CopyAns::NonCopy => Ok(false),
        CopyAns::InstUnknown => Err(on_err(CopyWalkError::Bound)),
    }
}

/// Checks `Copy` while keeping unresolved conditional proofs distinct from traversal errors.
pub fn pty_is_copy_ans<'a, 'c, F: Facts, A: Allocator + Copy, E>(
    walk: CopyWalk<'a, 'c, F, A>,
    root: PTy,
    node: impl Fn(PTy) -> Option<PNode>,
    list: impl Fn(List) -> Option<&'a [PTy]>,
    on_err: &impl Fn(CopyWalkError) -> E,
) -> Result<CopyAns, E> {
    let root_ix = usize::try_from(root.0).unwrap_or(usize::MAX);
    if let Some(cell) = walk.copy_memo.get(root_ix) {
        let v = cell.get();
        if v != 0 {
            return Ok(if v == 2 { CopyAns::Copy } else { CopyAns::NonCopy });
        }
    }
    let quick = match node(root).ok_or_else(|| on_err(CopyWalkError::Malformed))? {
        PNode::Bool
        | PNode::Char
        | PNode::Int(_)
        | PNode::Uint(_)
        | PNode::Float(_)
        | PNode::Never
        | PNode::Ptr(..)
        | PNode::FnDef(..)
        | PNode::FnPtr(..)
        | PNode::ConstValue { .. }
        | PNode::ConstParam(_)
        | PNode::Ref(Mutbl::Not, _) => Some(true),
        PNode::Ref(Mutbl::Mut, _) | PNode::OutRef(_) => Some(false),
        PNode::Param(i) => Some(walk.facts.param_copy(i)),
        PNode::Alias { .. } | PNode::Opaque(..) => Some(walk.facts.alias_copy(root)),
        PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) if l.len == 0 => Some(true),
        PNode::Tuple(_)
        | PNode::Record(..)
        | PNode::Union(_)
        | PNode::Array(..)
        | PNode::Pat(..)
        | PNode::Adt(..) => None,
        PNode::Closure { owner, .. } => match walk.closures {
            ClosureCopy::ByValueCaptures { owner: body_owner, .. } if owner == body_owner => None,
            ClosureCopy::Never | ClosureCopy::ByValueCaptures { .. } => Some(false),
        },
        PNode::Str | PNode::Slice(_) | PNode::Dynamic(_) | PNode::Future(..)
        | PNode::Coroutine { .. } | PNode::Foreign(_) => Some(false),
        PNode::Infer | PNode::Error | PNode::ExTrait(..) | PNode::ExProj { .. }
        | PNode::ExAuto(_) => return Err(on_err(CopyWalkError::Malformed)),
    };
    if let Some(ans) = quick {
        if let Some(cell) = walk.copy_memo.get(root_ix) {
            cell.set(if ans { 2 } else { 1 });
        }
        return Ok(if ans { CopyAns::Copy } else { CopyAns::NonCopy });
    }
    let set_false = || -> Result<CopyAns, E> {
        if let Some(rc) = walk.copy_memo.get(root_ix) {
            rc.set(1);
        }
        Ok(CopyAns::NonCopy)
    };
    let mut stack = TyStack::new(root, walk.alloc);
    let mut steps = 0u32;
    let mut saw_unknown = false;
    while let Some(t) = stack.pop() {
        steps += 1;
        if steps > MOST_REGION_STEPS {
            return Err(on_err(CopyWalkError::Bound));
        }
        if let Some(cell) = walk.copy_memo.get(usize::try_from(t.0).unwrap_or(usize::MAX)) {
            let v = cell.get();
            if v == 1 {
                return set_false();
            }
            if v == 2 {
                continue;
            }
        }
        match node(t).ok_or_else(|| on_err(CopyWalkError::Malformed))? {
            PNode::Bool
            | PNode::Char
            | PNode::Int(_)
            | PNode::Uint(_)
            | PNode::Float(_)
            | PNode::Never
            | PNode::Ptr(..)
            | PNode::FnDef(..)
            | PNode::FnPtr(..)
            | PNode::ConstValue { .. }
            | PNode::ConstParam(_)
            | PNode::Ref(Mutbl::Not, _) => {}
            PNode::Ref(Mutbl::Mut, _) | PNode::OutRef(_) => return set_false(),
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                let s = list(l).ok_or_else(|| on_err(CopyWalkError::Malformed))?;
                if !stack.fits(steps, s.len()) {
                    return Err(on_err(CopyWalkError::Bound));
                }
                stack.extend_from_slice(s);
            }
            PNode::Array(i, _) | PNode::Pat(i, _) => stack.push(i),
            PNode::Adt(k, l) => {
                let f = walk.facts.adt(k).ok_or_else(|| on_err(CopyWalkError::UnknownAdt))?;
                if !f.copy {
                    return set_false();
                }
                // The type is `Copy` when the arguments its `Copy` impl bounds are (the
                // Reference, "Copy": an impl's bounds decide; `impl<T: ?Sized> Copy for
                // NonNull<T>` bounds none, so `NonNull<Header>` is `Copy` and
                // `(head.release)(job.0)` after `job.0.as_ref()` reads a copy, task/threads.rs
                // `run_lent`). Unread: every argument, the derive's rule.
                let args = list(l).ok_or_else(|| on_err(CopyWalkError::Malformed))?;
                match walk.adt_args {
                    AdtCopyArgs::All => {
                        if !stack.fits(steps, args.len()) {
                            return Err(on_err(CopyWalkError::Bound));
                        }
                        stack.extend_from_slice(args);
                    }
                    AdtCopyArgs::Facts => match walk.facts.copy_args(k) {
                        None => match walk.facts.inst_is_copy(t) {
                            Some(InstCopy::Yes) => {}
                            Some(InstCopy::No | InstCopy::IfOutlives(_)) => return set_false(),
                            Some(InstCopy::Unknown) => saw_unknown = true,
                            None => {
                                if !stack.fits(steps, args.len()) {
                                    return Err(on_err(CopyWalkError::Bound));
                                }
                                stack.extend_from_slice(args);
                            }
                        },
                        Some(need) if need.len() == args.len() => {
                            for (&a, &req) in args.iter().zip(need.iter()) {
                                if req {
                                    if !stack.fits(steps, 1) {
                                        return Err(on_err(CopyWalkError::Bound));
                                    }
                                    stack.push(a);
                                }
                            }
                        }
                        Some(_) => return Err(on_err(CopyWalkError::CopyArgsUnaligned { adt: k })),
                    },
                }
            }
            PNode::Param(i) => {
                if !walk.facts.param_copy(i) {
                    return set_false();
                }
            }
            PNode::Alias { .. } | PNode::Opaque(..) => {
                if !walk.facts.alias_copy(t) {
                    return set_false();
                }
            }
            // A closure of this body (the Reference, "Closure types", "Other traits": a
            // closure is `Copy` when it captures nothing by mutable reference and every value
            // it captures by value is `Copy`). A shared capture is a `&T`, `Copy`. tempo
            // prover connection.rs:123 `let invalid = |..| ..; a.ok_or_else(invalid)?;
            // b.map_err(invalid)?`: the second use read a moved closure (E0382).
            PNode::Closure { owner, ordinal, .. } => match walk.closures {
                ClosureCopy::ByValueCaptures { owner: body_owner, ck, cap_offsets, cap_rows }
                    if owner == body_owner =>
                {
                    let Ok(ix) = usize::try_from(ordinal) else {
                        return Err(on_err(CopyWalkError::Malformed));
                    };
                    let Some(&ce) = ck.closures.column::<0>().get(ix) else {
                        return Err(on_err(CopyWalkError::Malformed));
                    };
                    let _ = (cap_offsets, cap_rows);
                    for f in ck.env_fields_by::<crate::Places>(ce) {
                        match f.how {
                            crate::CaptureKind::ByRef => {}
                            crate::CaptureKind::ByMutRef => return set_false(),
                            crate::CaptureKind::ByValue => match f.place_ty(ck) {
                                Some(ct) if stack.fits(steps, 1) => stack.push(ct),
                                Some(_) => return Err(on_err(CopyWalkError::Bound)),
                                None => return Err(on_err(CopyWalkError::Malformed)),
                            },
                        }
                    }
                }
                ClosureCopy::Never | ClosureCopy::ByValueCaptures { .. } => return set_false(),
            },
            PNode::Str | PNode::Slice(_) | PNode::Dynamic(_) | PNode::Future(..)
            | PNode::Coroutine { .. } | PNode::Foreign(_) => return set_false(),
            PNode::Infer | PNode::Error | PNode::ExTrait(..) | PNode::ExProj { .. }
            | PNode::ExAuto(_) => return Err(on_err(CopyWalkError::Malformed)),
        }
    }
    if saw_unknown {
        return Ok(CopyAns::InstUnknown);
    }
    if let Some(rc) = walk.copy_memo.get(root_ix) {
        rc.set(2);
    }
    Ok(CopyAns::Copy)
}

/// Why a type walk in [`pty_needs_drop`] stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DropWalkError {
    /// A type id, list id, or closure capture record was out of range.
    Malformed,
    /// An ADT's [`AdtFacts`] were missing from [`Facts::adt`].
    UnknownAdt,
    /// The type walk passed [`MOST_REGION_STEPS`].
    Bound,
}

/// How [`pty_needs_drop`] treats `PNode::Closure` nodes.
#[derive(Clone, Copy)]
pub enum ClosureDrop<'a, 'c> {
    /// Closures do not need drop (flow lowering).
    Ignore,
    /// A closure of `owner` needs drop if any of its by-value captures in `ck` does; a
    /// closure of another body conservatively needs drop (body lowering).
    ByValueCaptures { owner: ItemKey, ck: &'a Checked<'c> },
}

/// Memo tables, facts, and allocator for [`pty_needs_drop`].
pub struct DropWalk<'a, 'c, F: Facts, A: Allocator + Copy> {
    pub facts: &'a F,
    pub copy_memo: &'a [core::cell::Cell<u8>],
    pub drop_memo: &'a [core::cell::Cell<u8>],
    pub closures: ClosureDrop<'a, 'c>,
    pub alloc: A,
}

/// Whether dropping a value of `root` may run code, memoized in `walk.drop_memo`
/// (`0` = unknown, `1` = false, `2` = true). A drop fact not answered
/// ([`Facts::drop_args`], [`Facts::inst_needs_drop`]) is taken as "drops", unnoted: this is
/// drop elaboration's question, where a drop of a value that needs none runs
/// empty glue and changes no program's behaviour. The borrow lowering, where "drops" reads
/// regions, asks [`pty_needs_drop_noting`].
pub fn pty_needs_drop<'a, 'c, F: Facts, A: Allocator + Copy, E>(
    walk: DropWalk<'a, 'c, F, A>,
    root: PTy,
    is_copy: impl FnOnce() -> Result<bool, E>,
    node: impl Fn(PTy) -> Option<PNode>,
    list: impl Fn(List) -> Option<&'a [PTy]>,
    on_err: impl Fn(DropWalkError) -> E,
) -> Result<bool, E> {
    pty_needs_drop_noting(walk, root, is_copy, node, list, on_err, |_, _| {})
}

/// [`pty_needs_drop`], calling `unread(adt, fact)` each time an unanswered drop fact of `adt`
/// is taken as "drops" (the stricter reading), so the caller can note it. A [`Facts::drop_args`]
/// row of another length than the ADT's arguments is [`DropWalkError::Malformed`].
pub fn pty_needs_drop_noting<'a, 'c, F: Facts, A: Allocator + Copy, E>(
    walk: DropWalk<'a, 'c, F, A>,
    root: PTy,
    is_copy: impl FnOnce() -> Result<bool, E>,
    node: impl Fn(PTy) -> Option<PNode>,
    list: impl Fn(List) -> Option<&'a [PTy]>,
    on_err: impl Fn(DropWalkError) -> E,
    unread: impl Fn(ItemKey, DropFact),
) -> Result<bool, E> {
    let root_ix = crate::u32_to_usize(root.0);
    if let Some(cell) = walk.drop_memo.get(root_ix) {
        let v = cell.get();
        if v != 0 {
            return Ok(v == 2);
        }
    }
    if is_copy()? {
        if let Some(cell) = walk.drop_memo.get(root_ix) {
            cell.set(1);
        }
        return Ok(false);
    }
    let quick =
        match node(root).ok_or_else(|| on_err(DropWalkError::Malformed))? {
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) if l.len == 0 => Some(false),
            PNode::Tuple(_)
            | PNode::Record(..)
            | PNode::Union(_)
            | PNode::Array(..)
            | PNode::Slice(_)
            | PNode::Pat(..)
            | PNode::Adt(..) => None,
            PNode::Param(_)
            | PNode::Alias { .. }
            | PNode::Opaque(..)
            | PNode::Dynamic(_)
            | PNode::Future(..)
            | PNode::Coroutine { .. } => Some(true),
            PNode::Closure { owner, .. } => {
                match walk.closures {
                    ClosureDrop::Ignore => Some(false),
                    ClosureDrop::ByValueCaptures { owner: body_owner, .. } => {
                        if owner != body_owner { Some(true) } else { None }
                    }
                }
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
            | PNode::Str | PNode::Never | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..)
            | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::ConstValue { .. }
            | PNode::ConstParam(_) | PNode::Foreign(_) => Some(false),
            PNode::Infer | PNode::Error | PNode::ExTrait(..) | PNode::ExProj { .. }
            | PNode::ExAuto(_) => return Err(on_err(DropWalkError::Malformed)),
        };
    if let Some(ans) = quick {
        if let Some(cell) = walk.drop_memo.get(root_ix) {
            cell.set(if ans { 2 } else { 1 });
        }
        return Ok(ans);
    }
    let mut stack = TyStack::new(root, walk.alloc);
    let mut steps = 0u32;
    while let Some(t) = stack.pop() {
        steps += 1;
        if steps > MOST_REGION_STEPS {
            return Err(on_err(DropWalkError::Bound));
        }
        let t_ix = crate::u32_to_usize(t.0);
        if let Some(cell) = walk.drop_memo.get(t_ix) {
            let v = cell.get();
            if v == 2 {
                if let Some(rc) = walk.drop_memo.get(root_ix) {
                    rc.set(2);
                }
                return Ok(true);
            }
            if v == 1 {
                continue;
            }
        }
        match node(t).ok_or_else(|| on_err(DropWalkError::Malformed))? {
            PNode::Tuple(l) | PNode::Record(_, l) | PNode::Union(l) => {
                let s = list(l).ok_or_else(|| on_err(DropWalkError::Malformed))?;
                if !stack.fits(steps, s.len()) {
                    return Err(on_err(DropWalkError::Bound));
                }
                stack.extend_from_slice(s);
            }
            PNode::Array(i, _) | PNode::Slice(i) | PNode::Pat(i, _) => stack.push(i),
            PNode::Adt(k, l) => {
                let f = walk.facts.adt(k).ok_or_else(|| on_err(DropWalkError::UnknownAdt))?;
                if f.drop_impl || f.needs_drop {
                    if !f.drop_impl {
                        match walk.facts.inst_needs_drop(t) {
                            Some(false) => continue,
                            Some(true) => {}
                            None => unread(k, DropFact::Instance),
                        }
                    }
                    if let Some(rc) = walk.drop_memo.get(root_ix) {
                        rc.set(2);
                    }
                    return Ok(true);
                }
                if f.union && !f.drop_impl {
                    continue;
                }
                let s = list(l).ok_or_else(|| on_err(DropWalkError::Malformed))?;
                match walk.facts.drop_args(k) {
                    Some(need) if need.len() == s.len() => {
                        for (&a, &drops) in s.iter().zip(need.iter()) {
                            if drops {
                                if !stack.fits(steps, 1) {
                                    return Err(on_err(DropWalkError::Bound));
                                }
                                stack.push(a);
                            }
                        }
                    }
                    Some(_) => return Err(on_err(DropWalkError::Malformed)),
                    None => {
                        if !s.is_empty() {
                            unread(k, DropFact::Args);
                        }
                        if !stack.fits(steps, s.len()) {
                            return Err(on_err(DropWalkError::Bound));
                        }
                        stack.extend_from_slice(s);
                    }
                }
            }
            // A future holds its captures and its saved values: dropping it may run code.
            PNode::Param(_)
            | PNode::Alias { .. }
            | PNode::Opaque(..)
            | PNode::Dynamic(_)
            | PNode::Future(..)
            | PNode::Coroutine { .. } => {
                if let Some(rc) = walk.drop_memo.get(root_ix) {
                    rc.set(2);
                }
                return Ok(true);
            }
            // A closure of this body holds its by-value captures; one of another body is
            // not known here, and its `Drop` row stays for elaboration to judge.
            PNode::Closure { owner, ordinal, .. } => {
                if let ClosureDrop::ByValueCaptures { owner: body_owner, ck } = walk.closures {
                    if owner != body_owner {
                        if let Some(rc) = walk.drop_memo.get(root_ix) {
                            rc.set(2);
                        }
                        return Ok(true);
                    }
                    let Some(&c) = ck.closures.column::<0>().get(crate::u32_to_usize(ordinal)) else {
                        return Err(on_err(DropWalkError::Malformed));
                    };
                    // Its by-value environment fields (blaze-typeck env_fields.rs): a whole
                    // binding's type, or a captured place's (`x.a` by value holds `x.a` only).
                    for f in ck.env_fields_by::<crate::Places>(c) {
                        if f.how == crate::CaptureKind::ByValue {
                            match f.place_ty(ck) {
                                Some(ct) if stack.fits(steps, 1) => stack.push(ct),
                                Some(_) => return Err(on_err(DropWalkError::Bound)),
                                None => return Err(on_err(DropWalkError::Malformed)),
                            }
                        }
                    }
                }
            }
            PNode::Bool | PNode::Char | PNode::Int(_) | PNode::Uint(_) | PNode::Float(_)
            | PNode::Str | PNode::Never | PNode::Ref(..) | PNode::OutRef(_) | PNode::Ptr(..)
            | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::ConstValue { .. }
            | PNode::ConstParam(_) | PNode::Foreign(_) => {}
            PNode::Infer | PNode::Error | PNode::ExTrait(..) | PNode::ExProj { .. }
            | PNode::ExAuto(_) => return Err(on_err(DropWalkError::Malformed)),
        }
    }
    if let Some(rc) = walk.drop_memo.get(root_ix) {
        rc.set(1);
    }
    Ok(false)
}
