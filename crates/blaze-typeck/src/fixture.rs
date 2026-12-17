//! The body suite's world and body builder: items written out by hand as the item layer would
//! record them (one shared portable table), and bodies built node by node, so a case states its
//! program in a comment, builds exactly that, and names every expression it expects a type for.
//!
//! The world answers every question (nothing is `Missing`); impl buckets follow the item layer's
//! contract (`World::impls_of`): the impls whose self type has the shape, then the blanket ones,
//! in key order, which is declaration order here.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::format;
use std::string::String;
use std::vec::Vec;

use blaze_air::const_eval_seam::ConstUsingCaps;
use blaze_own::Alloc;
use blaze_ty::effect_ty::EffectRow;
use blaze_ty::{ImplId, SelfShapeKey, TraitId, TraitImplIndex, TraitImplIndexBuilder};

use crate::body::{
    Arm, BindAnn, BodyPath, BodyView, CoroutineKind, Expr, FmtTrait, FmtUse, IntSuffix, Lit, Pat, Segment, Stmt,
};
use crate::ids::{
    Edition, ExprId, FloatTy, FnPtrHeader, IntTy, ItemKey, LangItem, List, Mutbl, Name, PatId, PathIdx, Range,
    ScopeId, StmtId, UintTy,
};
use crate::portable::{PNode, PTy, PTys, PortableTys};
use crate::world::{
    Adt, AdtKind, AssocItem, AssocKind, AssocParent, AssocTyDef, ConstHolds, ConstParams, CtorKind, Def, Fetch, Field, FnSig,
    ArgsAfterSelf, Hidden, ImplHeader, Missing, PClause, PathRes, Predicates, Seal, Shape, TraitDef, TraitFlags, TypeAttrs, Variant,
    World,
};

mod pats;
pub mod ranged;

/// Fixture builders use the same checked table offsets as the type checker.
pub(crate) fn ordinal(n: usize) -> u32 {
    match crate::table_index(n) {
        Ok(index) => index,
        Err(error) => panic!("fixture index {n} does not fit u32: {error:?}"),
    }
}

struct FnRow {
    fn_mode: crate::FnMode,
    key: ItemKey,
    name: Name,
    container: Option<ItemKey>,
    parent: u32,
    own: u32,
    /// The last `anon` of the `own` parameters are anonymous (`impl Trait` arguments).
    anon: u32,
    self_param: bool,
    header: FnPtrHeader,
    inputs: Vec<PTy>,
    output: PTy,
    clauses: Vec<PClause>,
}

struct AdtRow {
    key: ItemKey,
    kind: AdtKind,
    generics: u32,
    variants: Vec<Variant>,
    fields: Vec<Field>,
}

struct TraitRow {
    key: ItemKey,
    generics: u32,
    lang: Option<LangItem>,
    /// `auto trait`: implemented structurally where no impl could apply.
    auto: bool,
    /// Additional trait flags (`TraitFlags::COHERENT`, `TraitFlags::DROP_WITH`, etc.).
    flags: TraitFlags,
    supers: Vec<PClause>,
    assoc: Vec<AssocTyDef>,
    /// Its members' dyn-compatibility facts, known: each associated type and fn as made,
    /// consts and the rest through [`Fx::trait_member`].
    dyn_members: Vec<crate::dyn_compat::MemberFacts>,
    /// Its parameters' defaults after `Self` ([`Fx::trait_defaults`]); `None` each by default.
    defaults: Vec<Option<PTy>>,
}

struct ImplRow {
    key: ItemKey,
    generics: u32,
    self_ty: PTy,
    trait_: Option<ItemKey>,
    trait_args: ArgsAfterSelf,
    assoc: Vec<(Name, PTy)>,
    clauses: Vec<PClause>,
    polarity: crate::world::ImplPolarity,
}

/// A hand-written world (see the module).
pub struct Fx {
    #[cfg(test)]
    pub(crate) obligation_cache: Option<crate::SharedObligationCache<'static>>,
    #[cfg(test)]
    pub(crate) impl_scope: Option<u128>,
    pub t: PortableTys<'static>,
    next: u128,
    names: Vec<(ItemKey, String)>,
    /// Questions this world answers `Missing` ([`Fx::withhold`]): a planted gap, for a test
    /// that a `Need` is passed up and never read as "absent".
    withheld: Vec<crate::world::Question>,
    /// Return-position `impl Trait` occurrences: each one's bounds, `Self` the occurrence's
    /// `Opaque(k, generics in scope)`, as the front end answers `Predicates(k)`.
    opaques: Vec<(ItemKey, Vec<PClause>)>,
    /// Closures of other bodies (`PNode::Closure`): owner, ordinal, kind and signature (a
    /// `FnPtr` of `t` in the owner's parameters), as the owner's check records them.
    pub closures: Vec<(ItemKey, u32, crate::ty::ClosureKind, PTy)>,
    /// Optional capture environment of one [`Fx::closures`] row: owner, ordinal and capture tuple.
    pub closure_capture: Option<(ItemKey, u32, PTy)>,
    /// Opaque types' hidden types, as their defining bodies' records hold them
    /// (`Checked::hidden`): what `opaque_hidden` answers; an opaque without a row is `None`.
    pub hidden: Vec<(ItemKey, PTy)>,
    /// Async blocks of other bodies (`PNode::Coroutine`): owner, ordinal, output and
    /// interior (of `t`, in the owner's parameters), as the owner's check records them.
    pub coroutines: Vec<(ItemKey, u32, PTy, PTy)>,
    /// The [`Fx::coroutines`] rows whose interior is only a superset (the producer's flow was
    /// refused): owner and ordinal. Every other row is exact.
    pub provisional_coroutines: Vec<(ItemKey, u32)>,
    /// Type aliases (`type A<..> = X;`): key, generics and aliased type (of `t`, over the
    /// alias's parameters), what `type_alias` answers; an item without a row is `None`.
    pub type_aliases: Vec<(ItemKey, u32, PTy)>,
    fns: Vec<FnRow>,
    adts: Vec<AdtRow>,
    traits: Vec<TraitRow>,
    impls: Vec<ImplRow>,
    /// Free and associated constants recorded as signatures with their type as output.
    consts: HashSet<ItemKey>,
    paths: Vec<(Vec<Name>, Def)>,
    lang: Vec<(LangItem, ItemKey)>,
    lang_paths: Vec<(LangItem, Def)>,
    in_scope: Vec<ItemKey>,
    /// Stable world slices. The Param entry holds just the blanket suffix for absent heads.
    buckets: HashMap<(ItemKey, Shape), Vec<ItemKey>>,
    inherent: HashMap<(Shape, Name), Vec<AssocItem>>,
    /// An item's row in its kind's vector (keys are unique across kinds), and a container's
    /// fns by name: built by `finish`, so a question costs a lookup, not a scan.
    ix: HashMap<ItemKey, usize>,
    members: HashMap<(ItemKey, Name), usize>,
    path_ix: HashMap<Vec<Name>, Def>,
    /// `where const` conditions: each anonymous constant's value as a function of its ground
    /// arguments' nodes (the evaluator's stand-in).
    conditions: Vec<(ItemKey, fn(&[PNode]) -> ConstHolds)>,
    /// Items defined in the fixture's dependency crate (see [`Fx::set_foreign`]).
    foreign: Vec<ItemKey>,
    /// Each item's const generic parameters (index, declared type), sorted by index.
    const_params: Vec<(ItemKey, Vec<(u32, PTy)>)>,
    /// The own type and const parameter count of each generic associated type, by its item
    /// ([`Fx::set_assoc_generics`]); an associated type not named here has none.
    assoc_generics: Vec<(ItemKey, u32)>,
    /// Typing attributes set by [`Fx::set_attrs`]; an enum not named here has the default
    /// representation (discriminant `isize`), any other item none.
    attrs: Vec<(ItemKey, TypeAttrs)>,
    /// `#[rustc_legacy_const_generics(..)]` of a fn ([`Fx::legacy_const_generics`]): its
    /// argument positions; a fn not named here has none.
    legacy: Vec<(ItemKey, Vec<u32>)>,
    /// Declared partial-borrow field views `(param_idx, FieldView)` per fn ([`Fx::set_param_views`]).
    param_views: Vec<(ItemKey, Vec<(u16, blaze_ty::view_ty::FieldView)>)>,
    /// Declared `using` capability parameters per fn ([`Fx::set_using_params`]).
    fn_using: HashMap<ItemKey, Vec<crate::world::UsingParam>>,
    param_names: HashMap<ItemKey, Vec<Option<Name>>>,
    param_defaults: HashMap<ItemKey, Vec<bool>>,
    param_positional_opt_out: BTreeMap<ItemKey, Vec<bool>>,
    tracks_effect_rows: bool,
    pub(crate) param_callables: HashMap<ItemKey, Vec<Option<crate::effect_row::Callable>>>,
    effect_rows: HashMap<ItemKey, EffectRow>,
    pub(crate) unsafe_hazards: HashMap<ItemKey, blaze_zir::UnsafeHazards>,
    tracks_using_caps: bool,
    using_caps: HashMap<ItemKey, ConstUsingCaps>,
    /// Declared return region `-> T in r` per fn ([`Fx::set_return_region`]).
    fn_return_region: Vec<(ItemKey, Name)>,
    /// The members (a struct's field, an inherent impl's fn) the checked body may not name
    /// ([`Fx::hide_member`]), what `member_visible` answers `false` for; every other is visible.
    hidden_members: Vec<(ItemKey, Name)>,
    /// When `true`, `World::const_call` refuses any fn not in `const_fns` (and not a tuple ctor)
    /// as `NotConst` (`E0015`); default `false` keeps existing non-const-check suite fixtures
    /// permissive.
    const_strict: bool,
    /// Functions marked `const fn` in this fixture (`Fx::set_const_fn`).
    const_fns: blaze_own::Vec<ItemKey, Alloc<'static>>,
    /// Functions explicitly marked non-`const` in this fixture (`Fx::set_non_const_fn`).
    non_const_fns: blaze_own::Vec<ItemKey, Alloc<'static>>,
    /// `#[rustc_const_unstable(feature = .., implied_by = ..)]` entries on callees.
    const_unstable: blaze_own::Vec<(ItemKey, Name, Option<Name>), Alloc<'static>>,
    /// `#[rustc_allow_const_fn_unstable(..)]` entries on caller `const fn`s.
    allow_const_fn_unstable: blaze_own::Vec<(ItemKey, Name), Alloc<'static>>,
    /// Crate-level `#![feature(..)]` names enabled in this fixture.
    crate_features: blaze_own::Vec<Name, Alloc<'static>>,
    /// Whether this fixture crate enables `#![feature(staged_api)]`.
    staged_api: bool,
    /// Per-ADT field default constant keys (`World::field_defaults`).
    field_defaults: HashMap<ItemKey, Vec<Option<ItemKey>>>,
}

/// The shape an impl's self type is bucketed by; `None` for a blanket impl.
fn shape_of(t: PTys<'_>, p: PTy) -> Option<Shape> {
    Some(match *t.get(p)? {
        PNode::Bool => Shape::Bool,
        PNode::Char => Shape::Char,
        PNode::Int(i) => Shape::Int(i),
        PNode::Uint(u) => Shape::Uint(u),
        PNode::Float(f) => Shape::Float(f),
        PNode::Str => Shape::Str,
        PNode::Never => Shape::Never,
        PNode::Tuple(l) => Shape::Tuple(l.len),
        PNode::Record(s, l) => Shape::Record(s.0, l.len),
        PNode::Union(l) => Shape::Union(l.len),
        PNode::Ref(m, _) => Shape::Ref(m),
        PNode::OutRef(_) => Shape::OutRef,
        PNode::Ptr(m, _) => Shape::Ptr(m),
        PNode::Array(..) => Shape::Array,
        PNode::Slice(_) => Shape::Slice,
        PNode::Pat(..) => Shape::Pat,
        PNode::Adt(k, _) => Shape::Adt(k),
        PNode::FnDef(k, _) => Shape::FnDef(k),
        PNode::FnPtr(l, _) => Shape::FnPtr(l.len.saturating_sub(1)),
        PNode::Opaque(k, _) => Shape::Opaque(k),
        PNode::Foreign(k) => Shape::Foreign(k),
        PNode::Closure { .. } | PNode::Future(..) | PNode::Coroutine { .. } => Shape::Closure,
        PNode::Param(_) | PNode::Alias { .. } | PNode::Infer | PNode::Error => return None,
        PNode::ConstValue { .. } | PNode::ConstParam(_) => return None,
        PNode::Dynamic(l) => Shape::Dynamic(match t.list(l).ok().and_then(|r| r.first()) {
            Some(&f) => {
                if let PNode::ExTrait(k, _) = *t.get(f)? { Some(k) } else { None }
            }
            None => None,
        }),
        PNode::ExTrait(..) | PNode::ExProj { .. } | PNode::ExAuto(_) => return None,
    })
}

/// The index deliberately coarsens some heads. Keep the original Shape for verification.
fn index_key(shape: Shape) -> SelfShapeKey {
    use blaze_ty::{FloatTy as F, IntTy as I, SelfShapeKey as K, SubByteInt, UintTy as U};
    match shape {
        Shape::Bool => K::BOOL,
        Shape::Char => K::CHAR,
        Shape::Int(i) => K::int(match i {
            IntTy::Isize => I::Isize,
            IntTy::I8 => I::I8,
            IntTy::I16 => I::I16,
            IntTy::I32 => I::I32,
            IntTy::I64 => I::I64,
            IntTy::I128 => I::I128,
            IntTy::Bits(w) => {
                let Some(int) = SubByteInt::signed(w.get()) else { panic!("invalid signed impl width {w:?}") };
                return K::sub_byte_int(int);
            }
        }),
        Shape::Uint(u) => K::uint(match u {
            UintTy::Usize => U::Usize,
            UintTy::U8 => U::U8,
            UintTy::U16 => U::U16,
            UintTy::U32 => U::U32,
            UintTy::U64 => U::U64,
            UintTy::U128 => U::U128,
            UintTy::Bits(w) => {
                let Some(int) = SubByteInt::unsigned(w.get()) else { panic!("invalid unsigned impl width {w:?}") };
                return K::sub_byte_int(int);
            }
        }),
        Shape::Float(f) => K::float(match f {
            FloatTy::F16 => F::F16,
            FloatTy::F32 => F::F32,
            FloatTy::F64 => F::F64,
            FloatTy::F128 => F::F128,
        }),
        Shape::Str => K::STR,
        Shape::Never => K::NEVER,
        Shape::Tuple(n) => K::tuple(n),
        Shape::Record(schema, n) => K::record(schema, n),
        Shape::Union(n) => K::union(n),
        Shape::Ref(Mutbl::Not) => K::REF,
        Shape::Ref(Mutbl::Mut) => K::MUT_REF,
        Shape::OutRef => K::OUT_REF,
        Shape::Ptr(Mutbl::Not) => K::PTR,
        Shape::Ptr(Mutbl::Mut) => K::MUT_PTR,
        Shape::Array => K::ARRAY,
        Shape::Slice => K::SLICE,
        Shape::Pat => K::PAT,
        Shape::Adt(k) | Shape::Foreign(k) | Shape::FnDef(k) | Shape::Opaque(k) => K::nominal(crate::infer::item_key(k.0)),
        Shape::FnPtr(n) => K::fn_ptr(n),
        // The fixture erases closure identity, so all closures share one nominal bucket.
        Shape::Closure => K::nominal(crate::infer::item_key(0)),
        Shape::Dynamic(_) => K::DYN_TRAIT,
        Shape::Param => K::BLANKET,
        Shape::AnyInt => K::ANY_INT,
        Shape::AnyFloat => K::ANY_FLOAT,
    }
}

#[test]
fn impl_index_keeps_exact_heads_and_numeric_families_before_blankets() {
    let mut fx = Fx::new();
    let tr = fx.tr("Trait", 1, Vec::new(), &[]);
    let param = fx.param(0);
    let blanket = fx.imp("all", 1, param, Some((tr, &[])), &[], Vec::new());
    let unit = fx.unit();
    let mut add = |label, node| {
        let ty = fx.ty(node);
        fx.imp(label, 0, ty, Some((tr, &[])), &[], Vec::new())
    };
    let signed = add("i32", PNode::Int(IntTy::I32));
    let float = add("f32", PNode::Float(FloatTy::F32));
    let byte = add("u8", PNode::Uint(UintTy::U8));
    let double = add("f64", PNode::Float(FloatTy::F64));
    // Same nominal index key, distinct world shapes.
    let owner = ItemKey(42);
    let adt = add("adt", PNode::Adt(owner, List::EMPTY));
    let opaque = add("opaque", PNode::Opaque(owner, List::EMPTY));
    let out = add("out", PNode::OutRef(unit));
    fx.finish();
    let mut reads = crate::world::Reads::new_in(&fx, blaze_own::testing::heap().alloc());
    let mut lookup = |s| match reads.impls_of(tr, s) {
        Ok(items) => items,
        Err(error) => panic!("incomplete fixture for {s:?}: {error:?}"),
    };
    assert_eq!(lookup(Shape::Param), &[blanket]);
    assert_eq!(lookup(Shape::Int(IntTy::I32)), &[signed, blanket]);
    assert_eq!(lookup(Shape::AnyInt), &[signed, byte, blanket]);
    assert_eq!(lookup(Shape::AnyFloat), &[float, double, blanket]);
    assert_eq!(lookup(Shape::Adt(owner)), &[adt, blanket]);
    assert_eq!(lookup(Shape::Opaque(owner)), &[opaque, blanket]);
    assert_eq!(lookup(Shape::OutRef), &[out, blanket]);
    assert_eq!(lookup(Shape::Ref(Mutbl::Mut)), &[blanket]);
}

impl Fx {
    pub fn new() -> Fx {
        let alloc = blaze_own::testing::heap().alloc();
        Fx {
            #[cfg(test)]
            obligation_cache: None,
            #[cfg(test)]
            impl_scope: None,
            t: PortableTys::new_in(alloc),
            next: 0x5157_0000,
            names: Vec::new(),
            withheld: Vec::new(),
            opaques: Vec::new(),
            closures: Vec::new(),
            closure_capture: None,
            hidden: Vec::new(),
            coroutines: Vec::new(),
            provisional_coroutines: Vec::new(),
            type_aliases: Vec::new(),
            fns: Vec::new(),
            adts: Vec::new(),
            traits: Vec::new(),
            impls: Vec::new(),
            consts: HashSet::new(),
            paths: Vec::new(),
            lang: Vec::new(),
            lang_paths: Vec::new(),
            in_scope: Vec::new(),
            buckets: HashMap::new(),
            inherent: HashMap::new(),
            ix: HashMap::new(),
            members: HashMap::new(),
            path_ix: HashMap::new(),
            conditions: Vec::new(),
            foreign: Vec::new(),
            const_params: Vec::new(),
            assoc_generics: Vec::new(),
            attrs: Vec::new(),
            legacy: Vec::new(),
            param_views: Vec::new(),
            fn_using: HashMap::new(),
            param_names: HashMap::new(),
            param_defaults: HashMap::new(),
            param_positional_opt_out: BTreeMap::new(),
            tracks_effect_rows: true,
            param_callables: HashMap::new(),
            effect_rows: HashMap::new(),
            unsafe_hazards: HashMap::new(),
            tracks_using_caps: true,
            using_caps: HashMap::new(),
            fn_return_region: Vec::new(),
            hidden_members: Vec::new(),
            const_strict: false,
            const_fns: blaze_own::Vec::new_in(alloc),
            non_const_fns: blaze_own::Vec::new_in(alloc),
            const_unstable: blaze_own::Vec::new_in(alloc),
            allow_const_fn_unstable: blaze_own::Vec::new_in(alloc),
            crate_features: blaze_own::Vec::new_in(alloc),
            staged_api: false,
            field_defaults: HashMap::new(),
        }
    }

    /// The capacity and length of each trailing `Vec` field, in declaration order:
    /// `const_params`, `assoc_generics`, `attrs`, `legacy`, `hidden_members`. A write past a
    /// callee's result slot into a stack copy of `Fx` shows here as a change no call made
    /// (suite/dyn_objects.rs `dynamic_error_leaves_the_world_unwritten`).
    #[cfg(test)]
    pub(crate) fn trailing_raw(&self) -> [(usize, usize); 5] {
        [
            (self.const_params.capacity(), self.const_params.len()),
            (self.assoc_generics.capacity(), self.assoc_generics.len()),
            (self.attrs.capacity(), self.attrs.len()),
            (self.legacy.capacity(), self.legacy.len()),
            (self.hidden_members.capacity(), self.hidden_members.len()),
        ]
    }

    /// Makes the member `name` of `container` (a struct's field, an inherent impl's fn)
    /// private to a module the checked body is not in: `member_visible` answers `false`.
    pub fn hide_member(&mut self, container: ItemKey, name: &str) {
        self.hidden_members.push((container, Name::of(name)));
    }

    /// Simulates a pending answer for attributes, predicates, trait definitions, ADTs,
    /// field defaults, crate ownership and const calls. The checker must ask again after the gap clears.
    pub fn withhold(&mut self, q: crate::world::Question) {
        self.withheld.push(q);
    }

    /// Clears all withheld questions so subsequent rounds answer them normally.
    pub fn clear_withheld(&mut self) {
        self.withheld.clear();
    }

    /// Gives fn `f` `#[rustc_legacy_const_generics(at..)]`: its own const parameters may be
    /// passed as the value arguments at positions `at`.
    pub fn legacy_const_generics(&mut self, f: ItemKey, at: &[u32]) {
        self.legacy.retain(|(k, _)| *k != f);
        self.legacy.push((f, at.to_vec()));
    }

    fn legacy_of(&self, f: ItemKey) -> &[u32] {
        self.legacy.iter().find(|(k, _)| *k == f).map(|(_, at)| at.as_slice()).unwrap_or_default()
    }

    /// Declares default constant keys for ADT `adt`'s fields (`World::field_defaults`).
    pub fn set_field_defaults(&mut self, adt: ItemKey, defaults: &[Option<ItemKey>]) {
        self.field_defaults.insert(adt, defaults.to_vec());
    }

    /// Declares partial-borrow parameter views on `f` (`&self.{a, mut b}`, `&T.{...}`).
    pub fn set_param_views(&mut self, f: ItemKey, views: &[(u16, blaze_ty::view_ty::FieldView)]) {
        self.param_views.retain(|(k, _)| *k != f);
        self.param_views.push((f, views.to_vec()));
    }

    /// Declares a single parameter partial-borrow field view by field index slices.
    pub fn set_param_field_view(&mut self, f: ItemKey, param_idx: u16, readable: &[u16], writable: &[u16]) {
        use blaze_ty::view_ty::{FieldSet, FieldView};
        let view = FieldView::new(FieldSet::from_fields(readable), FieldSet::from_fields(writable));
        self.set_param_views(f, &[(param_idx, view)]);
    }

    fn param_views_of(&self, f: ItemKey) -> &[(u16, blaze_ty::view_ty::FieldView)] {
        self.param_views.iter().find(|(k, _)| *k == f).map_or(&[], |(_, v)| v.as_slice())
    }

    /// Places `item` in the fixture's dependency crate.
    pub fn set_foreign(&mut self, item: ItemKey) {
        self.foreign.push(item);
    }

    /// Sets `item`'s typing attributes (`#[repr(u8)]` is
    /// `TypeAttrs(0).with_discr(DiscrRepr::Uint(UintTy::U8))`).
    pub fn set_attrs(&mut self, item: ItemKey, a: TypeAttrs) {
        self.attrs.retain(|(k, _)| *k != item);
        self.attrs.push((item, a));
    }

    /// Enables strict const-call checking (`E0015` for any fn not marked via [`Fx::set_const_fn`]
    /// and not a tuple constructor).
    pub fn set_const_strict(&mut self, strict: bool) {
        self.const_strict = strict;
    }

    /// Marks `item` as a const-checked body (`const`, `static`, or `const fn`).
    pub fn set_const_body(&mut self, item: ItemKey) {
        let cur = self.attrs.iter().find(|(k, _)| *k == item).map_or(TypeAttrs(0), |&(_, a)| a);
        self.set_attrs(item, TypeAttrs(cur.0 | TypeAttrs::CONST_BODY));
    }

    /// Marks a const/static initializer, distinct from a const function body.
    pub fn set_const_initializer(&mut self, item: ItemKey) {
        let cur = self.attrs.iter().find(|(k, _)| *k == item).map_or(TypeAttrs(0), |&(_, a)| a);
        self.set_attrs(item, TypeAttrs(cur.0 | TypeAttrs::CONST_BODY | TypeAttrs::CONST_INITIALIZER));
    }

    /// Marks `item` with `#[rustc_do_not_const_check]`.
    pub fn set_do_not_const_check(&mut self, item: ItemKey) {
        let cur = self.attrs.iter().find(|(k, _)| *k == item).map_or(TypeAttrs(0), |&(_, a)| a);
        self.set_attrs(item, TypeAttrs(cur.0 | TypeAttrs::DO_NOT_CONST_CHECK));
    }

    /// Marks `item` as a `const fn` (callable in const contexts and checked as a const body).
    pub fn set_const_fn(&mut self, item: ItemKey) {
        self.non_const_fns.retain(|&k| k != item);
        if !self.const_fns.contains(&item) {
            self.const_fns.push(item);
        }
        self.set_const_body(item);
    }

    /// Explicitly marks `item` as NOT a `const fn`.
    pub fn set_non_const_fn(&mut self, item: ItemKey) {
        self.const_fns.retain(|&k| k != item);
        if !self.non_const_fns.contains(&item) {
            self.non_const_fns.push(item);
        }
    }

    /// Marks `callee` with `#[rustc_const_unstable(feature = feature, implied_by = implied_by)]`.
    pub fn set_const_unstable(&mut self, callee: ItemKey, feature: &str, implied_by: Option<&str>) {
        self.const_unstable.retain(|(k, _, _)| *k != callee);
        self.const_unstable.push((callee, Name::of(feature), implied_by.map(Name::of)));
    }

    /// Adds `#[rustc_allow_const_fn_unstable(feature)]` to `caller`.
    pub fn allow_const_fn_unstable(&mut self, caller: ItemKey, feature: &str) {
        self.allow_const_fn_unstable.push((caller, Name::of(feature)));
    }

    /// Enables `#![feature(feature)]` on this fixture's crate.
    pub fn enable_feature(&mut self, feature: &str) {
        let n = Name::of(feature);
        if !self.crate_features.contains(&n) {
            self.crate_features.push(n);
        }
    }

    /// Enables or disables `#![feature(staged_api)]` on this fixture's crate.
    pub fn set_staged_api(&mut self, staged_api: bool) {
        self.staged_api = staged_api;
    }

    /// Declares generic parameter `index` of `item` (over all its generics, the parent's
    /// first) a const parameter of type `ty`, and takes away the implied `Sized` that the
    /// item's maker ([`Fx::imp`], [`Fx::func`], [`Fx::strukt`], [`Fx::enum_`]) gave that index
    /// before it knew it is a const: the Reference, "Special types and traits", "`Sized`":
    /// "Type parameters (except `Self` in traits) are `Sized` by default"; a const parameter
    /// is no type and has no such bound (as the front end: blaze-ladder front2/preds.rs skips
    /// const parameters). Rows covered: the impl `item` and every member made from it so far
    /// (they copied its clauses; one made later copies them already without), the fn `item`,
    /// and the tuple constructors of the ADT `item`.
    pub fn const_param(&mut self, item: ItemKey, index: u32, ty: PTy) {
        let row = match self.const_params.iter().position(|(k, _)| *k == item) {
            Some(i) => i,
            None => {
                self.const_params.push((item, Vec::new()));
                self.const_params.len() - 1
            }
        };
        let params = &mut self.const_params[row].1;
        params.push((index, ty));
        params.sort_unstable_by_key(|&(i, _)| i);
        let Some(&(_, sized)) = self.lang.iter().find(|(l, _)| *l == LangItem::Sized) else { return };
        let p = self.param(index);
        let implied = self.bound(sized, &[p]);
        let ctors: Vec<ItemKey> = self.adts.iter().filter(|a| a.key == item).flat_map(|a| a.variants.iter().map(|v| v.key)).collect();
        for r in self.impls.iter_mut().filter(|r| r.key == item) {
            r.clauses.retain(|c| *c != implied);
        }
        for f in self.fns.iter_mut().filter(|f| f.key == item || f.container == Some(item) || ctors.contains(&f.key)) {
            f.clauses.retain(|c| *c != implied);
        }
    }

    /// A `where const` condition (its anonymous constant) whose value at ground arguments is
    /// `value` of their nodes.
    pub fn condition(&mut self, label: &str, value: fn(&[PNode]) -> ConstHolds) -> ItemKey {
        let key = self.key(label);
        self.conditions.push((key, value));
        key
    }

    /// The clause `where const { cond }` at `args`.
    pub fn holds(&mut self, cond: ItemKey, args: &[PTy]) -> PClause {
        PClause::Const { cond, args: self.list(args) }
    }

    /// A type alias `type name<..generics> = ty;` that body paths name by `name`: the world
    /// answers the path with `Def::Alias` and `type_alias` with `ty`.
    pub fn type_alias_item(&mut self, name: &str, generics: u32, ty: PTy) -> ItemKey {
        let k = self.key(name);
        self.type_aliases.push((k, generics, ty));
        self.use_path(name, Def::Alias(k));
        k
    }

    /// A return-position `impl Trait` occurrence's key (the front end's: the function's key and
    /// the occurrence's index), its bounds set by [`Fx::set_opaque_bounds`].
    pub fn opaque_key(&mut self, name: &str) -> ItemKey {
        let k = self.key(name);
        self.opaques.push((k, Vec::new()));
        k
    }

    /// The bounds of opaque `k`, each with `Self` the opaque type over the generics in scope.
    pub fn set_opaque_bounds(&mut self, k: ItemKey, bounds: Vec<PClause>) {
        if let Some(row) = self.opaques.iter_mut().find(|(o, _)| *o == k) {
            row.1 = bounds;
        }
    }

    /// The item bounds of `trait_`'s associated type `name` (`type A: Bound;`), each with
    /// `Self` the alias `<Self as trait_<..>>::name` over the trait's parameters; the implied
    /// `Sized` is written by the caller (a type declared `?Sized` has none). Answered as the
    /// predicates of the associated type's own key (`AssocTyDef::item`), as the front end
    /// answers them (blaze-ladder front2/heads.rs `trait_members`).
    pub fn set_assoc_bounds(&mut self, trait_: ItemKey, name: &str, bounds: Vec<PClause>) {
        let item = ItemKey(crate::infer::assoc_def(trait_, Name::of(name)));
        match self.opaques.iter_mut().find(|(o, _)| *o == item) {
            Some(row) => row.1 = bounds,
            None => self.opaques.push((item, bounds)),
        }
    }

    fn key(&mut self, name: &str) -> ItemKey {
        self.next += 1;
        let k = ItemKey(self.next);
        self.names.push((k, String::from(name)));
        k
    }

    /// The name an item was declared with.
    pub fn name_of(&self, k: ItemKey) -> &str {
        self.names.iter().find(|(x, _)| *x == k).map_or("?", |(_, n)| n.as_str())
    }

    // Types in the world's table.

    pub fn ty(&mut self, n: PNode) -> PTy {
        match self.t.intern(n) {
            Ok(ty) => ty,
            Err(error) => panic!("intern fixture type {n:?}: {error:?}"),
        }
    }

    pub fn list(&mut self, ts: &[PTy]) -> List {
        match self.t.intern_list(ts) {
            Ok(list) => list,
            Err(error) => panic!("intern fixture type list {ts:?}: {error:?}"),
        }
    }

    pub fn param(&mut self, i: u32) -> PTy {
        self.ty(PNode::Param(i))
    }

    pub fn unit(&mut self) -> PTy {
        self.ty(PNode::Tuple(List::EMPTY))
    }

    pub fn never(&mut self) -> PTy {
        self.ty(PNode::Never)
    }

    pub fn u8(&mut self) -> PTy {
        self.ty(PNode::Uint(UintTy::U8))
    }

    /// `[elem; n]`.
    pub fn array(&mut self, elem: PTy, n: u64) -> PTy {
        match self.t.array_n(elem, n) {
            Ok(ty) => ty,
            Err(error) => panic!("intern fixture array of length {n}: {error:?}"),
        }
    }

    pub fn u16(&mut self) -> PTy {
        self.ty(PNode::Uint(UintTy::U16))
    }

    pub fn u32(&mut self) -> PTy {
        self.ty(PNode::Uint(UintTy::U32))
    }

    pub fn usize(&mut self) -> PTy {
        self.ty(PNode::Uint(UintTy::Usize))
    }

    pub fn r(&mut self, m: Mutbl, t: PTy) -> PTy {
        self.ty(PNode::Ref(m, t))
    }

    pub fn adt(&mut self, k: ItemKey, args: &[PTy]) -> PTy {
        let l = self.list(args);
        self.ty(PNode::Adt(k, l))
    }

    pub fn tuple(&mut self, ts: &[PTy]) -> PTy {
        let l = self.list(ts);
        self.ty(PNode::Tuple(l))
    }

    /// A closed structural record `{ a: A, b: B }` (fields sorted canonically by name bytes).
    pub fn record(&mut self, fields: &[(&str, PTy)]) -> PTy {
        let alloc = self.t.alloc();
        let mut sorted = blaze_own::Vec::with_capacity_in(fields.len(), alloc);
        sorted.extend_from_slice(fields);
        sorted.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
        let mut names = blaze_own::Vec::with_capacity_in(sorted.len(), alloc);
        let mut tys = blaze_own::Vec::with_capacity_in(sorted.len(), alloc);
        for &(n, t) in sorted.iter() {
            names.push(Name::of(n));
            tys.push(t);
        }
        let schema = crate::ids::RecordSchema::of_sorted_names(&names);
        assert!(self.t.register_record_schema(schema, &names).is_ok());
        let l = self.list(&tys);
        self.ty(PNode::Record(schema, l))
    }

    /// An open row-polymorphic record `{ a: A, b: B, ..tail }` (explicit fields sorted canonically,
    /// `tail` stored as the final element of the field list).
    pub fn open_record(&mut self, fields: &[(&str, PTy)], tail: PTy) -> PTy {
        let alloc = self.t.alloc();
        let mut sorted = blaze_own::Vec::with_capacity_in(fields.len(), alloc);
        sorted.extend_from_slice(fields);
        sorted.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
        let mut names = blaze_own::Vec::with_capacity_in(sorted.len(), alloc);
        let mut tys = blaze_own::Vec::with_capacity_in(sorted.len() + 1, alloc);
        for &(n, t) in sorted.iter() {
            names.push(Name::of(n));
            tys.push(t);
        }
        tys.push(tail);
        let schema = crate::ids::RecordSchema::of_open_sorted_names(&names);
        assert!(self.t.register_record_schema(schema, &names).is_ok());
        let l = self.list(&tys);
        self.ty(PNode::Record(schema, l))
    }

    /// A row-polymorphism `where row: Lacks<field>` predicate.
    pub fn row_lacks(&mut self, row: PTy, field: &str) -> PClause {
        PClause::RowLacks { row, field: Name::of(field) }
    }

    /// `<args[0] as trait_<args[1..]>>::name`.
    /// Makes `trait_`'s associated type `name` generic with `own` type and const parameters of
    /// its own (`type Out<T>;` is 1): a projection then lists them after the trait's
    /// arguments, and an impl's value names them as `Param(impl generics + i)`.
    pub fn set_assoc_generics(&mut self, trait_: ItemKey, name: &str, own: u32) {
        let item = ItemKey(crate::infer::assoc_def(trait_, Name::of(name)));
        match self.assoc_generics.iter_mut().find(|(k, _)| *k == item) {
            Some(row) => row.1 = own,
            None => self.assoc_generics.push((item, own)),
        }
    }

    pub fn alias(&mut self, trait_: ItemKey, name: &str, args: &[PTy]) -> PTy {
        let args = self.list(args);
        self.ty(PNode::Alias { trait_, name: Name::of(name), args })
    }

    pub fn bound(&mut self, trait_: ItemKey, args: &[PTy]) -> PClause {
        PClause::Trait { trait_, args: self.list(args) }
    }

    pub fn proj(&mut self, trait_: ItemKey, args: &[PTy], name: &str, term: PTy) -> PClause {
        PClause::Projection { trait_, args: self.list(args), name: Name::of(name), term }
    }

    // Items.

    /// A struct with named fields (generics `generics`), its name a path in scope.
    pub fn strukt(&mut self, name: &str, generics: u32, fields: &[(&str, PTy)]) -> ItemKey {
        let key = self.key(name);
        let fields: Vec<Field> = fields.iter().map(|&(n, ty)| Field { name: Name::of(n), ty }).collect();
        let v = Variant { key, name: Name::of(name), ctor: CtorKind::Braces, is_cold: false, fields: List { start: 0, len: ordinal(fields.len()) } };
        self.adts.push(AdtRow { key, kind: AdtKind::Struct, generics, variants: Vec::from([v]), fields });
        self.paths.push((Vec::from([Name::of(name)]), Def::Adt(key)));
        key
    }

    pub fn union_(&mut self, name: &str, fields: &[(&str, PTy)]) -> ItemKey {
        let key = self.strukt(name, 0, fields);
        let Some(row) = self.adts.last_mut() else { panic!("missing new union {name}") };
        row.kind = AdtKind::Union;
        key
    }

    /// Replaces the fields of a previously created struct (enabling self-referential / recursive
    /// struct fixtures such as `struct Node<'a> { next: &'a Node<'a> }`).
    pub fn set_struct_fields(&mut self, key: ItemKey, fields: &[(&str, PTy)]) {
        if let Some(row) = self.adts.iter_mut().find(|a| a.key == key) {
            let mut len = 0u32;
            row.fields = fields
                .iter()
                .map(|&(n, ty)| {
                    len = len.saturating_add(1);
                    Field { name: Name::of(n), ty }
                })
                .collect();
            if let Some(v) = row.variants.first_mut() {
                v.fields = List { start: 0, len };
            }
        }
    }

    /// A unit struct (`fields` empty) or a tuple struct (generics `generics`); NO path is put
    /// in scope for it (a caller names it with [`Fx::use_path`], in the namespace its case
    /// needs). A tuple struct's ctor is a fn of its own key, printed as the struct's name
    /// (`fn_sig`: the struct's generics as its own, the fields as inputs, the struct as
    /// output), as [`Fx::enum_`] makes a tuple variant's. Returns the struct's key.
    pub fn tuple_strukt(&mut self, name: &str, generics: u32, tys: &[PTy]) -> ItemKey {
        let key = self.key(name);
        let params: Vec<PTy> = (0..generics).map(|i| self.param(i)).collect();
        let self_ty = self.adt(key, &params);
        let fields: Vec<Field> = tys.iter().enumerate().map(|(j, &ty)| Field { name: Name::of_index(ordinal(j)), ty }).collect();
        let ctor = if tys.is_empty() { CtorKind::Unit } else { CtorKind::Tuple };
        let vkey = match ctor {
            CtorKind::Tuple => self.key(name),
            CtorKind::Braces | CtorKind::Unit => key,
        };
        if ctor == CtorKind::Tuple {
            let mut clauses = Vec::new();
            self.implied_sized(0, generics, &mut clauses);
            self.fns.push(FnRow {
                fn_mode: crate::FnMode::Exec,
                key: vkey,
                name: Name::of(name),
                container: None,
                parent: 0,
                own: generics,
                anon: 0,
                self_param: false,
                header: FnPtrHeader::RUST,
                inputs: tys.to_vec(),
                output: self_ty,
                clauses,
            });
        }
        let v = Variant { key: vkey, name: Name::of(name), ctor, is_cold: false, fields: List { start: 0, len: ordinal(fields.len()) } };
        self.adts.push(AdtRow { key, kind: AdtKind::Struct, generics, variants: Vec::from([v]), fields });
        key
    }

    /// An enum of tuple and unit variants (`(name, field types)`; no fields is a unit
    /// variant), its name a path in scope and each variant `Enum::Variant`. Each tuple
    /// variant's ctor is a fn (`fn_sig`: the enum's generics as its own, the fields as inputs,
    /// the enum as output). Returns the enum and its variants' keys.
    pub fn enum_(&mut self, name: &str, generics: u32, variants: &[(&str, &[PTy])]) -> (ItemKey, Vec<ItemKey>) {
        let key = self.key(name);
        let params: Vec<PTy> = (0..generics).map(|i| self.param(i)).collect();
        let self_ty = self.adt(key, &params);
        let mut vs = Vec::new();
        let mut fields = Vec::new();
        let mut keys = Vec::new();
        for (i, &(vname, tys)) in variants.iter().enumerate() {
            let vkey = self.key(&format!("{name}::{vname}"));
            let start = ordinal(fields.len());
            for (j, &ty) in tys.iter().enumerate() {
                fields.push(Field { name: Name::of_index(ordinal(j)), ty });
            }
            let ctor = if tys.is_empty() { CtorKind::Unit } else { CtorKind::Tuple };
            vs.push(Variant { key: vkey, name: Name::of(vname), ctor, is_cold: false, fields: List { start, len: ordinal(tys.len()) } });
            if !tys.is_empty() {
                let mut clauses = Vec::new();
                self.implied_sized(0, generics, &mut clauses);
                self.fns.push(FnRow { fn_mode: crate::FnMode::Exec, key: vkey, name: Name::of(vname), container: None, parent: 0, own: generics, anon: 0, self_param: false,
                header: FnPtrHeader::RUST,
                inputs: tys.to_vec(),
                output: self_ty,
                clauses, });
            }
            let def = Def::Ctor { adt: key, variant: ordinal(i), kind: ctor };
            self.paths.push((Vec::from([Name::of(name), Name::of(vname)]), def));
            keys.push(vkey);
        }
        self.adts.push(AdtRow { key, kind: AdtKind::Enum, generics, variants: vs, fields });
        self.paths.push((Vec::from([Name::of(name)]), Def::Adt(key)));
        (key, keys)
    }

    /// An enum supporting unit, tuple, and struct variants (`(name, ctor_kind, &[(field_name, ty)])`).
    pub fn enum_full(&mut self, name: &str, generics: u32, variants: &[(&str, CtorKind, &[(&str, PTy)])]) -> (ItemKey, Vec<ItemKey>) {
        let key = self.key(name);
        let params: Vec<PTy> = (0..generics).map(|i| self.param(i)).collect();
        let self_ty = self.adt(key, &params);
        let mut vs = Vec::new();
        let mut fields = Vec::new();
        let mut keys = Vec::new();
        for (i, &(vname, ctor, fs)) in variants.iter().enumerate() {
            let vkey = self.key(&format!("{name}::{vname}"));
            let start = ordinal(fields.len());
            for &(fname, ty) in fs {
                fields.push(Field { name: Name::of(fname), ty });
            }
            vs.push(Variant { key: vkey, name: Name::of(vname), ctor, is_cold: false, fields: List { start, len: ordinal(fs.len()) } });
            if ctor == CtorKind::Tuple {
                let mut clauses = Vec::new();
                self.implied_sized(0, generics, &mut clauses);
                self.fns.push(FnRow {
                    fn_mode: crate::FnMode::Exec,
                    key: vkey,
                    name: Name::of(vname),
                    container: None,
                    parent: 0,
                    own: generics,
                    anon: 0,
                    self_param: false,
                    header: FnPtrHeader::RUST,
                    inputs: fs.iter().map(|&(_, t)| t).collect(),
                    output: self_ty,
                    clauses,
                });
            }
            let def = Def::Ctor { adt: key, variant: ordinal(i), kind: ctor };
            self.paths.push((Vec::from([Name::of(name), Name::of(vname)]), def));
            keys.push(vkey);
        }
        self.adts.push(AdtRow { key, kind: AdtKind::Enum, generics, variants: vs, fields });
        self.paths.push((Vec::from([Name::of(name)]), Def::Adt(key)));
        (key, keys)
    }

    /// The core Option constructors and the signature linking Option to Result.
    pub fn option_with_ok_or(&mut self, result: ItemKey, omit: Option<LangItem>) -> ItemKey {
        let t = self.param(0);
        let e = self.param(1);
        let (option, _) = self.enum_("Option", 1, &[("Some", &[t]), ("None", &[])]);
        if omit != Some(LangItem::OptionSome) {
            self.lang_def(LangItem::OptionSome, Def::Ctor { adt: option, variant: 0, kind: CtorKind::Tuple });
        }
        if omit != Some(LangItem::OptionNone) {
            self.lang_def(LangItem::OptionNone, Def::Ctor { adt: option, variant: 1, kind: CtorKind::Unit });
        }
        let receiver = self.adt(option, &[t]);
        let output = self.adt(result, &[t, e]);
        let imp = self.imp("impl<T> Option<T>", 1, receiver, None, &[], Vec::new());
        self.impl_fn_own(imp, "ok_or", true, 1, &[receiver, e], output, Vec::new());
        option
    }

    /// `use path::name;`: `name` alone resolves to `def`.
    pub fn use_path(&mut self, name: &str, def: Def) {
        self.paths.push((Vec::from([Name::of(name)]), def));
    }

    /// Makes `def` the definition a desugaring's path to `l` names.
    pub fn lang_def(&mut self, l: LangItem, def: Def) {
        if matches!(l, LangItem::OptionSome | LangItem::OptionNone)
            && let Def::Ctor { adt, variant, .. } = def
            && let Some(row) = self.adts.iter().find(|row| row.key == adt)
            && let Some(ctor) = row.variants.get(crate::u32_to_usize(variant))
        {
            self.lang(l, ctor.key);
        } else if let (LangItem::TryTraitBranch, Def::Fn(branch)) = (l, def) {
            self.lang(l, branch);
        }
        self.lang_paths.push((l, def));
    }

    /// A trait with `generics` parameters (`Self` included), its supertraits (over `Self` as
    /// `Param(0)`) and its associated types.
    pub fn tr(&mut self, name: &str, generics: u32, supers: Vec<PClause>, assoc: &[&str]) -> ItemKey {
        let key = self.key(name);
        let dyn_members = assoc
            .iter()
            .map(|&n| crate::dyn_compat::MemberFacts { name: Name::of(n), shape: crate::dyn_compat::MemberShape::Type { generic: false } })
            .collect();
        let assoc = assoc.iter().map(|&n| AssocTyDef { name: Name::of(n), item: ItemKey(crate::infer::assoc_def(key, Name::of(n))), default: None }).collect();
        let mut defaults = Vec::new();
        defaults.resize(crate::u32_to_usize(generics.saturating_sub(1)), None);
        self.traits.push(TraitRow { key, generics, lang: None, auto: false, flags: TraitFlags::default(), supers, assoc, dyn_members, defaults });
        self.paths.push((Vec::from([Name::of(name)]), Def::Trait(key)));
        key
    }

    /// Sets `trait_`'s supertraits: for a trait whose supertrait names its own projection
    /// (`trait Try: FromResidual<<Self as Try>::Residual>`), made after the trait.
    pub fn set_supers(&mut self, trait_: ItemKey, supers: Vec<PClause>) {
        if let Some(t) = self.traits.iter_mut().find(|t| t.key == trait_) {
            t.supers = supers;
        }
    }

    /// Sets `trait_`'s parameter defaults after `Self` (`Self` as `Param(0)`): one per
    /// parameter, `None` where it has none (`trait Cmp<Rhs = Self>`: `&[Some(param(0))]`).
    pub fn trait_defaults(&mut self, trait_: ItemKey, defaults: &[Option<PTy>]) {
        if let Some(t) = self.traits.iter_mut().find(|t| t.key == trait_) {
            t.defaults = defaults.to_vec();
        }
    }

    /// Makes `trait_` an `auto trait`.
    pub fn auto(&mut self, k: ItemKey) {
        if let Some(t) = self.traits.iter_mut().find(|t| t.key == k) {
            t.auto = true;
        }
    }

    /// Marks `trait_` as `#[blaze::coherent]` (`TraitFlags::COHERENT`).
    pub fn coherent(&mut self, k: ItemKey) {
        if let Some(t) = self.traits.iter_mut().find(|t| t.key == k) {
            t.flags.0 |= TraitFlags::COHERENT;
        }
    }

    /// Sets a default type on associated type `assoc_name` of `trait_`.
    pub fn set_assoc_default(&mut self, trait_: ItemKey, assoc_name: &str, default: PTy) {
        let name = Name::of(assoc_name);
        let Some(t) = self.traits.iter_mut().find(|t| t.key == trait_) else { return };
        if let Some(a) = t.assoc.iter_mut().find(|a| a.name == name) {
            a.default = Some(default);
        }
    }

    /// The item declared as `name` (the first one).
    pub fn key_of(&self, name: &str) -> ItemKey {
        let Some(&(key, _)) = self.names.iter().find(|(_, n)| n == name) else {
            panic!("no fixture item named {name}");
        };
        key
    }

    /// Marks `trait_` as the lang item `l`.
    pub fn lang(&mut self, l: LangItem, k: ItemKey) {
        if let Some(t) = self.traits.iter_mut().find(|t| t.key == k) {
            t.lang = Some(l);
        }
        self.lang.push((l, k));
    }

    /// Brings `trait_` into scope for method calls.
    pub fn use_trait(&mut self, k: ItemKey) {
        self.in_scope.push(k);
        self.in_scope.sort();
    }

    /// A free fn: `own` generics, inputs, output, where-clauses (each own parameter's implied
    /// `Sized` is added when the world has `Sized`).
    pub fn func(&mut self, name: &str, own: u32, inputs: &[PTy], output: PTy, mut clauses: Vec<PClause>) -> ItemKey {
        let key = self.key(name);
        self.implied_sized(0, own, &mut clauses);
        self.fns.push(FnRow { fn_mode: crate::FnMode::Exec, key, name: Name::of(name), container: None, parent: 0, own, anon: 0, self_param: false,
        header: FnPtrHeader::RUST,
        inputs: inputs.to_vec(),
        output,
        clauses, });
        self.paths.push((Vec::from([Name::of(name)]), Def::Fn(key)));
        key
    }

    pub fn set_fn_mode(&mut self, key: ItemKey, mode: crate::FnMode) {
        self.fn_row_mut(key).fn_mode = mode;
    }

    fn implied_sized(&mut self, from: u32, to: u32, clauses: &mut Vec<PClause>) {
        if let Some(&(_, sized)) = self.lang.iter().find(|(l, _)| *l == LangItem::Sized) {
            for i in from..from + to {
                let p = self.param(i);
                let c = self.bound(sized, &[p]);
                clauses.push(c);
            }
        }
    }

    /// A method of trait `tr` (its parameters first, `Self` as `Param(0)`); its predicates are
    /// `Self: Trait<..>` and its own.
    pub fn trait_fn(&mut self, tr: ItemKey, name: &str, self_param: bool, inputs: &[PTy], output: PTy) -> ItemKey {
        self.trait_fn_own(tr, name, self_param, 0, inputs, output, Vec::new())
    }

    /// [`Fx::trait_fn`] with `own` generics of its own (after the trait's) and their
    /// where-clauses as given: no implied `Sized` is added, so a parameter without a `Sized`
    /// clause is `?Sized`.
    pub fn trait_fn_own(
        &mut self,
        tr: ItemKey,
        name: &str,
        self_param: bool,
        own: u32,
        inputs: &[PTy],
        output: PTy,
        own_clauses: Vec<PClause>,
    ) -> ItemKey {
        let key = self.key(name);
        let generics = self.traits.iter().find(|t| t.key == tr).map_or(1, |t| t.generics);
        let ps: Vec<PTy> = (0..generics).map(|i| self.param(i)).collect();
        let me = self.bound(tr, &ps);
        let facts = self.fn_facts(self_param, own, inputs, output, &own_clauses);
        if let Some(t) = self.traits.iter_mut().find(|t| t.key == tr) {
            t.dyn_members.push(crate::dyn_compat::MemberFacts { name: Name::of(name), shape: crate::dyn_compat::MemberShape::Fn(facts) });
        }
        let mut clauses = Vec::from([me]);
        clauses.extend(own_clauses);
        self.fns.push(FnRow { fn_mode: crate::FnMode::Exec, key, name: Name::of(name), container: Some(tr), parent: generics, own, anon: 0, self_param,
        header: FnPtrHeader::RUST,
        inputs: inputs.to_vec(),
        output,
        clauses, });
        key
    }

    /// A trait fn's dyn-compatibility facts from how it was made: the receiver from `inputs[0]`
    /// (`Self`, `&Self`, `&mut Self`, `Box<Self>` once `Box` is the `owned_box` lang item;
    /// anything else is `Other`), `Self` anywhere after it (a
    /// projection's self type counts too: no case here writes one), and an own `Self: Sized`.
    fn fn_facts(&mut self, self_param: bool, own: u32, inputs: &[PTy], output: PTy, own_clauses: &[PClause]) -> crate::dyn_compat::FnFacts {
        use crate::dyn_compat::Receiver;
        let view = self.t.view();
        let is_self = |t: PTy| view.node(t).is_ok_and(|n| n == PNode::Param(0));
        let owned_box = self.lang.iter().find(|(l, _)| *l == LangItem::OwnedBox).map(|&(_, k)| k);
        let receiver = match (self_param, inputs.first().map(|&t| view.node(t))) {
            (false, _) => Receiver::Absent,
            (true, Some(Ok(PNode::Param(0)))) => Receiver::Value,
            (true, Some(Ok(PNode::Ref(Mutbl::Not, p)))) if is_self(p) => Receiver::Ref,
            (true, Some(Ok(PNode::Ref(Mutbl::Mut, p)))) if is_self(p) => Receiver::RefMut,
            // `self: Box<Self>`, with `Box` the `owned_box` lang ADT.
            (true, Some(Ok(PNode::Adt(k, l))))
                if Some(k) == owned_box && view.list(l).is_ok_and(|a| a.first().is_some_and(|&t| is_self(t))) =>
            {
                Receiver::Box
            }
            (true, _) => Receiver::Other,
        };
        let mut rest: Vec<PTy> = inputs.get(usize::from(self_param)..).unwrap_or(&[]).to_vec();
        rest.push(output);
        // `Self::X` (an alias whose self type is `Self`) is a projection, not `Self`: rustc's
        // `contains_illegal_self_type_reference` passes it, as front2's dyn_ty.rs does. The walk
        // stops at such an alias and tests every other node.
        let mut self_outside_receiver = false;
        let mut kids: blaze_own::Vec<PTy, Alloc<'_>> = blaze_own::Vec::new_in(blaze_own::testing::heap().alloc());
        while let Some(t) = rest.pop() {
            let n = match view.node(t) {
                Ok(node) => node,
                Err(error) => panic!("read fixture type {t:?}: {error:?}"),
            };
            if n == PNode::Param(0) {
                self_outside_receiver = true;
                break;
            }
            if let PNode::Alias { args, .. } = n {
                let inputs = match view.list(args) {
                    Ok(inputs) => inputs,
                    Err(error) => panic!("read fixture alias arguments {args:?}: {error:?}"),
                };
                if inputs.first().is_some_and(|&s| is_self(s)) {
                    continue;
                }
            }
            kids.clear();
            if let Err(error) = crate::machine::children(n, view, &mut kids) {
                panic!("read children of fixture type {t:?}: {error:?}");
            }
            rest.extend_from_slice(&kids);
        }
        let where_self_sized = match self.lang.iter().find(|(l, _)| *l == LangItem::Sized) {
            Some(&(_, sized)) => {
                let p0 = self.param(0);
                let c = self.bound(sized, &[p0]);
                own_clauses.contains(&c)
            }
            None => false,
        };
        crate::dyn_compat::FnFacts {
            receiver,
            own_non_lifetime_params: own,
            where_self_sized,
            is_async: false,
            opaque_return: false,
            self_outside_receiver,
        }
    }

    /// Adds a member's facts to trait `tr` (an associated const, an `async fn`, ..).
    pub fn trait_member(&mut self, tr: ItemKey, m: crate::dyn_compat::MemberFacts) {
        let Some(row) = self.traits.iter_mut().find(|t| t.key == tr) else {
            panic!("unknown fixture trait {tr:?}");
        };
        row.dyn_members.push(m);
    }

    /// Gives fn `f` the header `h`: `unsafe fn`, `extern "C" fn`.
    pub fn set_header(&mut self, f: ItemKey, h: FnPtrHeader) {
        self.fn_row_mut(f).header = h;
    }

    /// Makes the last `n` of fn `f`'s own parameters anonymous: `fn f<T>(a: T, b: impl Show)`
    /// has one declared and one anonymous parameter.
    pub fn anon_params(&mut self, f: ItemKey, n: u32) {
        let row = self.fn_row_mut(f);
        assert!(n <= row.own, "more anonymous parameters than own ones");
        row.anon = n;
    }

    /// Drops the implied `Param(i): Sized` of free fn `f`: `fn f<T: ?Sized>`.
    pub fn unsized_fn_param(&mut self, f: ItemKey, i: u32) {
        let Some(&(_, sized)) = self.lang.iter().find(|(l, _)| *l == LangItem::Sized) else { return };
        let p = self.param(i);
        let c = self.bound(sized, &[p]);
        self.fn_row_mut(f).clauses.retain(|x| *x != c);
    }

    /// The world's answers to `adt` and `fn_sig`, for a consumer outside the checker that
    /// builds checked bodies (blaze-build's trait-object tests). Call after `finish`.
    pub fn adt_of(&self, item: ItemKey) -> Option<Adt<'_>> {
        self.adt_row(item).map(|a| Adt { kind: a.kind, generics: a.generics, variants: &a.variants, fields: &a.fields, types: self.t.view() })
    }

    #[cfg(test)]
    pub(crate) fn set_param_defaults(&mut self, item: ItemKey, flags: &[bool]) {
        self.param_defaults.insert(item, flags.to_vec());
    }

    pub fn set_param_names(&mut self, item: ItemKey, names: &[Option<Name>]) {
        self.param_positional_opt_out.remove(&item);
        self.param_names.insert(item, names.to_vec());
    }

    pub fn set_param_positional_opt_out(&mut self, item: ItemKey, flags: &[bool]) {
        self.param_positional_opt_out.insert(item, flags.to_vec());
    }

    pub fn set_param_name_texts(&mut self, item: ItemKey, names: &[Option<&str>]) {
        let (keys, flags) = names.iter().map(|&name| (
            name.map(|text| Name::of(crate::named_args::parameter_text(text))),
            name.is_some_and(crate::named_args::is_positional_opt_out_name),
        )).unzip();
        self.param_names.insert(item, keys);
        self.param_positional_opt_out.insert(item, flags);
    }

    pub fn set_effect_row(&mut self, item: ItemKey, row: EffectRow) {
        self.effect_rows.insert(item, row);
    }

    pub fn set_tracks_effect_rows(&mut self, tracks: bool) {
        self.tracks_effect_rows = tracks;
    }

    pub fn set_tracks_using_caps(&mut self, tracks: bool) {
        self.tracks_using_caps = tracks;
    }

    pub fn set_using_caps(&mut self, item: ItemKey, caps: ConstUsingCaps) {
        self.using_caps.insert(item, caps);
    }

    /// An explicitly empty slice declares `using {}`. Omitting this setter leaves it implicit.
    pub fn set_using_params(&mut self, item: ItemKey, params: &[crate::world::UsingParam]) {
        self.fn_using.insert(item, params.to_vec());
    }

    pub fn set_return_region(&mut self, item: ItemKey, name: &str) {
        self.fn_return_region.push((item, Name::of(name)));
    }

    fn return_region_of(&self, item: ItemKey) -> Option<Name> {
        self.fn_return_region.iter().find(|(k, _)| *k == item).map(|&(_, n)| n)
    }

    pub fn sig_of(&self, item: ItemKey) -> Option<FnSig<'_>> {
        let capabilities = self.fn_using.get(&item);
        self.fn_row(item).map(|f| FnSig { fn_mode: f.fn_mode, parent_count: f.parent, own_count: f.own, declared_count: f.own - f.anon, self_param: f.self_param,
        header: f.header,
        c_variadic: false,
        legacy_const_generics: self.legacy_of(item),
        using_params: capabilities.map_or(&[], Vec::as_slice),
        explicit_empty_using: capabilities.is_some_and(Vec::is_empty),
        return_region: self.return_region_of(item),
        return_regions: &[],
        param_regions: &[],
        param_views: self.param_views_of(item),
        inputs: &f.inputs,
        output: f.output,
        types: self.t.view(), })
    }

    /// Drops the implied `Param(i): Sized` of impl `imp`: `impl<T: ?Sized>`. Call before the
    /// impl's fns, which copy its clauses.
    pub fn unsized_param(&mut self, imp: ItemKey, i: u32) {
        let Some(&(_, sized)) = self.lang.iter().find(|(l, _)| *l == LangItem::Sized) else { return };
        let p = self.param(i);
        let c = self.bound(sized, &[p]);
        self.impl_row_mut(imp).clauses.retain(|x| *x != c);
    }

    /// An impl: `generics`, self type, the trait and its arguments after `Self` (or an inherent
    /// impl), associated types, where-clauses (with the implied `Sized` of its parameters).
    pub fn imp(
        &mut self,
        label: &str,
        generics: u32,
        self_ty: PTy,
        trait_: Option<(ItemKey, &[PTy])>,
        assoc: &[(&str, PTy)],
        mut clauses: Vec<PClause>,
    ) -> ItemKey {
        let key = self.key(label);
        self.implied_sized(0, generics, &mut clauses);
        let (tr, trait_args) = match trait_ {
            Some((t, a)) => {
                let mut with_self = Vec::with_capacity(a.len() + 1);
                with_self.push(self_ty);
                with_self.extend_from_slice(a);
                let with_self = self.list(&with_self);
                let args = match ArgsAfterSelf::split(self.t.view(), with_self, self_ty) {
                    Ok(args) => args,
                    Err(error) => panic!("invalid Self argument for fixture trait {t:?}: {error:?}"),
                };
                (Some(t), args)
            }
            None => (None, ArgsAfterSelf::NONE),
        };
        let assoc = assoc.iter().map(|&(n, t)| (Name::of(n), t)).collect();
        self.impls.push(ImplRow { key, generics, self_ty, trait_: tr, trait_args, assoc, clauses, polarity: crate::world::ImplPolarity::Positive });
        key
    }

    /// Remove an impl before replacing it and rebuilding the fixture indexes.
    #[cfg(test)]
    pub(crate) fn remove_impl(&mut self, imp: ItemKey) {
        self.impls.retain(|row| row.key != imp);
    }

    /// Makes impl `imp` negative (`impl !Trait for T`) or a reservation, as its `!` or
    /// `#[rustc_reservation_impl]` says in the source.
    pub fn set_polarity(&mut self, imp: ItemKey, polarity: crate::world::ImplPolarity) {
        self.impl_row_mut(imp).polarity = polarity;
    }

    /// Makes impl `imp`'s header answer its trait's arguments with `Self` first: the front
    /// end's old mistake, for the test that the checker refuses it by name.
    pub fn answer_self_first(&mut self, imp: ItemKey) {
        let row = self.impl_row_mut(imp);
        let (self_ty, rest) = (row.self_ty, row.trait_args.list());
        let mut with_self = Vec::with_capacity(crate::u32_to_usize(rest.len) + 1);
        with_self.push(self_ty);
        match self.t.view().list(rest) {
            Ok(args) => with_self.extend_from_slice(args),
            Err(error) => panic!("read arguments of fixture impl {imp:?}: {error:?}"),
        }
        let wrong = ArgsAfterSelf::unchecked(self.list(&with_self));
        self.impl_row_mut(imp).trait_args = wrong;
    }

    /// A method of impl `imp` (the impl's parameters first); its predicates are the impl's.
    pub fn impl_fn(&mut self, imp: ItemKey, name: &str, self_param: bool, inputs: &[PTy], output: PTy) -> ItemKey {
        self.impl_fn_own(imp, name, self_param, 0, inputs, output, Vec::new())
    }

    /// `const name: ty;` in the trait `tr` (core's `SizedTypeProperties::IS_ZST`): the world's
    /// `assoc_item(tr, name)` answers it as `AssocKind::Const`, its type the row's output.
    pub fn trait_const(&mut self, tr: ItemKey, name: &str, ty: PTy) -> ItemKey {
        let key = self.trait_fn_own(tr, name, false, 0, &[], ty, Vec::new());
        self.consts.insert(key);
        key
    }

    /// `const name: ty;` in the impl `imp` (core's `impl u32 { pub const MAX: Self = ..; }`).
    pub fn impl_const(&mut self, imp: ItemKey, name: &str, ty: PTy) -> ItemKey {
        let key = self.impl_fn_own(imp, name, false, 0, &[], ty, Vec::new());
        self.consts.insert(key);
        key
    }

    /// A free `const name: ty;` (bstd's `const HELD: usize = 1024;`): a path to it is
    /// `Def::Const`, its type the signature's output.
    pub fn konst(&mut self, name: &str, ty: PTy) -> ItemKey {
        let key = self.func(name, 0, &[], ty, Vec::new());
        if let Some(row) = self.paths.iter_mut().rev().find(|(_, d)| *d == Def::Fn(key)) {
            row.1 = Def::Const(key);
        }
        self.consts.insert(key);
        key
    }

    /// The associated-item kind of the fn row `f`.
    fn assoc_kind(&self, f: &FnRow) -> AssocKind {
        if self.consts.contains(&f.key) { AssocKind::Const } else { AssocKind::Fn { self_param: f.self_param } }
    }

    /// [`Fx::impl_fn`] with `own` generics of its own (after the impl's) and their
    /// where-clauses as given (no implied `Sized`, as [`Fx::trait_fn_own`]).
    pub fn impl_fn_own(
        &mut self,
        imp: ItemKey,
        name: &str,
        self_param: bool,
        own: u32,
        inputs: &[PTy],
        output: PTy,
        own_clauses: Vec<PClause>,
    ) -> ItemKey {
        let key = self.key(name);
        let row = self.impl_row_mut(imp);
        let (parent, mut clauses) = (row.generics, row.clauses.clone());
        clauses.extend(own_clauses);
        self.fns.push(FnRow { fn_mode: crate::FnMode::Exec, key, name: Name::of(name), container: Some(imp), parent, own, anon: 0, self_param,
        header: FnPtrHeader::RUST,
        inputs: inputs.to_vec(),
        output,
        clauses, });
        key
    }

    /// Builds the impl buckets and the inherent index; call after the last item.
    pub fn finish(&mut self) {
        self.buckets.clear();
        self.inherent.clear();
        self.ix.clear();
        self.members.clear();
        self.path_ix.clear();
        for (p, d) in &self.paths {
            self.path_ix.entry(p.clone()).or_insert(*d);
        }
        for (i, f) in self.fns.iter().enumerate() {
            self.ix.insert(f.key, i);
            if let Some(c) = f.container {
                self.members.entry((c, f.name)).or_insert(i);
            }
        }
        for (i, a) in self.adts.iter().enumerate() {
            self.ix.insert(a.key, i);
        }
        for (i, t) in self.traits.iter().enumerate() {
            self.ix.insert(t.key, i);
        }
        for (i, r) in self.impls.iter().enumerate() {
            self.ix.insert(r.key, i);
        }
        let view = self.t.view();
        let mut rows: Vec<(ItemKey, Option<ItemKey>, Option<Shape>)> = Vec::new();
        for i in &self.impls {
            rows.push((i.key, i.trait_, shape_of(view, i.self_ty)));
        }
        rows.sort_by_key(|r| r.0);
        // Sorted row ordinals make each index slice follow item-key order.
        let mut builder = TraitImplIndexBuilder::new_in(blaze_own::testing::heap().alloc());
        let mut traits = HashMap::new();
        for (i, &(k, tr, shape)) in rows.iter().enumerate() {
            match (tr, shape) {
                (Some(tr), head) => {
                    let next = TraitId(ordinal(traits.len()));
                    let id = *traits.entry(tr).or_insert(next);
                    let imp = ImplId(ordinal(i));
                    if let Some(s) = head {
                        builder.insert(id, index_key(s), imp);
                        self.buckets.entry((tr, s)).or_default();
                    } else {
                        builder.insert_blanket(id, imp);
                    }
                }
                (None, Some(s)) => {
                    for f in self.fns.iter().filter(|f| f.container == Some(k)) {
                        let kind = if self.consts.contains(&f.key) { AssocKind::Const } else { AssocKind::Fn { self_param: f.self_param } };
                        self.inherent.entry((s, f.name)).or_default().push(AssocItem { container: k, item: f.key, kind });
                    }
                }
                (None, None) => panic!("an inherent impl on a parameter"),
            }
        }
        // World borrows a single ItemKey slice. Materialize it once, including query-only
        // families supplied by the index, and discard the temporary ordinal index.
        let index: TraitImplIndex<'_> = builder.build();
        let key = |id: &ImplId| rows[crate::u32_to_usize(id.0)].0;
        for (&(tr, s), keys) in &mut self.buckets {
            let hits = index.lookup(traits[&tr], index_key(s));
            keys.extend(hits.exact.iter().filter(|id| rows[crate::u32_to_usize(id.0)].2 == Some(s)).map(key));
            keys.extend(hits.blanket.iter().map(key));
        }
        for (tr, id) in traits {
            for s in [Shape::Param, Shape::AnyInt, Shape::AnyFloat] {
                let hits = index.lookup(id, index_key(s));
                if !hits.exact.is_empty() || (s == Shape::Param && !hits.blanket.is_empty()) {
                    self.buckets.insert((tr, s), hits.exact.iter().chain(hits.blanket).map(key).collect());
                }
            }
        }
    }

    // Builder mutations precede finish(), when the lookup index becomes available.
    fn fn_row_mut(&mut self, key: ItemKey) -> &mut FnRow {
        let Some(row) = self.fns.iter_mut().find(|row| row.key == key) else {
            panic!("unknown fixture fn {key:?}");
        };
        row
    }

    fn impl_row_mut(&mut self, key: ItemKey) -> &mut ImplRow {
        let Some(row) = self.impls.iter_mut().find(|row| row.key == key) else {
            panic!("unknown fixture impl {key:?}");
        };
        row
    }

    fn fn_row(&self, k: ItemKey) -> Option<&FnRow> {
        self.ix.get(&k).and_then(|&i| self.fns.get(i)).filter(|f| f.key == k)
    }

    fn impl_row(&self, k: ItemKey) -> Option<&ImplRow> {
        self.ix.get(&k).and_then(|&i| self.impls.get(i)).filter(|r| r.key == k)
    }

    fn adt_row(&self, k: ItemKey) -> Option<&AdtRow> {
        self.ix.get(&k).and_then(|&i| self.adts.get(i)).filter(|r| r.key == k)
    }

    fn trait_row(&self, k: ItemKey) -> Option<&TraitRow> {
        self.ix.get(&k).and_then(|&i| self.traits.get(i)).filter(|r| r.key == k)
    }
}

impl World for Fx {
    fn supports_variant_attrs(&self) -> bool {
        true
    }

    #[cfg(test)]
    fn obligation_cache(&self) -> Option<&crate::SharedObligationCache<'_>> {
        self.obligation_cache.as_ref()
    }

    #[cfg(test)]
    fn impl_scope_fingerprint(&self) -> Option<u128> {
        self.impl_scope
    }

    fn fn_sig(&self, _: Seal, item: ItemKey) -> Fetch<Option<FnSig<'_>>> {
        if self.withheld.contains(&crate::world::Question::FnSig(item)) {
            return Err(Missing);
        }
        Ok(self.sig_of(item))
    }

    fn fn_unsafe_hazards(&self, _: Seal, item: ItemKey) -> Fetch<Option<blaze_zir::UnsafeHazards>> {
        Ok(self.unsafe_hazards.get(&item).copied())
    }

    fn fn_param_names(&self, _: Seal, item: ItemKey) -> Fetch<Option<&[Option<Name>]>> {
        Ok(self.param_names.get(&item).map(Vec::as_slice))
    }

    fn fn_param_defaults(&self, _: Seal, item: ItemKey) -> Fetch<&[bool]> {
        Ok(self.param_defaults.get(&item).map_or(&[], Vec::as_slice))
    }

    fn fn_param_positional_opt_out(&self, _: Seal, item: ItemKey) -> Fetch<Option<&[bool]>> {
        Ok(self.param_positional_opt_out.get(&item).map(Vec::as_slice))
    }

    fn fn_param_callables(&self, _: Seal, item: ItemKey) -> Fetch<&[Option<crate::effect_row::Callable>]> {
        Ok(self.param_callables.get(&item).map_or(&[], Vec::as_slice))
    }

    fn tracks_effect_rows(&self, _: Seal) -> bool {
        self.tracks_effect_rows
    }

    fn fn_effect_row(&self, _: Seal, item: ItemKey) -> Fetch<Option<EffectRow>> {
        Ok(self.effect_rows.get(&item).copied())
    }

    fn tracks_using_caps(&self, _: Seal) -> bool {
        self.tracks_using_caps
    }

    fn fn_using_caps(&self, _: Seal, item: ItemKey) -> Fetch<Option<ConstUsingCaps>> {
        Ok(self.using_caps.get(&item).copied())
    }

    fn predicates(&self, _: Seal, item: ItemKey) -> Fetch<Predicates<'_>> {
        if self.withheld.contains(&crate::world::Question::Predicates(item)) {
            return Err(Missing);
        }
        let clauses: &[PClause] = if let Some(f) = self.fn_row(item) {
            &f.clauses
        } else if let Some(i) = self.impl_row(item) {
            &i.clauses
        } else if let Some((_, o)) = self.opaques.iter().find(|(k, _)| *k == item) {
            o
        } else if let Some(t) = self.traits.iter().find(|t| t.key == item) {
            &t.supers
        } else {
            &[]
        };
        Ok(Predicates { clauses, types: self.t.view(), regions: None })
    }

    fn adt(&self, _: Seal, item: ItemKey) -> Fetch<Option<Adt<'_>>> {
        if self.withheld.contains(&crate::world::Question::Adt(item)) {
            return Err(Missing);
        }
        Ok(self.adt_row(item).map(|a| Adt {
            kind: a.kind,
            generics: a.generics,
            variants: &a.variants,
            fields: &a.fields,
            types: self.t.view(),
        }))
    }

    fn field_defaults(&self, _: Seal, adt: ItemKey) -> Fetch<&[Option<ItemKey>]> {
        if self.withheld.contains(&crate::world::Question::FieldDefaults(adt)) {
            return Err(Missing);
        }
        Ok(self.field_defaults.get(&adt).map(Vec::as_slice).unwrap_or_default())
    }

    fn impls_of(&self, _: Seal, trait_: ItemKey, shape: Shape) -> Fetch<&[ItemKey]> {
        if let Some(v) = self.buckets.get(&(trait_, shape)) {
            return Ok(v);
        }
        Ok(self.buckets.get(&(trait_, Shape::Param)).map_or(&[], Vec::as_slice))
    }

    fn impl_header(&self, _: Seal, item: ItemKey) -> Fetch<Option<ImplHeader<'_>>> {
        Ok(self.impl_row(item).map(|i| ImplHeader {
                    generics: i.generics,
                    self_ty: i.self_ty,
                    trait_: i.trait_,
                    trait_args: i.trait_args,
                    assoc_types: &i.assoc,
                    types: self.t.view(),
                    polarity: i.polarity,
                    regions: None,
                }))
    }

    fn inherent(&self, _: Seal, shape: Shape, name: Name) -> Fetch<&[AssocItem]> {
        Ok(self.inherent.get(&(shape, name)).map(Vec::as_slice).unwrap_or_default())
    }

    fn assoc_item(&self, _: Seal, container: ItemKey, name: Name) -> Fetch<Option<AssocItem>> {
        if let Some(f) = self.members.get(&(container, name)).and_then(|&i| self.fns.get(i)) {
            return Ok(Some(AssocItem { container, item: f.key, kind: self.assoc_kind(f) }));
        }
        if let Some(t) = self.trait_row(container) {
            if let Some(a) = t.assoc.iter().find(|a| a.name == name) {
                return Ok(Some(AssocItem { container, item: a.item, kind: AssocKind::Type }));
            }
        }
        Ok(None)
    }

    fn traits_in_scope(&self, _: Seal, _: ScopeId) -> Fetch<&[ItemKey]> {
        Ok(&self.in_scope)
    }

    fn resolve_path(&self, _: Seal, _: ScopeId, _: PathIdx, segments: &[Name]) -> Fetch<crate::path_miss::PathAnswer> {
        // The longest prefix of `segments` that names an item; with none, not even the first
        // segment alone names one: the miss is the first segment's.
        for n in (1..=segments.len()).rev() {
            if let Some(&d) = self.path_ix.get(&segments[..n]) {
                return Ok(Ok(PathRes { def: d, consumed: ordinal(n) }));
            }
        }
        Ok(Err(crate::path_miss::PathMiss::FIRST))
    }

    fn lang_item(&self, _: Seal, item: LangItem) -> Fetch<Option<ItemKey>> {
        Ok(self.lang.iter().find(|(l, _)| *l == item).map(|&(_, k)| k))
    }

    fn lang_path(&self, _: Seal, item: LangItem) -> Fetch<Option<Def>> {
        Ok(self.lang_paths.iter().find(|(l, _)| *l == item).map(|&(_, d)| d))
    }

    fn const_(&self, _: Seal, item: ItemKey) -> Fetch<Option<()>> {
        Ok(self.consts.contains(&item).then_some(()))
    }

    fn const_value(&self, _: Seal, _: ItemKey) -> Fetch<Option<u64>> {
        Ok(None)
    }

    /// Visible unless [`Fx::hide_member`] hid it.
    fn member_visible(&self, _: Seal, container: ItemKey, name: Name) -> Fetch<bool> {
        Ok(!self.hidden_members.contains(&(container, name)))
    }

    fn same_crate(&self, _: Seal, caller: ItemKey, item: ItemKey) -> Fetch<bool> {
        if self.withheld.contains(&crate::world::Question::SameCrate(item)) {
            return Err(Missing);
        }
        Ok(self.foreign.contains(&caller) == self.foreign.contains(&item))
    }

    fn const_call(&self, _: Seal, caller: ItemKey, callee: ItemKey) -> Fetch<crate::world::ConstCallStatus> {
        use crate::world::ConstCallStatus;
        if self.withheld.contains(&crate::world::Question::ConstCall(callee)) {
            return Err(Missing);
        }
        // Tuple struct and tuple variant constructors are always const.
        if self.adts.iter().any(|a| a.variants.iter().any(|v| v.key == callee && v.ctor == CtorKind::Tuple)) {
            return Ok(ConstCallStatus::Allowed);
        }
        if self.non_const_fns.contains(&callee) || (self.const_strict && !self.const_fns.contains(&callee)) {
            return Ok(ConstCallStatus::NotConst);
        }
        if let Some(&(_, feat, implied)) = self.const_unstable.iter().find(|(k, _, _)| *k == callee) {
            let allows_owner = self.allow_const_fn_unstable.contains(&(caller, feat))
                || implied.is_some_and(|g| self.allow_const_fn_unstable.contains(&(caller, g)));
            let allows_crate = self.crate_features.contains(&feat)
                || implied.is_some_and(|g| self.crate_features.contains(&g));
            if allows_owner || allows_crate || self.staged_api {
                return Ok(ConstCallStatus::Allowed);
            }
            return Ok(ConstCallStatus::Unstable(feat));
        }
        Ok(ConstCallStatus::Allowed)
    }

    fn opaque_hidden(&self, _: Seal, item: ItemKey) -> Fetch<Option<Hidden<'_>>> {
        Ok(self.hidden.iter().find(|r| r.0 == item).map(|r| Hidden { ty: r.1, types: self.t.view() }))
    }
    /// The [`Fx::coroutines`] row: the facts another body's check recorded.
    fn coroutine(&self, _: Seal, owner: ItemKey, ordinal: u32) -> Fetch<Option<crate::world::CoroutineFacts<'_>>> {
        Ok(self.coroutines.iter().find(|r| r.0 == owner && r.1 == ordinal).map(|r| crate::world::CoroutineFacts {
            output: r.2,
            interior: r.3,
            types: self.t.view(),
            is: if self.provisional_coroutines.contains(&(owner, ordinal)) { crate::world::InteriorIs::Superset } else { crate::world::InteriorIs::Exact },
        }))
    }
    /// The [`Fx::closures`] row: the facts another body's check recorded.
    fn closure(&self, _: Seal, owner: ItemKey, ordinal: u32) -> Fetch<Option<crate::world::ClosureFacts<'_>>> {
        Ok(self.closures.iter().find(|r| r.0 == owner && r.1 == ordinal).map(|r| crate::world::ClosureFacts {
            kind: r.2,
            sig: r.3,
            types: self.t.view(),
        }))
    }
    fn closure_with_captures(&self, seal: Seal, owner: ItemKey, ordinal: u32) -> Fetch<Option<(crate::world::ClosureFacts<'_>, Option<PTy>)>> {
        let env = self.closure_capture.filter(|r| r.0 == owner && r.1 == ordinal).map(|r| r.2);
        self.closure(seal, owner, ordinal).map(|row| row.map(|call| (call, env)))
    }
    fn intrinsic_name(&self, _: Seal, item: ItemKey) -> Fetch<Option<Name>> {
        let intrinsic = self.attrs.iter().any(|&(key, attrs)| key == item && attrs.0 & TypeAttrs::INTRINSIC != 0);
        Ok(self.fn_row(item).filter(|_| intrinsic).map(|row| row.name))
    }
    fn attrs(&self, _: Seal, item: ItemKey) -> Fetch<TypeAttrs> {
        if self.withheld.contains(&crate::world::Question::Attrs(item)) {
            return Err(Missing);
        }
        if let Some(&(_, a)) = self.attrs.iter().find(|(k, _)| *k == item) {
            return Ok(a);
        }
        Ok(match self.adt_row(item) {
            Some(a) if a.kind == AdtKind::Enum => TypeAttrs(0).with_discr(crate::world::DiscrRepr::Int(IntTy::Isize)),
            Some(_) | None => TypeAttrs(0),
        })
    }

    fn trait_def(&self, _: Seal, trait_: ItemKey) -> Fetch<Option<TraitDef<'_>>> {
        if self.withheld.contains(&crate::world::Question::TraitDef(trait_)) {
            return Err(Missing);
        }
        Ok(self.trait_row(trait_).map(|t| TraitDef {
            generics: t.generics,
            flags: TraitFlags(t.flags.0 | if t.auto { TraitFlags::AUTO } else { 0 }),
            lang: t.lang,
            supertraits: &t.supers,
            assoc_types: &t.assoc,
            types: self.t.view(),
            members: crate::world::TraitMembers::Known(&t.dyn_members),
            defaults: crate::world::TraitDefaults::Known(&t.defaults),
        }))
    }

    fn assoc_parent(&self, _: Seal, item: ItemKey) -> Fetch<Option<AssocParent>> {
        Ok(self.fn_row(item).and_then(|f| {
            f.container.map(|c| AssocParent { container: c, name: f.name, kind: self.assoc_kind(f) })
        }))
    }

    fn const_holds(&self, _: Seal, cond: ItemKey, args: &[PTy], types: PTys<'_>) -> Fetch<ConstHolds> {
        let &(_, value) = self.conditions.iter().find(|(k, _)| *k == cond).ok_or(Missing)?;
        let nodes: Vec<PNode> = args.iter().map(|&a| {
            let Some(&node) = types.get(a) else { panic!("unknown argument {a:?} of condition {cond:?}") };
            node
        }).collect();
        Ok(value(&nodes))
    }

    fn const_params(&self, _: Seal, item: ItemKey) -> Fetch<ConstParams<'_>> {
        let params = self.const_params.iter().find(|(k, _)| *k == item).map(|(_, p)| p.as_slice()).unwrap_or_default();
        Ok(ConstParams { params, types: self.t.view() })
    }

    fn assoc_generics(&self, _: Seal, trait_: ItemKey, name: Name) -> Fetch<Option<crate::world::AssocGenerics>> {
        let Some(t) = self.traits.iter().find(|t| t.key == trait_ && t.assoc.iter().any(|a| a.name == name)) else { return Ok(None) };
        let item = ItemKey(crate::infer::assoc_def(trait_, name));
        let own = self.assoc_generics.iter().find(|(k, _)| *k == item).map_or(0, |&(_, n)| n);
        Ok(Some(crate::world::AssocGenerics { parent: t.generics, own }))
    }

    fn type_alias(&self, _: Seal, item: ItemKey) -> Fetch<Option<crate::world::AliasDef<'_>>> {
        Ok(self.type_aliases.iter().find(|(k, ..)| *k == item).map(|&(_, generics, ty)| crate::world::AliasDef { generics, defaults: &[], ty, types: self.t.view() }))
    }
}

/// A body under construction (see the module): its columns and its own table of written types.
pub struct Bb {
    pub exprs: Vec<Expr>,
    ranges: Vec<Range>,
    pats: Vec<Pat>,
    pat_ranges: Vec<Range>,
    stmts: Vec<Stmt>,
    expr_lists: Vec<ExprId>,
    pat_lists: Vec<PatId>,
    stmt_lists: Vec<StmtId>,
    paths: Vec<BodyPath>,
    segments: Vec<Segment>,
    opt_types: Vec<Option<PTy>>,
    /// Segments' explicit generic arguments (`BodyView::type_lists`).
    type_lists: Vec<PTy>,
    /// `BodyView::type_list_ranges`, `segment_ranges`, `method_name_ranges`: written only by the
    /// ranged builders (fixture/ranged.rs); the plain builders leave them short (no range known).
    type_list_ranges: Vec<Range>,
    segment_ranges: Vec<Range>,
    method_name_ranges: Vec<(ExprId, Range)>,
    params: Vec<PatId>,
    arms: Vec<Arm>,
    field_inits: Vec<crate::body::FieldInit>,
    field_pats: Vec<crate::body::FieldPat>,
    fmt_uses: Vec<FmtUse>,
    coroutine: Option<CoroutineKind>,
    /// `BodyView::call_arg_ints`, ascending (each pushed as its literal is made).
    call_arg_ints: Vec<(ExprId, u128)>,
    /// Every expression made, as `BodyView::unsafe_blocks`: a fixture body is checked as
    /// written inside `unsafe`, so its calls of `unsafe` fns (an intrinsic, a C fn) need no
    /// block. Use `clear_unsafe_blocks` after constructing a body to exercise safe contexts.
    unsafe_blocks: Vec<ExprId>,
    /// The body's edition (`BodyView::edition`), 2021 unless [`Bb::body_edition`] says.
    edition: Edition,
    /// The package Blaze edition (`BodyView::blaze_edition`), `None` unless [`Bb::blaze_edition`] says.
    blaze_edition: Option<edition::BlazeEdition>,
    /// The expressions [`Bb::expr_edition`] marks as written in another edition, ascending,
    /// and the runs `BodyView::expr_editions` made of them against `edition`.
    expr_marks: Vec<(ExprId, Edition)>,
    expr_editions: Vec<(ExprId, Edition)>,
    /// As `expr_marks` and `expr_editions`, for patterns ([`Bb::pat_edition`]).
    pat_marks: Vec<(PatId, Edition)>,
    pat_editions: Vec<(PatId, Edition)>,
    /// Loop cost marks (`#[blaze::cost(bounded | amortized | reset)]`), sorted by `ExprId`.
    loop_marks: Vec<(ExprId, crate::body::LoopCost)>,
    /// `for pat in col_root.indices()` loop descriptors, sorted by `loop_expr`.
    for_indices_loops: Vec<crate::body::ForIndicesLoop>,
    /// `<field>_mut` method call base names, sorted by `ExprId`.
    mut_method_bases: Vec<(ExprId, Name)>,
    /// `BodyView::record_expr_schemas`, ascending (each pushed as [`Bb::record_lit`] makes it).
    record_expr_schemas: Vec<(ExprId, crate::ids::RecordSchema)>,
    region_stmts: Vec<StmtId>,
    with_stmts: Vec<StmtId>,
    pat_regions: Vec<(PatId, Name)>,
    pub t: PortableTys<'static>,
}

impl Bb {
    pub fn new() -> Bb {
        Bb {
            exprs: Vec::new(),
            ranges: Vec::new(),
            pats: Vec::new(),
            pat_ranges: Vec::new(),
            stmts: Vec::new(),
            expr_lists: Vec::new(),
            pat_lists: Vec::new(),
            stmt_lists: Vec::new(),
            paths: Vec::new(),
            segments: Vec::new(),
            opt_types: Vec::new(),
            type_lists: Vec::new(),
            type_list_ranges: Vec::new(),
            segment_ranges: Vec::new(),
            method_name_ranges: Vec::new(),
            params: Vec::new(),
            arms: Vec::new(),
            field_inits: Vec::new(),
            field_pats: Vec::new(),
            fmt_uses: Vec::new(),
            coroutine: None,
            call_arg_ints: Vec::new(),
            unsafe_blocks: Vec::new(),
            edition: Edition::E2021,
            blaze_edition: None,
            expr_marks: Vec::new(),
            expr_editions: Vec::new(),
            pat_marks: Vec::new(),
            pat_editions: Vec::new(),
            loop_marks: Vec::new(),
            for_indices_loops: Vec::new(),
            mut_method_bases: Vec::new(),
            record_expr_schemas: Vec::new(),
            region_stmts: Vec::new(),
            with_stmts: Vec::new(),
            pat_regions: Vec::new(),
            t: PortableTys::new_in(blaze_own::testing::heap().alloc()),
        }
    }

    /// The anonymous record literal `{ a: x, .. }` (no base). With `file_schema` its canonical
    /// schema (the names sorted) is registered in the body's table and filed for the literal,
    /// as the ZIR conversion does; without, the literal has none (a lowering's bug).
    pub fn record_lit(&mut self, fields: &[(&str, ExprId)], file_schema: bool) -> ExprId {
        let fstart = ordinal(self.field_inits.len());
        for &(name, expr) in fields {
            self.field_inits.push(crate::body::FieldInit { name: Name::of(name), expr });
        }
        let flist = List { start: fstart, len: ordinal(fields.len()) };
        let e = self.e(Expr::Record { fields: flist, base: crate::body::StructBase::None });
        if file_schema {
            let mut names: Vec<Name> = fields.iter().map(|&(n, _)| Name::of(n)).collect();
            names.sort_unstable();
            let schema = crate::ids::RecordSchema::of_sorted_names(&names);
            if let Err(error) = self.t.register_record_schema(schema, &names) {
                panic!("register fixture record schema: {error:?}");
            }
            self.record_expr_schemas.push((e, schema));
        }
        e
    }

    /// A structural record pattern `{ a: pat, .. }`.
    pub fn record_pat(&mut self, fields: &[(&str, PatId)], rest: bool) -> PatId {
        use blaze_own::blaze_int::Int;
        // Fixture body builders hold far fewer than `u32::MAX` patterns and field patterns.
        let start: u32 = self.field_pats.len().narrow_or_stop();
        for &(name, pat) in fields {
            self.field_pats.push(crate::body::FieldPat { name: Name::of(name), pat });
        }
        let list = List { start, len: fields.len().narrow_or_stop() };
        let at: u32 = self.pats.len().narrow_or_stop();
        self.pats.push(Pat::Record { fields: list, rest });
        self.pat_ranges.push(Range { start: 1000 + at, end: 1001 + at });
        PatId(at)
    }

    /// Marks loop expression `e` with `cost` (`BodyView::loop_marks`, kept sorted by `ExprId`).
    pub fn loop_mark(&mut self, e: ExprId, cost: crate::body::LoopCost) {
        match self.loop_marks.binary_search_by_key(&e, |&(x, _)| x) {
            Ok(i) => self.loop_marks[i].1 = cost,
            Err(i) => self.loop_marks.insert(i, (e, cost)),
        }
    }

    /// Marks loop expression `loop_expr` as `for pat in col_root.indices()` (`BodyView::for_indices_loops`).
    pub fn mark_for_indices(&mut self, loop_expr: ExprId, pat: PatId, col_root: PatId) {
        let entry = crate::body::ForIndicesLoop { loop_expr, pat, col_root };
        match self.for_indices_loops.binary_search_by_key(&loop_expr, |r| r.loop_expr) {
            Ok(i) => self.for_indices_loops[i] = entry,
            Err(i) => self.for_indices_loops.insert(i, entry),
        }
    }

    /// Sets the body's Blaze edition (`BodyView::blaze_edition`).
    pub fn blaze_edition(&mut self, ed: Option<edition::BlazeEdition>) {
        self.blaze_edition = ed;
    }

    /// An anonymous record / inferred struct literal with explicit `..` defaults (`{ a: x, .. }`).
    pub fn record_lit_defaults(&mut self, fields: &[(&str, ExprId)]) -> ExprId {
        let fstart = ordinal(self.field_inits.len());
        for &(name, expr) in fields {
            self.field_inits.push(crate::body::FieldInit { name: Name::of(name), expr });
        }
        let flist = List { start: fstart, len: ordinal(fields.len()) };
        self.e(Expr::Record { fields: flist, base: crate::body::StructBase::Defaults })
    }

    /// A nominal struct literal with explicit `..` defaults (`S { a: x, .. }`).
    pub fn struct_lit_defaults(&mut self, segments: &[&str], fields: &[(&str, ExprId)]) -> ExprId {
        let start = ordinal(self.segments.len());
        for s in segments {
            self.segments.push(Segment { name: Name::of(s), generic_args: List::EMPTY, has_args: false });
        }
        let path = PathIdx(ordinal(self.paths.len()));
        self.paths.push(BodyPath { scope: ScopeId(0), segments: List { start, len: ordinal(segments.len()) }, lang: None, anchor: None, inferred_enum: false });
        let fstart = ordinal(self.field_inits.len());
        for &(name, expr) in fields {
            self.field_inits.push(crate::body::FieldInit { name: Name::of(name), expr });
        }
        let flist = List { start: fstart, len: ordinal(fields.len()) };
        self.e(Expr::Struct { path, fields: flist, base: crate::body::StructBase::Defaults })
    }

    /// The body as written in edition `ed`; the marked expressions and patterns keep theirs.
    pub fn body_edition(&mut self, ed: Edition) {
        self.edition = ed;
        self.expr_editions = edition_runs(&self.expr_marks, ed, |e| ExprId(e.0 + 1));
        self.pat_editions = edition_runs(&self.pat_marks, ed, |p| PatId(p.0 + 1));
    }

    /// Marks the expression `e`'s first word as written by a macro of edition `ed`
    /// (`BodyView::expr_editions`), in any order; a second mark of `e` replaces the first.
    pub fn expr_edition(&mut self, e: ExprId, ed: Edition) {
        mark(&mut self.expr_marks, e, ed);
        self.expr_editions = edition_runs(&self.expr_marks, self.edition, |e| ExprId(e.0 + 1));
    }

    /// Marks the pattern `p`'s first word as written by a macro of edition `ed`
    /// (`BodyView::pat_editions`), as [`Bb::expr_edition`].
    pub fn pat_edition(&mut self, p: PatId, ed: Edition) {
        mark(&mut self.pat_marks, p, ed);
        self.pat_editions = edition_runs(&self.pat_marks, self.edition, |p| PatId(p.0 + 1));
    }

    /// An integer literal written as a call's argument, whose value `value` the lowering
    /// hands over (`BodyView::call_arg_ints`).
    pub fn int_valued(&mut self, suffix: Option<IntSuffix>, value: u128) -> ExprId {
        let e = self.e(Expr::Lit(Lit::Int(suffix)));
        let at = self.call_arg_ints.partition_point(|&(key, _)| key < e);
        self.call_arg_ints.insert(at, (e, value));
        e
    }

    pub(crate) fn e(&mut self, x: Expr) -> ExprId {
        let at = ordinal(self.exprs.len());
        self.unsafe_blocks.push(ExprId(at));
        self.exprs.push(x);
        self.ranges.push(Range { start: at, end: at + 1 });
        ExprId(at)
    }

    /// Remove the implicit unsafe context from all expressions built so far.
    pub(crate) fn clear_unsafe_blocks(&mut self) {
        self.unsafe_blocks.clear();
    }

    /// A binding pattern `name`.
    pub fn bind(&mut self, name: &str) -> PatId {
        let at = ordinal(self.pats.len());
        self.pats.push(Pat::Bind { ann: BindAnn { by_ref: None, mutable: false }, name: Name::of(name), sub: None, ty: None });
        self.pat_ranges.push(Range { start: 1000 + at, end: 1001 + at });
        PatId(at)
    }

    /// A parameter of the owner, bound by `name`.
    pub fn param(&mut self, name: &str) -> PatId {
        let p = self.bind(name);
        self.params.push(p);
        p
    }

    /// A mutable parameter of the owner, bound by `mut name`.
    pub fn param_mut(&mut self, name: &str) -> PatId {
        let at = ordinal(self.pats.len());
        self.pats.push(Pat::Bind { ann: BindAnn { by_ref: None, mutable: true }, name: Name::of(name), sub: None, ty: None });
        self.pat_ranges.push(Range { start: 1000 + at, end: 1001 + at });
        let p = PatId(at);
        self.params.push(p);
        p
    }

    /// A written type in the body's table.
    pub fn ty(&mut self, n: PNode) -> PTy {
        match self.t.intern(n) {
            Ok(ty) => ty,
            Err(error) => panic!("intern written body type {n:?}: {error:?}"),
        }
    }

    /// A const argument naming variant `variant` of the enum `adt`, as the front end makes it
    /// ([`crate::PortableTys::variant_value`]).
    pub fn variant_value(&mut self, adt: ItemKey, variant: u32) -> PTy {
        match self.t.variant_value(adt, variant) {
            Ok(value) => value,
            Err(error) => panic!("intern variant {variant} of {adt:?}: {error:?}"),
        }
    }

    pub fn int(&mut self, suffix: Option<IntSuffix>) -> ExprId {
        self.e(Expr::Lit(Lit::Int(suffix)))
    }

    pub fn float(&mut self, suffix: Option<FloatTy>) -> ExprId {
        self.e(Expr::Lit(Lit::Float(suffix)))
    }

    pub fn bool(&mut self) -> ExprId {
        self.e(Expr::Lit(Lit::Bool(true)))
    }

    pub fn local(&mut self, p: PatId) -> ExprId {
        self.e(Expr::Local(p))
    }

    /// A one-segment value path with explicit generic arguments: `name::<args..>`.
    pub fn path_args(&mut self, name: &str, args: &[PTy]) -> ExprId {
        let generic_args = List { start: ordinal(self.type_lists.len()), len: ordinal(args.len()) };
        self.type_lists.extend_from_slice(args);
        let start = ordinal(self.segments.len());
        self.segments.push(Segment { name: Name::of(name), generic_args, has_args: true });
        let at = ordinal(self.paths.len());
        self.paths.push(BodyPath { scope: ScopeId(0), segments: List { start, len: 1 }, lang: None, anchor: None, inferred_enum: false });
        self.e(Expr::Path(PathIdx(at)))
    }

    /// A value path `segments[0]::segments[1]..`.
    pub fn path(&mut self, segments: &[&str]) -> ExprId {
        let start = ordinal(self.segments.len());
        for s in segments {
            self.segments.push(Segment { name: Name::of(s), generic_args: List::EMPTY, has_args: false });
        }
        let at = ordinal(self.paths.len());
        self.paths.push(BodyPath { scope: ScopeId(0), segments: List { start, len: ordinal(segments.len()) }, lang: None, anchor: None, inferred_enum: false });
        self.e(Expr::Path(PathIdx(at)))
    }

    /// A qualified value path `<ty>::segments[0]..` (no trait).
    pub fn qpath(&mut self, ty: PTy, segments: &[&str]) -> ExprId {
        let start = ordinal(self.segments.len());
        for s in segments {
            self.segments.push(Segment { name: Name::of(s), generic_args: List::EMPTY, has_args: false });
        }
        let at = ordinal(self.paths.len());
        let anchor = Some(crate::body::Anchor { ty, trait_: None, ty_range: Range::default() });
        self.paths.push(BodyPath { scope: ScopeId(0), segments: List { start, len: ordinal(segments.len()) }, lang: None, anchor, inferred_enum: false });
        self.e(Expr::Path(PathIdx(at)))
    }

    /// `name @ sub`: a binding with a subpattern (chrono's `Some(r @ 0..=99)`).
    pub fn bind_sub(&mut self, name: &str, sub: PatId) -> PatId {
        let at = ordinal(self.pats.len());
        self.pats.push(Pat::Bind { ann: BindAnn { by_ref: None, mutable: false }, name: Name::of(name), sub: Some(sub), ty: None });
        self.pat_ranges.push(Range { start: 1000 + at, end: 1001 + at });
        PatId(at)
    }

    /// The wildcard pattern `_`.
    pub fn wild(&mut self) -> PatId {
        let at = ordinal(self.pats.len());
        self.pats.push(Pat::Wild);
        self.pat_ranges.push(Range { start: 1000 + at, end: 1001 + at });
        PatId(at)
    }

    /// A qualified path pattern `<ty>::segments[0]..` (no trait): a constant compared by value
    /// (`U256::ZERO =>`) or a unit variant.
    pub fn qpath_pat(&mut self, ty: PTy, segments: &[&str]) -> PatId {
        let start = ordinal(self.segments.len());
        for s in segments {
            self.segments.push(Segment { name: Name::of(s), generic_args: List::EMPTY, has_args: false });
        }
        let path = ordinal(self.paths.len());
        let anchor = Some(crate::body::Anchor { ty, trait_: None, ty_range: Range::default() });
        self.paths.push(BodyPath { scope: ScopeId(0), segments: List { start, len: ordinal(segments.len()) }, lang: None, anchor, inferred_enum: false });
        let at = ordinal(self.pats.len());
        self.pats.push(Pat::Path(PathIdx(path)));
        self.pat_ranges.push(Range { start: 1000 + at, end: 1001 + at });
        PatId(at)
    }

    /// A qualified value path `<ty as tr>::segments[0]..`, `tr` a trait's name in scope.
    pub fn qpath_as(&mut self, ty: PTy, tr: &str, segments: &[&str]) -> ExprId {
        let tstart = ordinal(self.segments.len());
        self.segments.push(Segment { name: Name::of(tr), generic_args: List::EMPTY, has_args: false });
        let tpath = ordinal(self.paths.len());
        self.paths.push(BodyPath { scope: ScopeId(0), segments: List { start: tstart, len: 1 }, lang: None, anchor: None, inferred_enum: false });
        let start = ordinal(self.segments.len());
        for s in segments {
            self.segments.push(Segment { name: Name::of(s), generic_args: List::EMPTY, has_args: false });
        }
        let at = ordinal(self.paths.len());
        let anchor = Some(crate::body::Anchor { ty, trait_: Some(PathIdx(tpath)), ty_range: Range::default() });
        self.paths.push(BodyPath { scope: ScopeId(0), segments: List { start, len: ordinal(segments.len()) }, lang: None, anchor, inferred_enum: false });
        self.e(Expr::Path(PathIdx(at)))
    }

    /// A desugaring's path to the lang item `l` (no segments).
    fn lang_path_idx(&mut self, l: LangItem) -> PathIdx {
        let at = ordinal(self.paths.len());
        self.paths.push(BodyPath { scope: ScopeId(0), segments: List::EMPTY, lang: Some(l), anchor: None, inferred_enum: false });
        PathIdx(at)
    }

    /// A leading-dot inferred enum variant expression `.Variant` (unit or tuple callee).
    pub fn inferred_variant(&mut self, variant: &str) -> ExprId {
        let start = ordinal(self.segments.len());
        self.segments.push(Segment { name: Name::of(variant), generic_args: List::EMPTY, has_args: false });
        let at = ordinal(self.paths.len());
        self.paths.push(BodyPath { scope: ScopeId(0), segments: List { start, len: 1 }, lang: None, anchor: None, inferred_enum: true });
        self.e(Expr::Path(PathIdx(at)))
    }

    /// A leading-dot inferred enum struct variant expression `.Variant { fields.. }`.
    pub fn inferred_variant_struct(&mut self, variant: &str, fields: &[(&str, ExprId)], base: Option<ExprId>) -> ExprId {
        let start = ordinal(self.segments.len());
        self.segments.push(Segment { name: Name::of(variant), generic_args: List::EMPTY, has_args: false });
        let path = PathIdx(ordinal(self.paths.len()));
        self.paths.push(BodyPath { scope: ScopeId(0), segments: List { start, len: 1 }, lang: None, anchor: None, inferred_enum: true });
        let fstart = ordinal(self.field_inits.len());
        for &(name, expr) in fields {
            self.field_inits.push(crate::body::FieldInit { name: Name::of(name), expr });
        }
        let flist = List { start: fstart, len: ordinal(fields.len()) };
        let base = match base {
            Some(e) => crate::body::StructBase::Expr(e),
            None => crate::body::StructBase::None,
        };
        self.e(Expr::Struct { path, fields: flist, base })
    }

    /// A value path to the lang item `l`, as a desugaring writes it.
    pub fn lang(&mut self, l: LangItem) -> ExprId {
        let p = self.lang_path_idx(l);
        self.e(Expr::Path(p))
    }

    /// `L(elems..)` against the lang item `l`'s variant (`ControlFlow::Continue(v)`).
    pub fn lang_variant_pat(&mut self, l: LangItem, elems: &[PatId]) -> PatId {
        let path = self.lang_path_idx(l);
        let start = ordinal(self.pat_lists.len());
        self.pat_lists.extend_from_slice(elems);
        let at = ordinal(self.pats.len());
        self.pats.push(Pat::TupleStruct { path, elems: List { start, len: ordinal(elems.len()) }, rest: None });
        self.pat_ranges.push(Range { start: 1000 + at, end: 1001 + at });
        PatId(at)
    }

    /// `match scrutinee { pat => body, .. }`, no guards.
    pub fn match_(&mut self, scrutinee: ExprId, arms: &[(PatId, ExprId)]) -> ExprId {
        let start = ordinal(self.arms.len());
        for &(pat, body) in arms {
            self.arms.push(Arm { pat, guard: None, body });
        }
        self.e(Expr::Match { scrutinee, arms: List { start, len: ordinal(arms.len()) } })
    }

    pub fn ret(&mut self, value: Option<ExprId>) -> ExprId {
        self.e(Expr::Return { value })
    }

    pub fn become_(&mut self, value: ExprId) -> ExprId {
        self.e(Expr::Become { value })
    }

    /// `e?` as rustc lowers it (blaze-zir's `try_op`):
    /// `match Try::branch(e) { ControlFlow::Break(r) => return FromResidual::from_residual(r),
    /// ControlFlow::Continue(v) => v }`. Returns the match.
    pub fn try_op(&mut self, e: ExprId) -> ExprId {
        let branch = self.lang(LangItem::TryTraitBranch);
        let call = self.call(branch, &[e]);
        let r = self.bind("residual");
        let brk = self.lang_variant_pat(LangItem::ControlFlowBreak, &[r]);
        let from = self.lang(LangItem::TryTraitFromResidual);
        let r_use = self.local(r);
        let conv = self.call(from, &[r_use]);
        let ret = self.ret(Some(conv));
        let v = self.bind("val");
        let cont = self.lang_variant_pat(LangItem::ControlFlowContinue, &[v]);
        let v_use = self.local(v);
        self.match_(call, &[(brk, ret), (cont, v_use)])
    }

    /// `(elems..)`; `()` with none.
    pub fn tuple(&mut self, elems: &[ExprId]) -> ExprId {
        let elems = self.exprs_list(elems);
        self.e(Expr::Tuple { elems })
    }

    /// `[elem; len]`.
    pub fn repeat(&mut self, elem: ExprId, len: u64) -> ExprId {
        let len = match self.t.usize_value(len) {
            Ok(value) => value,
            Err(error) => panic!("intern fixture length {len}: {error:?}"),
        };
        self.e(Expr::Repeat { elem, len, count: None })
    }

    /// `[elem; count]` with the length's own expression `count` (a literal or a path to a
    /// constant) and its term `len` as the front end evaluated it.
    pub fn repeat_counted(&mut self, elem: ExprId, len: PTy, count: ExprId) -> ExprId {
        self.e(Expr::Repeat { elem, len, count: Some(count) })
    }

    /// A string literal (`&'static str`).
    pub fn str_(&mut self) -> ExprId {
        self.e(Expr::Lit(Lit::Str))
    }

    fn exprs_list(&mut self, xs: &[ExprId]) -> List {
        let start = ordinal(self.expr_lists.len());
        self.expr_lists.extend_from_slice(xs);
        List { start, len: ordinal(xs.len()) }
    }

    pub fn call(&mut self, callee: ExprId, args: &[ExprId]) -> ExprId {
        let args = self.exprs_list(args);
        self.e(Expr::Call { callee, args })
    }

    pub fn method(&mut self, receiver: ExprId, name: &str, args: &[ExprId]) -> ExprId {
        let args = self.exprs_list(args);
        let e = self.e(Expr::MethodCall { receiver, name: Name::of(name), generic_args: List::EMPTY, args, scope: ScopeId(0) });
        if let Some(base) = name.strip_suffix("_mut").filter(|base| !base.is_empty()) {
            self.mut_method_bases.push((e, Name::of(base)));
        }
        e
    }

    pub fn borrow(&mut self, mutbl: Mutbl, operand: ExprId) -> ExprId {
        self.e(Expr::Ref { mutbl, operand })
    }

    pub fn index(&mut self, base: ExprId, index: ExprId) -> ExprId {
        self.e(Expr::Index { base, index })
    }

    pub fn bin(&mut self, op: crate::body::BinOp, lhs: ExprId, rhs: ExprId) -> ExprId {
        self.e(Expr::Binary { op, lhs, rhs })
    }

    pub fn if_(&mut self, cond: ExprId, then: ExprId, else_: Option<ExprId>) -> ExprId {
        self.e(Expr::If { cond, then, else_ })
    }

    pub fn loop_(&mut self, body: ExprId) -> ExprId {
        self.e(Expr::Loop { body })
    }

    pub fn array(&mut self, elems: &[ExprId]) -> ExprId {
        let elems = self.exprs_list(elems);
        self.e(Expr::Array { elems })
    }

    pub fn struct_lit(&mut self, segments: &[&str], fields: &[(&str, ExprId)], base: Option<ExprId>) -> ExprId {
        let start = ordinal(self.segments.len());
        for s in segments {
            self.segments.push(Segment { name: Name::of(s), generic_args: List::EMPTY, has_args: false });
        }
        let path = PathIdx(ordinal(self.paths.len()));
        self.paths.push(BodyPath { scope: ScopeId(0), segments: List { start, len: ordinal(segments.len()) }, lang: None, anchor: None, inferred_enum: false });
        let fstart = ordinal(self.field_inits.len());
        for &(name, expr) in fields {
            self.field_inits.push(crate::body::FieldInit { name: Name::of(name), expr });
        }
        let flist = List { start: fstart, len: ordinal(fields.len()) };
        let base = match base {
            Some(e) => crate::body::StructBase::Expr(e),
            None => crate::body::StructBase::None,
        };
        self.e(Expr::Struct { path, fields: flist, base })
    }

    pub fn struct_pat(&mut self, segments: &[&str], fields: &[(&str, PatId)], rest: bool) -> PatId {
        let start = ordinal(self.segments.len());
        for s in segments {
            self.segments.push(Segment { name: Name::of(s), generic_args: List::EMPTY, has_args: false });
        }
        let path = PathIdx(ordinal(self.paths.len()));
        self.paths.push(BodyPath { scope: ScopeId(0), segments: List { start, len: ordinal(segments.len()) }, lang: None, anchor: None, inferred_enum: false });
        let fstart = ordinal(self.field_pats.len());
        for &(name, pat) in fields {
            self.field_pats.push(crate::body::FieldPat { name: Name::of(name), pat });
        }
        let flist = List { start: fstart, len: ordinal(fields.len()) };
        let at = ordinal(self.pats.len());
        self.pats.push(Pat::Struct { path, fields: flist, rest });
        self.pat_ranges.push(Range { start: 1000 + at, end: 1001 + at });
        PatId(at)
    }

    /// `|params| body`, parameters unannotated.
    pub fn closure(&mut self, params: &[PatId], body: ExprId) -> ExprId {
        let start = ordinal(self.pat_lists.len());
        self.pat_lists.extend_from_slice(params);
        let tstart = ordinal(self.opt_types.len());
        for _ in params {
            self.opt_types.push(None);
        }
        let n = ordinal(params.len());
        self.e(Expr::Closure { params: List { start, len: n }, param_tys: List { start: tstart, len: n }, ret: None, body, is_async: false, is_move: false })
    }

    pub fn let_(&mut self, pat: PatId, ty: Option<PTy>, init: ExprId) -> StmtId {
        let at = ordinal(self.stmts.len());
        self.stmts.push(Stmt::Let { pat, ty, init: Some(init), else_: None });
        StmtId(at)
    }

    pub fn let_uninit(&mut self, pat: PatId, ty: Option<PTy>) -> StmtId {
        let at = ordinal(self.stmts.len());
        self.stmts.push(Stmt::Let { pat, ty, init: None, else_: None });
        StmtId(at)
    }

    pub fn let_else(&mut self, pat: PatId, ty: Option<PTy>, init: ExprId, else_: ExprId) -> StmtId {
        let at = ordinal(self.stmts.len());
        self.stmts.push(Stmt::Let { pat, ty, init: Some(init), else_: Some(else_) });
        StmtId(at)
    }

    pub fn semi(&mut self, expr: ExprId) -> StmtId {
        let at = ordinal(self.stmts.len());
        self.stmts.push(Stmt::Expr { expr, semi: true });
        StmtId(at)
    }

    pub fn block(&mut self, stmts: &[StmtId], tail: Option<ExprId>) -> ExprId {
        let start = ordinal(self.stmt_lists.len());
        self.stmt_lists.extend_from_slice(stmts);
        self.e(Expr::Block { stmts: List { start, len: ordinal(stmts.len()) }, tail, scope: ScopeId(0) })
    }

    /// `loop { body; break; }` with optional [`crate::body::LoopCost`] mark (returns the `Expr::Loop` id).
    pub fn loop_with_cost(&mut self, body: ExprId, cost: crate::body::LoopCost) -> ExprId {
        let lp = self.e(Expr::Loop { body });
        if cost != crate::body::LoopCost::Normal {
            self.loop_mark(lp, cost);
        }
        lp
    }

    /// `break` targeting `target`.
    pub fn break_(&mut self, target: ExprId) -> ExprId {
        self.e(Expr::Break { value: None, target })
    }

    /// `offset_of!(ty, fields[0].fields[1]..)`.
    pub fn offset_of(&mut self, ty: PTy, fields: &[&str]) -> ExprId {
        let start = ordinal(self.segments.len());
        for s in fields {
            self.segments.push(Segment { name: Name::of(s), generic_args: List::EMPTY, has_args: false });
        }
        self.e(Expr::OffsetOf { ty, fields: List { start, len: ordinal(fields.len()) } })
    }

    /// `const { stmts; tail }`.
    pub fn e_const_block(&mut self, stmts: &[StmtId], tail: Option<ExprId>) -> ExprId {
        let start = ordinal(self.stmt_lists.len());
        self.stmt_lists.extend_from_slice(stmts);
        self.e(Expr::ConstBlock { stmts: List { start, len: ordinal(stmts.len()) }, tail, scope: ScopeId(0) })
    }

    /// Marks `let` statement `s` as a lexical `region [mut] r = init;` statement.
    pub fn mark_region(&mut self, s: StmtId) {
        self.region_stmts.push(s);
        self.region_stmts.sort_unstable();
    }

    /// Marks `let` statement `s` as a lexical `with cap = init;` statement.
    pub fn mark_with(&mut self, s: StmtId) {
        self.with_stmts.push(s);
        self.with_stmts.sort_unstable();
    }

    /// Attaches an explicit `T in r` region annotation to pattern `p`.
    pub fn pat_in_region(&mut self, p: PatId, region: &str) {
        self.pat_regions.push((p, Name::of(region)));
        self.pat_regions.sort_unstable_by_key(|&(pat, _)| pat);
    }

    pub fn view(&self, owner: ItemKey, root: ExprId) -> BodyView<'_> {
        BodyView {
            owner,
            edition: self.edition,
            blaze_edition: self.blaze_edition,
            params: &self.params,
            root,
            exprs: &self.exprs,
            expr_ranges: &self.ranges,
            pats: &self.pats,
            pat_ranges: &self.pat_ranges,
            stmts: &self.stmts,
            expr_lists: &self.expr_lists,
            pat_lists: &self.pat_lists,
            stmt_lists: &self.stmt_lists,
            arms: &self.arms,
            field_inits: &self.field_inits,
            field_pats: &self.field_pats,
            paths: &self.paths,
            segments: &self.segments,
            segment_ranges: &self.segment_ranges,
            types: self.t.view(),
            type_lists: &self.type_lists,
            type_list_ranges: &self.type_list_ranges,
            method_name_ranges: &self.method_name_ranges,
            opt_types: &self.opt_types,
            fmt_uses: &self.fmt_uses,
            coroutine: self.coroutine,
            super_lets: &[],
            fn_mode: blaze_zir::FnMode::Exec,
            source_exprs: &[],
            source_pats: &[],
            ghost_lets: &[],
            ghost_blocks: &[],
            proof_blocks: &[],
            decreases: &[],
            recommends: &[],
            asm_pieces: &[],
            asm_operands: &[],
            asm_clobbers: &[],
            asm_text: "",
            call_arg_ints: &self.call_arg_ints,
            legacy_args: &[],
            unsafe_blocks: &self.unsafe_blocks,
            synthetic_matches: &[],
            expr_editions: &self.expr_editions,
            pat_editions: &self.pat_editions,
            record_expr_schemas: &self.record_expr_schemas,
            closure_param_regions: &[],
            loop_marks: &self.loop_marks,
            for_indices_loops: &self.for_indices_loops,
            mut_method_bases: &self.mut_method_bases,
            requires: &[],
            ensures: &[],
            ensures_ret: None,
            region_stmts: &self.region_stmts,
            with_stmts: &self.with_stmts,
            with_blocks: &[],
            pat_regions: &self.pat_regions,
            expr_regions: &[],
        }
    }

    /// `format_args!` over `args`, with `uses` as (argument index, trait).
    pub fn format_args(&mut self, args: &[ExprId], uses: &[(u32, FmtTrait)]) -> ExprId {
        let start = ordinal(self.expr_lists.len());
        self.expr_lists.extend_from_slice(args);
        let ustart = ordinal(self.fmt_uses.len());
        self.fmt_uses.extend(uses.iter().map(|&(arg, trait_)| FmtUse { arg, trait_ }));
        self.e(Expr::FormatArgs {
            args: List { start, len: ordinal(args.len()) },
            uses: List { start: ustart, len: ordinal(uses.len()) },
        })
    }

    /// `async { body }`, or `async move { body }` with `Capture::Move`.
    pub fn async_block(&mut self, body: ExprId, capture: crate::body::Capture) -> ExprId {
        self.e(Expr::AsyncBlock { body, capture })
    }

    /// `move |params| body`, parameters unannotated.
    pub fn move_closure(&mut self, params: &[PatId], body: ExprId) -> ExprId {
        let c = self.closure(params, body);
        if let Some(Expr::Closure { is_move, .. }) = self.exprs.get_mut(crate::u32_to_usize(c.0)) {
            *is_move = true;
        }
        c
    }

    /// `async |params| body`, parameters unannotated.
    pub fn async_closure(&mut self, params: &[PatId], body: ExprId) -> ExprId {
        let c = self.closure(params, body);
        if let Some(Expr::Closure { is_async, .. }) = self.exprs.get_mut(crate::u32_to_usize(c.0)) {
            *is_async = true;
        }
        c
    }

    pub fn await_(&mut self, operand: ExprId) -> ExprId {
        self.e(Expr::Await(operand))
    }

    pub fn do_expr(&mut self, operand: ExprId) -> ExprId {
        self.e(Expr::Do(operand))
    }

    pub fn defer_expr(&mut self, body: ExprId) -> ExprId {
        self.e(Expr::Defer(body))
    }

    /// Makes the body an `async fn`'s, returning `output` (a type of the body's table).
    pub fn async_fn(&mut self, output: PTy) {
        self.coroutine = Some(CoroutineKind::Async { output });
    }
}

/// Sets `id`'s mark to `ed` in `marks` (ascending by id).
fn mark<I: Ord + Copy>(marks: &mut Vec<(I, Edition)>, id: I, ed: Edition) {
    match marks.binary_search_by_key(&id, |&(x, _)| x) {
        Ok(i) => marks[i] = (id, ed),
        Err(i) => marks.insert(i, (id, ed)),
    }
}

/// The canonical runs `BodyView::expr_editions` holds for the single-id `marks` (ascending)
/// in a body of edition `body`: each mark starts a run where its edition changes, and the id
/// after it returns to `body` unless the next mark is that id.
fn edition_runs<I: Ord + Copy>(marks: &[(I, Edition)], body: Edition, after: impl Fn(I) -> I) -> Vec<(I, Edition)> {
    let mut runs = Vec::new();
    let mut cur = body;
    for (k, &(id, ed)) in marks.iter().enumerate() {
        if ed != cur {
            runs.push((id, ed));
            cur = ed;
        }
        let next = after(id);
        let adjacent = marks.get(k + 1).is_some_and(|&(n, _)| n == next);
        if !adjacent && cur != body {
            runs.push((next, body));
            cur = body;
        }
    }
    runs
}

/// A record's type, printed as Rust writes it (items by their declared names; a parameter of
/// the owner as `P<i>`).
pub fn show(fx: &Fx, t: PTys<'_>, p: PTy) -> String {
    use core::fmt::Write as _;
    let shown_type = |ty| {
        let Some(&node) = t.get(ty) else { panic!("unknown fixture type {ty:?}") };
        node
    };
    let shown_list = |list| match t.list(list) {
        Ok(entries) => entries,
        Err(error) => panic!("read fixture type list {list:?}: {error:?}"),
    };
    match shown_type(p) {
        PNode::Bool => return String::from("bool"),
        PNode::Char => return String::from("char"),
        PNode::Int(i) => {
            return match i {
                IntTy::Isize => String::from("isize"),
                IntTy::I8 => String::from("i8"),
                IntTy::I16 => String::from("i16"),
                IntTy::I32 => String::from("i32"),
                IntTy::I64 => String::from("i64"),
                IntTy::I128 => String::from("i128"),
                IntTy::Bits(w) => format!("i{}", w.get()),
            };
        }
        PNode::Uint(u) => {
            return match u {
                UintTy::Usize => String::from("usize"),
                UintTy::U8 => String::from("u8"),
                UintTy::U16 => String::from("u16"),
                UintTy::U32 => String::from("u32"),
                UintTy::U64 => String::from("u64"),
                UintTy::U128 => String::from("u128"),
                UintTy::Bits(w) => format!("u{}", w.get()),
            };
        }
        PNode::Float(f) => {
            return String::from(match f {
                FloatTy::F16 => "f16",
                FloatTy::F32 => "f32",
                FloatTy::F64 => "f64",
                FloatTy::F128 => "f128",
            });
        }
        PNode::Str => return String::from("str"),
        PNode::Never => return String::from("!"),
        PNode::Adt(k, l) if l.len == 0 => return String::from(fx.name_of(k)),
        PNode::FnDef(k, l) if l.len == 0 => {
            let mut s = String::from("fn ");
            s.push_str(fx.name_of(k));
            return s;
        }
        PNode::Opaque(k, _) => {
            let mut s = String::from("impl ");
            s.push_str(fx.name_of(k));
            return s;
        }
        PNode::Infer => return String::from("_"),
        PNode::Error => return String::from("{error}"),
        PNode::ExTrait(k, l) if l.len == 0 => return String::from(fx.name_of(k)),
        PNode::ExAuto(k) => return String::from(fx.name_of(k)),
        PNode::Foreign(k) => return String::from(fx.name_of(k)),
        PNode::Tuple(_) | PNode::Record(..) | PNode::Union(_) | PNode::Ref(..)
        | PNode::OutRef(_) | PNode::Ptr(..) | PNode::Array(..) | PNode::Slice(_) | PNode::Pat(..)
        | PNode::Adt(..) | PNode::FnDef(..) | PNode::FnPtr(..) | PNode::Closure { .. }
        | PNode::Future(..) | PNode::Coroutine { .. } | PNode::Param(_) | PNode::Alias { .. }
        | PNode::ConstValue { .. } | PNode::ConstParam(_) | PNode::Dynamic(_) | PNode::ExTrait(..)
        | PNode::ExProj { .. } => {}
    }
    enum Task<'a> {
        Ty(PTy),
        List { list: List, next: usize, end: Option<usize>, sep: &'static str },
        Str(&'a str),
        Hex(u64),
    }
    fn push_list(stack: &mut Vec<Task<'_>>, list: List, sep: &'static str) {
        stack.push(Task::List { list, next: 0, end: None, sep });
    }
    let mut out = String::new();
    let mut stack: Vec<Task<'_>> = Vec::new();
    stack.push(Task::Ty(p));
    while let Some(task) = stack.pop() {
        match task {
            Task::Str(s) => out.push_str(s),
            Task::Hex(n) => {
                let _ = write!(out, "{n:x}");
            }
            Task::List { list, next, end, sep } => {
                let all = shown_list(list);
                let limit = end.unwrap_or(all.len());
                if let Some(&x) = all.get(next).filter(|_| next < limit) {
                    if next + 1 < limit {
                        stack.push(Task::List { list, next: next + 1, end, sep });
                    }
                    stack.push(Task::Ty(x));
                    if next > 0 {
                        stack.push(Task::Str(sep));
                    }
                }
            }
            Task::Ty(cur) => match shown_type(cur) {
                PNode::Bool => out.push_str("bool"),
                PNode::Char => out.push_str("char"),
                PNode::Int(i) => match i {
                    IntTy::Isize => out.push_str("isize"),
                    IntTy::I8 => out.push_str("i8"),
                    IntTy::I16 => out.push_str("i16"),
                    IntTy::I32 => out.push_str("i32"),
                    IntTy::I64 => out.push_str("i64"),
                    IntTy::I128 => out.push_str("i128"),
                    IntTy::Bits(w) => {
                        let _ = write!(out, "i{}", w.get());
                    }
                },
                PNode::Uint(u) => match u {
                    UintTy::Usize => out.push_str("usize"),
                    UintTy::U8 => out.push_str("u8"),
                    UintTy::U16 => out.push_str("u16"),
                    UintTy::U32 => out.push_str("u32"),
                    UintTy::U64 => out.push_str("u64"),
                    UintTy::U128 => out.push_str("u128"),
                    UintTy::Bits(w) => {
                        let _ = write!(out, "u{}", w.get());
                    }
                },
                PNode::Float(f) => out.push_str(match f {
                    FloatTy::F16 => "f16",
                    FloatTy::F32 => "f32",
                    FloatTy::F64 => "f64",
                    FloatTy::F128 => "f128",
                }),
                PNode::Str => out.push_str("str"),
                PNode::Never => out.push_str("!"),
                PNode::Tuple(l) if l.len == 1 => {
                    out.push_str("(");
                    stack.push(Task::Str(",)"));
                    push_list(&mut stack, l, ", ");
                }
                PNode::Tuple(l) => {
                    out.push_str("(");
                    stack.push(Task::Str(")"));
                    push_list(&mut stack, l, ", ");
                }
                PNode::Record(_, l) => {
                    out.push_str("record(");
                    stack.push(Task::Str(")"));
                    push_list(&mut stack, l, ", ");
                }
                PNode::Union(l) => {
                    out.push_str("union(");
                    stack.push(Task::Str(")"));
                    push_list(&mut stack, l, " | ");
                }
                PNode::Ref(Mutbl::Not, x) => {
                    out.push_str("&");
                    stack.push(Task::Ty(x));
                }
                PNode::Ref(Mutbl::Mut, x) => {
                    out.push_str("&mut ");
                    stack.push(Task::Ty(x));
                }
                PNode::OutRef(x) => {
                    out.push_str("&out ");
                    stack.push(Task::Ty(x));
                }
                PNode::Ptr(Mutbl::Not, x) => {
                    out.push_str("*const ");
                    stack.push(Task::Ty(x));
                }
                PNode::Ptr(Mutbl::Mut, x) => {
                    out.push_str("*mut ");
                    stack.push(Task::Ty(x));
                }
                PNode::Array(x, n) => {
                    out.push_str("[");
                    stack.push(Task::Str("]"));
                    stack.push(Task::Ty(n));
                    stack.push(Task::Str("; "));
                    stack.push(Task::Ty(x));
                }
                PNode::Slice(x) => {
                    out.push_str("[");
                    stack.push(Task::Str("]"));
                    stack.push(Task::Ty(x));
                }
                PNode::Pat(x, l) => {
                    out.push_str("(");
                    stack.push(Task::Str(")"));
                    push_list(&mut stack, l, ", ");
                    stack.push(Task::Str(" is "));
                    stack.push(Task::Ty(x));
                }
                PNode::Adt(k, l) if l.len == 0 => out.push_str(fx.name_of(k)),
                PNode::Adt(k, l) => {
                    out.push_str(fx.name_of(k));
                    out.push_str("<");
                    stack.push(Task::Str(">"));
                    push_list(&mut stack, l, ", ");
                }
                PNode::FnDef(k, l) if l.len == 0 => {
                    out.push_str("fn ");
                    out.push_str(fx.name_of(k));
                }
                PNode::FnDef(k, l) => {
                    out.push_str("fn ");
                    out.push_str(fx.name_of(k));
                    out.push_str("<");
                    stack.push(Task::Str(">"));
                    push_list(&mut stack, l, ", ");
                }
                PNode::FnPtr(l, h) => {
                    if h.safety == crate::ids::Safety::Unsafe {
                        out.push_str("unsafe ");
                    }
                    if h.abi != crate::ids::Abi::Rust {
                        let _ = write!(out, "extern \"{}\" ", h.abi.name());
                    }
                    out.push_str("fn(");
                    // The list is the inputs, then the output.
                    let all = shown_list(l);
                    let ins_len = all.len().saturating_sub(1);
                    if let Some(&o) = all.get(ins_len) {
                        stack.push(Task::Ty(o));
                        stack.push(Task::Str(" -> "));
                    }
                    stack.push(Task::Str(")"));
                    stack.push(Task::List { list: l, next: 0, end: Some(ins_len), sep: ", " });
                }
                PNode::Closure { owner, ordinal, args } => {
                    let _ = write!(out, "closure#{ordinal} of {}<", fx.name_of(owner));
                    stack.push(Task::Str(">"));
                    push_list(&mut stack, args, ", ");
                }
                PNode::Future(e, o, i) => {
                    let _ = write!(out, "future#{}<", e.0);
                    stack.push(Task::Str(">"));
                    stack.push(Task::Ty(i));
                    stack.push(Task::Str("; "));
                    stack.push(Task::Ty(o));
                }
                PNode::Coroutine { owner, ordinal, args } => {
                    let _ = write!(out, "coroutine#{ordinal} of {}<", fx.name_of(owner));
                    stack.push(Task::Str(">"));
                    push_list(&mut stack, args, ", ");
                }
                PNode::Param(i) => {
                    let _ = write!(out, "P{i}");
                }
                PNode::Alias { trait_, name, args } => {
                    out.push_str("<");
                    stack.push(Task::Hex(name.0));
                    stack.push(Task::Str(">::"));
                    stack.push(Task::Str(fx.name_of(trait_)));
                    stack.push(Task::Str(" as "));
                    push_list(&mut stack, args, ", ");
                }
                PNode::Opaque(k, _) => {
                    out.push_str("impl ");
                    out.push_str(fx.name_of(k));
                }
                PNode::Infer => out.push_str("_"),
                PNode::Error => out.push_str("{error}"),
                PNode::ConstParam(i) => {
                    let _ = write!(out, "C{i}");
                }
                PNode::ConstValue { ty, bits } => match t.get(ty) {
                    Some(PNode::Bool) => {
                        let _ = write!(out, "{}", bits != 0);
                    }
                    Some(PNode::Char) => match u32::try_from(bits).ok().and_then(char::from_u32) {
                        Some(c) => {
                            let _ = write!(out, "{c:?}");
                        }
                        None => {
                            let _ = write!(out, "{{char {bits:#x}}}");
                        }
                    },
                    Some(PNode::Uint(crate::ids::UintTy::Usize)) => {
                        let _ = write!(out, "{bits}");
                    }
                    Some(_) | None => {
                        let _ = write!(out, "{bits}");
                        stack.push(Task::Ty(ty));
                    }
                },
                PNode::Dynamic(l) => {
                    out.push_str("dyn ");
                    push_list(&mut stack, l, " + ");
                }
                PNode::ExTrait(k, l) if l.len == 0 => out.push_str(fx.name_of(k)),
                PNode::ExTrait(k, l) => {
                    out.push_str(fx.name_of(k));
                    out.push_str("<");
                    stack.push(Task::Str(">"));
                    push_list(&mut stack, l, ", ");
                }
                // An object's binding: its args follow the erased `Self`, so it prints as the trait.
                PNode::ExProj { trait_, name, args, term } if args.len == 0 => {
                    let _ = write!(out, "{}::{:x} = ", fx.name_of(trait_), name.0);
                    stack.push(Task::Ty(term));
                }
                PNode::ExProj { trait_, name, args, term } => {
                    out.push_str(fx.name_of(trait_));
                    out.push_str("<");
                    stack.push(Task::Ty(term));
                    stack.push(Task::Str(" = "));
                    stack.push(Task::Hex(name.0));
                    stack.push(Task::Str(">::"));
                    push_list(&mut stack, args, ", ");
                }
                PNode::ExAuto(k) => out.push_str(fx.name_of(k)),
                PNode::Foreign(k) => out.push_str(fx.name_of(k)),
            },
        }
    }
    out
}

/// The items of [`loops`] the cases name.
pub struct Loops {
    /// `fn sum(xs: &[u32]) -> u32`.
    pub sum: ItemKey,
    pub option: ItemKey,
}

/// What `for` over a range and over a slice reads, as `core` declares it (cut to `usize`
/// ranges and `&[T]`):
///
/// ```text
/// #[lang = "sized"] trait Sized {}
/// enum Option<T> { #[lang = "None"] None, #[lang = "Some"] Some(T) }
/// #[lang = "Range"] struct Range<Idx> { start: Idx, end: Idx }
/// trait Iterator { type Item; #[lang = "next"] fn next(&mut self) -> Option<Self::Item>; }
/// trait IntoIterator { type Item; type IntoIter: Iterator<Item = Self::Item>;
///     #[lang = "into_iter"] fn into_iter(self) -> Self::IntoIter; }
/// impl<I: Iterator> IntoIterator for I { type Item = I::Item; type IntoIter = I; }
/// impl Iterator for Range<usize> { type Item = usize; }
/// struct Iter<T> { at: *const T }
/// impl<T> Iterator for Iter<T> { type Item = &T; }          // lifetimes erased
/// impl<T> IntoIterator for &[T] { type Item = &T; type IntoIter = Iter<T>; }
/// impl<T> [T] { fn len(&self) -> usize; }
/// fn sum(xs: &[u32]) -> u32;
/// ```
pub fn loops() -> (Fx, Loops) {
    let mut world = Fx::new();
    let fx = &mut world;
    let sized = fx.tr("Sized", 1, Vec::new(), &[]);
    fx.lang(LangItem::Sized, sized);
    let p0 = fx.param(0);
    let (option, _) = fx.enum_("Option", 1, &[("None", &[]), ("Some", &[p0])]);
    let range = fx.strukt("Range", 1, &[("start", p0), ("end", p0)]);
    let iterator = fx.tr("Iterator", 1, Vec::new(), &["Item"]);
    let item = fx.alias(iterator, "Item", &[p0]);
    let opt_item = fx.adt(option, &[item]);
    let m_self = fx.r(Mutbl::Mut, p0);
    let next = fx.trait_fn(iterator, "next", true, &[m_self], opt_item);
    let into_iterator = fx.tr("IntoIterator", 1, Vec::new(), &["Item", "IntoIter"]);
    let into_iter_t = fx.alias(into_iterator, "IntoIter", &[p0]);
    let into_iter = fx.trait_fn(into_iterator, "into_iter", true, &[p0], into_iter_t);
    let i_iter = fx.bound(iterator, &[p0]);
    fx.imp(
        "impl<I: Iterator> IntoIterator for I",
        1,
        p0,
        Some((into_iterator, &[])),
        &[("Item", item), ("IntoIter", p0)],
        Vec::from([i_iter]),
    );
    let usize_ = fx.usize();
    let range_usize = fx.adt(range, &[usize_]);
    fx.imp("impl Iterator for Range<usize>", 0, range_usize, Some((iterator, &[])), &[("Item", usize_)], Vec::new());
    let ptr = fx.ty(PNode::Ptr(Mutbl::Not, p0));
    let iter = fx.strukt("Iter", 1, &[("at", ptr)]);
    let iter_t = fx.adt(iter, &[p0]);
    let r_t = fx.r(Mutbl::Not, p0);
    fx.imp("impl<T> Iterator for Iter<T>", 1, iter_t, Some((iterator, &[])), &[("Item", r_t)], Vec::new());
    let slice_t = fx.ty(PNode::Slice(p0));
    let r_slice = fx.r(Mutbl::Not, slice_t);
    fx.imp(
        "impl<T> IntoIterator for &[T]",
        1,
        r_slice,
        Some((into_iterator, &[])),
        &[("Item", r_t), ("IntoIter", iter_t)],
        Vec::new(),
    );
    let slice_impl = fx.imp("impl<T> [T]", 1, slice_t, None, &[], Vec::new());
    fx.impl_fn(slice_impl, "len", true, &[r_slice], usize_);

    fx.lang_def(LangItem::IntoIterIntoIter, Def::Fn(into_iter));
    fx.lang_def(LangItem::IteratorNext, Def::Fn(next));
    fx.lang_def(LangItem::OptionNone, Def::Ctor { adt: option, variant: 0, kind: CtorKind::Unit });
    fx.lang_def(LangItem::OptionSome, Def::Ctor { adt: option, variant: 1, kind: CtorKind::Tuple });
    fx.lang_def(LangItem::Range, Def::Adt(range));

    let u32_ = fx.u32();
    let slice_u32 = fx.ty(PNode::Slice(u32_));
    let r_slice_u32 = fx.r(Mutbl::Not, slice_u32);
    let sum = fx.func("sum", 0, &[r_slice_u32], u32_, Vec::new());
    fx.finish();
    (world, Loops { sum, option })
}

/// The items of [`show_put`] the cases name.
pub struct ShowPut {
    /// `fn line<W: Show>(&self, cx: &Cx, what: W) -> Result<(), OutError>` of `impl Out`.
    pub line: ItemKey,
    /// `fn show<P: Put + ?Sized>(&self, out: &mut P)` of `impl<T: Show + ?Sized> Show for &T`.
    pub ref_show: ItemKey,
    /// `fn hello(o: &Out, cx: &Cx) -> Result<(), OutError>`.
    pub hello: ItemKey,
    /// The trait fn `Show::show`.
    pub show: ItemKey,
}

/// The hosted hello's output path (crates/blaze-text/src/{show,put}.rs, crates/blaze-std/src/
/// out.rs), cut to what `Out::line` reads; lifetimes erased:
///
/// ```text
/// #[lang = "sized"] trait Sized {}
/// enum Result<T, E> { Ok(T), Err(E) }
/// trait Put { fn put_str(&mut self, text: &str); }
/// trait Show { fn show<P: Put + ?Sized>(&self, out: &mut P); }
/// impl Show for str {}
/// impl<T: Show + ?Sized> Show for &T { fn show<P: Put + ?Sized>(&self, out: &mut P); }
/// struct Cx {}  struct Out {}  struct OutError {}  struct Held {}
/// impl Held { fn new(out: &Out, cx: &Cx) -> Held; fn take(&mut self, bytes: &[u8]) -> bool;
///             fn end(self) -> Result<(), OutError>; }
/// impl Put for Held {}
/// impl Out { fn line(&self, cx: &Cx, what: impl Show) -> Result<(), OutError>; }
/// fn hello(o: &Out, cx: &Cx) -> Result<(), OutError>;
/// ```
/// `impl Show` in argument position is the anonymous parameter `W` with `W: Show` (and its
/// implied `Sized`).
pub fn show_put() -> (Fx, ShowPut) {
    show_put_with(true)
}

/// [`show_put`], the `&T` impl's `T: ?Sized` kept when `t_unsized`, else `T` implied `Sized`
/// (the control: `&str: Show` then fails on `str: Sized`).
pub fn show_put_with(t_unsized: bool) -> (Fx, ShowPut) {
    let mut world = Fx::new();
    let fx = &mut world;
    let sized = fx.tr("Sized", 1, Vec::new(), &[]);
    fx.lang(LangItem::Sized, sized);
    let (p0, p1) = (fx.param(0), fx.param(1));
    let (result, _) = fx.enum_("Result", 2, &[("Ok", &[p0]), ("Err", &[p1])]);
    let unit = fx.unit();
    let str_ = fx.ty(PNode::Str);
    let r_str = fx.r(Mutbl::Not, str_);

    let put = fx.tr("Put", 1, Vec::new(), &[]);
    let m_self = fx.r(Mutbl::Mut, p0);
    fx.trait_fn(put, "put_str", true, &[m_self, r_str], unit);

    let show_tr = fx.tr("Show", 1, Vec::new(), &[]);
    let r_self = fx.r(Mutbl::Not, p0);
    let m_p = fx.r(Mutbl::Mut, p1);
    let p_put = fx.bound(put, &[p1]);
    let show = fx.trait_fn_own(show_tr, "show", true, 1, &[r_self, m_p], unit, Vec::from([p_put]));
    fx.imp("impl Show for str", 0, str_, Some((show_tr, &[])), &[], Vec::new());
    let r_t = fx.r(Mutbl::Not, p0);
    let t_show = fx.bound(show_tr, &[p0]);
    let ref_impl = fx.imp("impl<T: Show + ?Sized> Show for &T", 1, r_t, Some((show_tr, &[])), &[], Vec::from([t_show]));
    if t_unsized {
        fx.unsized_param(ref_impl, 0);
    }
    let r_r_t = fx.r(Mutbl::Not, r_t);
    let ref_show = fx.impl_fn_own(ref_impl, "show", true, 1, &[r_r_t, m_p], unit, Vec::from([p_put]));

    let cx = fx.strukt("Cx", 0, &[]);
    let out = fx.strukt("Out", 0, &[]);
    let out_error = fx.strukt("OutError", 0, &[]);
    let held = fx.strukt("Held", 0, &[]);
    let (cx_t, out_t, out_error_t, held_t) = (fx.adt(cx, &[]), fx.adt(out, &[]), fx.adt(out_error, &[]), fx.adt(held, &[]));
    let (r_cx, r_out) = (fx.r(Mutbl::Not, cx_t), fx.r(Mutbl::Not, out_t));
    let res = fx.adt(result, &[unit, out_error_t]);
    let held_impl = fx.imp("impl Held", 0, held_t, None, &[], Vec::new());
    fx.impl_fn(held_impl, "new", false, &[r_out, r_cx], held_t);
    let m_held = fx.r(Mutbl::Mut, held_t);
    let u8_ = fx.u8();
    let bytes = fx.ty(PNode::Slice(u8_));
    let r_bytes = fx.r(Mutbl::Not, bytes);
    let bool_ = fx.ty(PNode::Bool);
    fx.impl_fn(held_impl, "take", true, &[m_held, r_bytes], bool_);
    fx.impl_fn(held_impl, "end", true, &[held_t], res);
    fx.imp("impl Put for Held", 0, held_t, Some((put, &[])), &[], Vec::new());

    let out_impl = fx.imp("impl Out", 0, out_t, None, &[], Vec::new());
    let w_show = fx.bound(show_tr, &[p0]);
    let w_sized = fx.bound(sized, &[p0]);
    let line = fx.impl_fn_own(out_impl, "line", true, 1, &[r_out, r_cx, p0], res, Vec::from([w_show, w_sized]));
    let hello = fx.func("hello", 0, &[r_out, r_cx], res, Vec::new());
    fx.use_trait(show_tr);
    fx.use_trait(put);
    fx.finish();
    (world, ShowPut { line, ref_show, hello, show })
}

/// The items of [`rung_7c`] the cases name.
pub struct Rung7c {
    pub main: ItemKey,
    /// `fn bad(io: Io) -> u32`: `?` in a fn whose return type is no `FromResidual`.
    pub bad: ItemKey,
    pub result: ItemKey,
    pub control_flow: ItemKey,
    pub option: ItemKey,
    /// `fn same(io: Io) -> Result<u8, Error>`: `?` on a `Result` with the same error type.
    pub same: ItemKey,
    /// `fn opt(io: Io) -> Option<u8>`: `?` on an `Option`.
    pub opt: ItemKey,
    pub from_residual_tr: ItemKey,
    /// `impl<T, E, F: From<E>> FromResidual<Result<Infallible, E>> for Result<T, F>`.
    pub result_from_residual: ItemKey,
    /// `impl<T> FromResidual<Option<Infallible>> for Option<T>`.
    pub option_from_residual: ItemKey,
}

/// The world of the ladder's rung 7c (crates/blaze-cli/tests/ladder/7c-main-io: the owner's
/// hello world on `core`'s own lang items, cut to what it uses):
///
/// ```text
/// #[lang = "sized"] trait Sized {}
/// enum Infallible {}
/// enum ControlFlow<B, C> { #[lang = "Continue"] Continue(C), #[lang = "Break"] Break(B) }
/// trait Try: FromResidual<<Self as Try>::Residual> {
///     type Output; type Residual;
///     #[lang = "from_output"] fn from_output(output: Self::Output) -> Self;
///     #[lang = "branch"] fn branch(self) -> ControlFlow<Self::Residual, Self::Output>;
/// }
/// trait FromResidual<R = <Self as Try>::Residual> {
///     #[lang = "from_residual"] fn from_residual(residual: R) -> Self;
/// }
/// trait From<T>: Sized { fn from(value: T) -> Self; }
/// enum Result<T, E> { Ok(T), Err(E) }   use Result::{Err, Ok};
/// impl<T, E> Try for Result<T, E> { type Output = T; type Residual = Result<Infallible, E>; }
/// impl<T, E, F: From<E>> FromResidual<Result<Infallible, E>> for Result<T, F> {}
/// struct Cx {}  struct Io {}  struct Out {}  struct Missing;  struct OutError;  struct Error {}
/// impl From<Missing> for Error {}  impl From<OutError> for Error {}
/// impl Io { fn need_out(&self) -> Result<Out, Missing>; }
/// impl Out { fn line(&self, cx: &Cx, text: &str) -> Result<(), OutError>; }
/// fn main(cx: &Cx, io: Io) -> Result<(), Error>;
/// fn bad(io: Io) -> u32;
/// impl<T> From<T> for T {}
/// enum Option<T> { Some(T), None }   struct Other;
/// impl<T> Try for Option<T> { type Output = T; type Residual = Option<Infallible>; }
/// impl<T> FromResidual<Option<Infallible>> for Option<T> {}
/// impl Io { fn same(&self) -> Result<u8, Error>; fn maybe(&self) -> Option<u8>;
///           fn other(&self) -> Result<u8, Other>; }
/// fn same(io: Io) -> Result<u8, Error>;   fn opt(io: Io) -> Option<u8>;
/// ```
pub fn rung_7c() -> (Fx, Rung7c) {
    rung_7c_without(None)
}

/// A `#![no_core]` world where only the Result desugaring paths are registered.
pub fn rung_7c_without_option_lang_items() -> (Fx, Rung7c) {
    let (mut fx, items) = rung_7c();
    fx.lang.retain(|(item, _)| !matches!(item, LangItem::OptionSome | LangItem::OptionNone));
    fx.lang_paths.retain(|(item, _)| !matches!(item, LangItem::OptionSome | LangItem::OptionNone));
    (fx, items)
}

/// [`rung_7c`] with the desugaring path to `drop` left unanswered (the world lacks it, as
/// front2's lang index once lacked `#[lang]` on enum variants).
pub fn rung_7c_without(drop: Option<LangItem>) -> (Fx, Rung7c) {
    let mut world = Fx::new();
    // Built through `&mut Fx`: on `Fx` itself, `fx.adt(..)` would pick `World::adt` (`&self`,
    // probed before the builder's `&mut self`).
    let fx = &mut world;
    let sized = fx.tr("Sized", 1, Vec::new(), &[]);
    fx.lang(LangItem::Sized, sized);
    let (p0, p1, p2) = (fx.param(0), fx.param(1), fx.param(2));
    let (infallible, _) = fx.enum_("Infallible", 0, &[]);
    let infallible_t = fx.adt(infallible, &[]);
    let (control_flow, _) = fx.enum_("ControlFlow", 2, &[("Continue", &[p1]), ("Break", &[p0])]);
    let (result, _) = fx.enum_("Result", 2, &[("Ok", &[p0]), ("Err", &[p1])]);
    fx.use_path("Ok", Def::Ctor { adt: result, variant: 0, kind: CtorKind::Tuple });
    fx.use_path("Err", Def::Ctor { adt: result, variant: 1, kind: CtorKind::Tuple });

    // `FromResidual` first: `Try`'s supertrait names it.
    let from_residual_tr = fx.tr("FromResidual", 2, Vec::new(), &[]);
    let from_residual = fx.trait_fn(from_residual_tr, "from_residual", false, &[p1], p0);
    // `Try`'s supertrait names `Try`'s own projection: the trait first, then its supertraits.
    let try_tr = fx.tr("Try", 1, Vec::new(), &["Output", "Residual"]);
    let residual = fx.alias(try_tr, "Residual", &[p0]);
    let output = fx.alias(try_tr, "Output", &[p0]);
    let sup = fx.bound(from_residual_tr, &[p0, residual]);
    fx.set_supers(try_tr, Vec::from([sup]));
    let cf_ret = fx.adt(control_flow, &[residual, output]);
    let branch = fx.trait_fn(try_tr, "branch", true, &[p0], cf_ret);
    let from_output = fx.trait_fn(try_tr, "from_output", false, &[output], p0);
    let sized_self = fx.bound(sized, &[p0]);
    let from_tr = fx.tr("From", 2, Vec::from([sized_self]), &[]);
    fx.lang(LangItem::From, from_tr);
    fx.trait_fn(from_tr, "from", false, &[p1], p0);

    let res_p0_p1 = fx.adt(result, &[p0, p1]);
    let res_inf_p1 = fx.adt(result, &[infallible_t, p1]);
    fx.imp(
        "impl<T, E> Try for Result<T, E>",
        2,
        res_p0_p1,
        Some((try_tr, &[])),
        &[("Output", p0), ("Residual", res_inf_p1)],
        Vec::new(),
    );
    let res_p0_p2 = fx.adt(result, &[p0, p2]);
    let from_e = fx.bound(from_tr, &[p2, p1]);
    let result_from_residual = fx.imp(
        "impl<T, E, F: From<E>> FromResidual<Result<Infallible, E>> for Result<T, F>",
        3,
        res_p0_p2,
        Some((from_residual_tr, &[res_inf_p1])),
        &[],
        Vec::from([from_e]),
    );

    let cx = fx.strukt("Cx", 0, &[]);
    let io = fx.strukt("Io", 0, &[]);
    let out = fx.strukt("Out", 0, &[]);
    let missing = fx.strukt("Missing", 0, &[]);
    let out_error = fx.strukt("OutError", 0, &[]);
    let error = fx.strukt("Error", 0, &[]);
    let (cx_t, io_t, out_t, missing_t, out_error_t, error_t) = (
        fx.adt(cx, &[]),
        fx.adt(io, &[]),
        fx.adt(out, &[]),
        fx.adt(missing, &[]),
        fx.adt(out_error, &[]),
        fx.adt(error, &[]),
    );
    fx.imp("impl<T> From<T> for T", 1, p0, Some((from_tr, &[p0])), &[], Vec::new());
    fx.imp("impl From<Missing> for Error", 0, error_t, Some((from_tr, &[missing_t])), &[], Vec::new());
    fx.imp("impl From<OutError> for Error", 0, error_t, Some((from_tr, &[out_error_t])), &[], Vec::new());
    let io_impl = fx.imp("impl Io", 0, io_t, None, &[], Vec::new());
    let r_io = fx.r(Mutbl::Not, io_t);
    let res_out_missing = fx.adt(result, &[out_t, missing_t]);
    fx.impl_fn(io_impl, "need_out", true, &[r_io], res_out_missing);
    let out_impl = fx.imp("impl Out", 0, out_t, None, &[], Vec::new());
    let r_out = fx.r(Mutbl::Not, out_t);
    let r_cx = fx.r(Mutbl::Not, cx_t);
    let str_ = fx.ty(PNode::Str);
    let r_str = fx.r(Mutbl::Not, str_);
    let unit = fx.unit();
    let res_unit_out_error = fx.adt(result, &[unit, out_error_t]);
    fx.impl_fn(out_impl, "line", true, &[r_out, r_cx, r_str], res_unit_out_error);

    let option = fx.option_with_ok_or(result, drop);
    let opt_p0 = fx.adt(option, &[p0]);
    let opt_inf = fx.adt(option, &[infallible_t]);
    fx.imp("impl<T> Try for Option<T>", 1, opt_p0, Some((try_tr, &[])), &[("Output", p0), ("Residual", opt_inf)], Vec::new());
    let option_from_residual = fx.imp(
        "impl<T> FromResidual<Option<Infallible>> for Option<T>",
        1,
        opt_p0,
        Some((from_residual_tr, &[opt_inf])),
        &[],
        Vec::new(),
    );
    let other = fx.strukt("Other", 0, &[]);
    let other_t = fx.adt(other, &[]);
    let u8_ = fx.ty(PNode::Uint(crate::ids::UintTy::U8));
    let res_u8_error = fx.adt(result, &[u8_, error_t]);
    let opt_u8 = fx.adt(option, &[u8_]);
    let res_u8_other = fx.adt(result, &[u8_, other_t]);
    fx.impl_fn(io_impl, "same", true, &[r_io], res_u8_error);
    fx.impl_fn(io_impl, "maybe", true, &[r_io], opt_u8);
    fx.impl_fn(io_impl, "other", true, &[r_io], res_u8_other);

    let paths = [
        (LangItem::TryTraitBranch, Def::Fn(branch)),
        (LangItem::TryTraitFromResidual, Def::Fn(from_residual)),
        (LangItem::TryTraitFromOutput, Def::Fn(from_output)),
        (LangItem::ControlFlowContinue, Def::Ctor { adt: control_flow, variant: 0, kind: CtorKind::Tuple }),
        (LangItem::ControlFlowBreak, Def::Ctor { adt: control_flow, variant: 1, kind: CtorKind::Tuple }),
    ];
    for (l, def) in paths {
        if Some(l) != drop {
            fx.lang_def(l, def);
        }
    }

    let res_unit_error = fx.adt(result, &[unit, error_t]);
    let main = fx.func("main", 0, &[r_cx, io_t], res_unit_error, Vec::new());
    let u32_ = fx.u32();
    let bad = fx.func("bad", 0, &[io_t], u32_, Vec::new());
    let same = fx.func("same", 0, &[io_t], res_u8_error, Vec::new());
    let opt = fx.func("opt", 0, &[io_t], opt_u8, Vec::new());
    fx.finish();
    (world, Rung7c { main, bad, result, control_flow, option, same, opt, from_residual_tr, result_from_residual, option_from_residual })
}
