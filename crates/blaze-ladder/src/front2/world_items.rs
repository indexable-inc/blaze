//! The checker's `World` over the [`Store`] for one body (step 3): every answer is read from
//! the store, the names library or the program's [`Index`]; a record the store does not hold
//! yet is `Missing`, and the [`Fill`] that makes it is noted for the check loop
//! ([`super::check`]), which makes it and checks the body again. A question this front end
//! cannot answer yet is a [`Gap`] naming the item: noted, answered `Missing`, and the loop
//! stops with it (never answered wrongly).
//!
//! Paths and traits in scope are in [`super::world_paths`]; this file is the item records.

extern crate alloc;

use self::alloc::{alloc::Global, vec::Vec};
use core::cell::{Cell, RefCell};

use blaze_id::ItemKey as LibKey;
use blaze_scope::resolve::{At, Names};
use blaze_surface::ItemDetail;
use blaze_typeck as tc;
use blaze_typeck::{
    AssocItem, AssocKind, AssocParent, Def, Fetch, FnSig, Hidden, ImplHeader, ItemKey, LangItem, Missing, Name, PTy, PTys, PathIdx,
    Predicates, ScopeId, Seal, Shape, TraitDef, TypeAttrs, World,
};

use super::buckets::{Buckets, Seen, Unseen};
use super::fill::FillError;
use super::heads::{Seeded, Store, Want};
use super::index::Index;
use super::keys::{Keys, MemberKind, Origin, checker_of};
use super::langs::{lang_name, trait_lang};
use super::spell::{Spelling, Unspelled};
use super::types::{Heads, SelfTy};
use super::source::NamesSource;
use crate::guarded::OwnedVec;
use crate::resolve::{Paths, ResolveError};

/// How many heads one question of a seeded body's world imports at most before its answer
/// ([`BodyWorld::again`]; rule 18).
pub const MOST_IMPORTS_A_QUESTION: usize = 256;

/// What the check loop makes before it checks the body again.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fill {
    Store(Want),
    /// The headers of the impls that can answer a trait at a shape, then the answer: of the
    /// impls the asker sees (buckets.rs [`Seen`]: a checked body's crate's link closure).
    Impls(ItemKey, Shape, Seen),
    /// The headers of the inherent impls of a shape that declare an item of the name, then
    /// the shape's items of that name. The name filters first, as rustc finds an inherent item
    /// by name before it unifies self types: `impl Uint<{ <U1792>::LIMBS / 2 }> { fn concat }`
    /// is no candidate of `LIMBS`, so evaluating its header's constant never needs its own header.
    Inherent(Shape, Name),
    /// A callee whose return signature contains `_` (`-> _`, `-> Option<_>`, `-> Result<T, _>`)
    /// and whose body must be checked first to infer its concrete return type.
    InferredOutput(ItemKey),
    /// Evaluate a free or ground associated scalar between checks.
    ConstValue(LibKey),
    /// A `where const { COND }` condition (`cond`, ground-args digest) whose truth value must
    /// be evaluated at the ground arguments queued in `Store::where_const_pending`.
    ConstHolds(ItemKey, u64),
    /// An opaque type (including a TAIT alias's `#[define_opaque(..)]` opaque) whose defining
    /// body must be checked and filed into `Store::hidden` before a `Reveal::All` question can
    /// read its hidden type.
    DefineOpaque(ItemKey),
    /// A body whose closures or coroutines are named by a foreign type (e.g. an RPIT or closure
    /// passed across workers or warm code-cache hits) and must be filed into `Store::closures`
    /// and `Store::hidden` before a `Reveal::All` question can read them.
    OwnerBody(ItemKey),
}

/// A question this front end cannot answer yet, by the item it is about.
#[derive(Clone, Debug)]
pub enum Gap {
    Key(Box<super::keys::KeyClash>),
    /// The item has a `where const` condition: conditions are collected, not yet clauses.
    WhereConst(ItemKey),
    /// A constructor fn's key that no variant of its type's made head carries (or a variant in
    /// no enum): the head and the key disagree.
    CtorFn(ItemKey),
    /// A body path through a built-in type (`u32::MAX`): the checker's `Def` has no primitive
    /// type for a type-relative path to start from (the type checker's lane).
    BuiltinTypePath(Box<str>),
    /// A lang item's path the world cannot answer, and why.
    Lang(tc::LangItem, &'static str),
    /// A const's value, an opaque type's hidden type, a `where const` condition's value.
    BodyRecord(tc::Question),
    /// A type alias named in a body path whose aliased type is no path `Def` (an ADT with
    /// arguments other than the alias's own parameters in order: `type A<T> = B<T, X>`): the
    /// checker's `Def` has no form for a type with its arguments fixed.
    TypeAlias(LibKey),
    /// A type alias named in a body path whose head was refused: the alias and why.
    AliasHead(LibKey, Box<str>),
    /// An associated type of an impl, asked as an associated item (its key is not made yet).
    ImplAssocType(ItemKey, Name),
    /// A const term of the body `owner` (a const generic argument, a repeat length) that its
    /// conversion left a hole (blaze-typeck `zir::TypeckBody::const_gaps`): why, and where in the
    /// item's text the constant is written. The body was checked with a const variable
    /// there, which unifies with any value: its check is no answer.
    BodyConst { owner: ItemKey, gap: blaze_typeck::zir::ConstGap },
    /// A name the body's lowering holds no text for.
    Unspelled(Unspelled),
    /// The names library named an item with no text (a gap in the library, not the program).
    Resolve(ResolveError),
    /// The key map holds no row for the key.
    Fill(FillError),
    /// A lang variant in no enum of its crate.
    VariantOfNoEnum(LibKey),
    /// An auto trait of an opaque whose hidden type could not be given
    /// ([`super::opaque_auto::HiddenFail`]: its defining body's refusal, or the E0391 cycle).
    Hidden(super::opaque_auto::HiddenFail),
    /// A reveal requested the opaque's row, but the producer has supplied no hidden type.
    HiddenRow { opaque: ItemKey, owner: ItemKey, ordinal: u32, path: Box<str> },
    /// The producer's filed row gives no facts of this coroutine to this reader: `why`.
    CoroutineRow { reader: ItemKey, owner: ItemKey, ordinal: u32, path: Box<str>, why: &'static str },
    /// An impl whose trait path the names do not resolve as written (so it was a candidate of
    /// every question) and whose header could not be made: the header's error.
    UnreadImpl(LibKey, Box<str>),
    /// A candidate impl of the question asked (its trait and self type's shape were read: it
    /// may answer it) whose header was refused: the impl, its place (`file:line`) and why. The
    /// answer without it could be wrong, so the question is this gap.
    RefusedImpl { impl_: LibKey, place: Box<str>, why: Box<str> },
    /// A member fn whose signature could not be made (its container's head is made without
    /// it): the signature's error. Only a body that uses it stops on it.
    FnHead(ItemKey, Box<str>),
    /// A body names an item declared in a block whose form has no record here yet.
    Local(super::locals::LocalGap),
    /// A closure of ANOTHER body with no answer from its owner's checked record
    /// ([`super::foreign_closures`]): the owner, the ordinal, and the text naming the owner
    /// by its path and why.
    ForeignClosure { owner: ItemKey, ordinal: u32, text: Box<str> },
    /// A question refused by what its key is ([`super::by_origin::KindGap`]): a made want with
    /// no answer, a variant index past its ADT's, an unfiled anonymous constant, ..
    Kind(super::by_origin::KindGap),
    /// The body path at `path` (its index in the checked body): `why` its mark gives it no
    /// site (blaze-zir `mark_site::SiteRefused`), or `None`: the world holds no mark row
    /// for it (made without the body's `path_marks`).
    Site { path: u32, why: Option<blaze_zir::body::mark_site::SiteRefused> },
    /// A base-less struct expression (`S { a: 1, .. }`) of an ADT whose head row was filed
    /// without its field defaults (every maker files both: heads.rs `Store::adt`, and a head
    /// record carries them since form 8, head_record.rs).
    FieldDefaults(ItemKey),
    /// The crates whose impls a checked body sees were not told (buckets.rs [`Unseen`]).
    Sight(Unseen),
    /// Whether the body may name member `name` of inherent impl `impl_` could not be told
    /// (`World::member_visible`): why (a `pub(in path)` in the impl's crate, a module chain
    /// the names do not hold, no frame for the impl).
    MemberVisibility { impl_: ItemKey, name: Name, why: &'static str },
    /// Whether the body may name field `name` of struct or union `adt` could not be told
    /// (`World::member_visible`): why (a `pub(in path)` in the ADT's crate, a module chain the
    /// names do not hold, no module for the ADT).
    FieldVisibility { adt: ItemKey, name: Name, why: &'static str },
    /// Trait method `method` was asked at ground arguments (check.rs `resolve_instance_full`,
    /// a comptime call's impl) and its trait `trait_` has no library key to resolve it in (a
    /// trait declared in a block): never read as "no impl".
    NoTraitModule { trait_: ItemKey, method: ItemKey },
    /// Whether member `name` of inherent impl `impl_` is unstable under a feature the body's
    /// crate does not turn on could not be told (`World::member_unstable`): why.
    MemberStability { impl_: ItemKey, name: Name, why: &'static str },
    /// An import through the one ask (`AsksMet::Once`, front2 asks.rs) was refused: the need
    /// and why.
    Ask(super::asks::AskRefused),
    /// Mutual recursion cycle while inferring a return-type `_` placeholder (`-> _`, `Result<T, _>`):
    /// add an explicit return/error type to break the cycle.
    InferredOutputCycle { owner: ItemKey, callee: ItemKey },
    /// A callee's inferred return/error type `_` could not be resolved from its body.
    InferredOutputFailed { item: ItemKey, why: &'static str },
}

impl core::fmt::Display for Gap {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Gap::WhereConst(k) => write!(f, "item {k:?} has a `where const` condition, not yet a checker clause"),
            Gap::Key(error) => write!(f, "{error}"),
            Gap::CtorFn(k) => write!(f, "the constructor fn {k:?} is in no variant of its type's head"),
            Gap::Lang(item, why) => write!(f, "the path of lang item {item:?}: {why}"),
            Gap::BuiltinTypePath(p) => write!(f, "the body path `{p}` starts at a built-in type; the checker's `Def` has no primitive type to resolve it on"),
            Gap::BodyRecord(q) => write!(f, "the body record {q:?} (a const's value, a hidden type, a condition) is not made yet"),
            Gap::TypeAlias(k) => write!(f, "the type alias {k:x} named in a body path aliases a type with fixed arguments; the checker's `Def` has no form for it"),
            Gap::AliasHead(k, why) => write!(f, "the type alias {k:x} named in a body path has a refused head: {why}"),
            Gap::ImplAssocType(k, n) => write!(f, "the associated type {n:?} of impl {k:?} has no key yet"),
            Gap::BodyConst { owner, gap } => {
                use blaze_typeck::zir::{ConstGapWhy, ConstSite};
                let site = match gap.site {
                    ConstSite::Arg => "const argument",
                    ConstSite::RepeatLen => "array repeat length",
                    ConstSite::LegacyArg => "legacy const generic argument",
                };
                let why = match gap.why {
                    ConstGapWhy::NoEvaluator => "its converter evaluates no constant",
                    ConstGapWhy::OverGeneric => "a constant expression over a generic parameter (the checker's type form has no node for an unevaluated expression)",
                    ConstGapWhy::AnonInBody(_) => "an anonymous constant whose type is unknown in this body",
                    ConstGapWhy::NegativeNoSuffix => "a negated literal with no suffix (its bits wait for the parameter's type)",
                };
                write!(f, "the {site} at {}..{} of the body {owner:?} has no value yet: {why}", gap.range.start, gap.range.end)?;
                match gap.why {
                    ConstGapWhy::AnonInBody(text) if !text.text().is_empty() => write!(f, ": `{text}`"),
                    ConstGapWhy::AnonInBody(_) | ConstGapWhy::NoEvaluator | ConstGapWhy::OverGeneric | ConstGapWhy::NegativeNoSuffix => Ok(()),
                }
            }
            Gap::Unspelled(u) => write!(f, "the body names {:?}, whose text its lowering does not hold", u.0),
            Gap::Resolve(e) => write!(f, "{e}"),
            Gap::Fill(e) => write!(f, "{e}"),
            Gap::VariantOfNoEnum(k) => write!(f, "the lang variant {k:x} is in no enum of its crate"),
            Gap::Hidden(super::opaque_auto::HiddenFail::NoHead { opaque }) => write!(f, "the opaque type {opaque:?} has no defining-owner row in the loaded heads"),
            Gap::Hidden(h) => write!(f, "{h}"),
            Gap::HiddenRow { opaque, owner, ordinal, path } => write!(f, "the hidden-type row for return opaque #{ordinal} ({opaque:?}) of {path} ({owner:?}) is unavailable"),
            Gap::CoroutineRow { reader, owner, ordinal, path, why } => write!(
                f, "item {reader:?} needs the checked output and stored types of coroutine #{ordinal} of {path} ({owner:?}): {why}: {}", tc::EXTERNAL_WITNESS_GAP
            ),
            Gap::FnHead(k, why) => write!(f, "the member fn {k:?} has no signature: {why}"),
            Gap::Local(g) => write!(f, "{g}"),
            Gap::UnreadImpl(k, why) => write!(f, "the impl {k:x}, a candidate filed without its trait or self type (unread as written), has no header: {why}"),
            Gap::RefusedImpl { impl_, place, why } => write!(f, "the impl {impl_:x} at {place}, a candidate of this question, has a refused header: {why}"),
            Gap::ForeignClosure { text, .. } => write!(f, "{text}"),
            Gap::Kind(g) => write!(f, "{g}"),
            Gap::Site { path, why: Some(why) } => write!(f, "the body path {path}: {why}"),
            Gap::Site { path, why: None } => write!(f, "the body path {path} has no mark row in the world (made without the body's `path_marks`)"),
            Gap::FieldDefaults(k) => write!(f, "the field defaults of ADT {k:?}, read by a base-less `S {{ a: 1, .. }}`: its head row was filed without them"),
            Gap::Sight(why) => write!(f, "{why}"),
            Gap::MemberVisibility { impl_, name, why } => {
                write!(f, "whether the body may name the member {name:?} of inherent impl {impl_:?} (the Reference, \"Visibility and privacy\"): {why}")
            }
            Gap::FieldVisibility { adt, name, why } => {
                write!(f, "whether the body may name the field {name:?} of ADT {adt:?} (the Reference, \"Visibility and privacy\"): {why}")
            }
            Gap::NoTraitModule { trait_, method } => {
                write!(f, "the impl of trait method {method:?} at ground arguments: its trait {trait_:?} has no library key to resolve it in (check.rs `resolve_instance_full`)")
            }
            Gap::MemberStability { impl_, name, why } => {
                write!(f, "whether the member {name:?} of inherent impl {impl_:?} is unstable under a feature this crate does not turn on (rustc's `eval_stability`): {why}")
            }
            Gap::Ask(refused) => write!(f, "{refused}"),
            Gap::InferredOutputCycle { owner, callee } => write!(
                f,
                "cycle (E0391) inferring return/error type `_` between {owner:?} and {callee:?}; add an explicit return or error type to break the cycle"
            ),
            Gap::InferredOutputFailed { item, why } => write!(
                f,
                "could not infer return/error type `_` for {item:?}: {why}"
            ),
        }
    }
}

/// Where item `key` is written, as `file:line`: an item a macro made is placed at its call (at
/// most 16 expansions out); "(no file place)" where the names library holds no place.
pub fn item_place(names: &Names<'_>, key: LibKey) -> Box<str> {
    let Some(cn) = names.crate_of(key).and_then(|krate| names.try_krate(krate)) else { return "(no crate)".into() };
    let mut k = key;
    let mut text = names.item_text(k).map_or(0, |t| t.text.as_ptr().addr());
    for _ in 0..16 {
        let Some(p) = names.place(k) else { break };
        let Some((base, _)) = cn.outline_at(p.at) else { break };
        let b = base.as_ptr().addr();
        let off = if text >= b && text <= b + base.len() { text - b } else { 0 };
        match p.at {
            At::File(f) => {
                let line = base.as_bytes().iter().take(off).filter(|c| **c == b'\n').count() + 1;
                let path = usize::try_from(f).ok().and_then(|i| cn.files.get(i)).map_or("?", |s| s.path);
                return format!("{path}:{line}").into_boxed_str();
            }
            At::Expansion(call) => {
                k = call;
                text = names.item_text(call).map_or(0, |t| t.text.as_ptr().addr());
            }
        }
    }
    "(no file place)".into()
}

/// The world one body is checked in, its names from the source `S` ([`NamesSource`]: the
/// solved names by default, or each crate's records).
pub struct BodyWorld<'w, 'n, S = &'n Names<'n>> {
    pub names: S,
    pub keys: &'w Keys,
    pub index: &'w Index<'n>,
    pub store: &'w Store<'n>,
    /// `None` until the loop made them.
    pub buckets: Option<&'w Buckets>,
    /// The body's checker key: whose local items its blocks hold ([`super::locals`]).
    pub owner: ItemKey,
    /// The body's module, its generic parameters by name and its `Self`.
    pub module: LibKey,
    pub params: &'w [(Name, u32)],
    pub self_: &'w SelfTy,
    pub spell: &'w Spelling<'w>,
    /// The traits in scope at the body's module, sorted (checker keys).
    pub traits: &'w [ItemKey],
    /// The traits in scope at the body's blocks whose list is not `traits` (a block's `use`).
    pub blocks: &'w super::block_traits::BlockTraits,
    /// Parallel to the body's paths (blaze-typeck `zir::TypeckBody::path_marks`): where each is
    /// read ([`Self::path`], by `blaze_zir::body::mark_site::site_of`). Empty for a world that
    /// resolves no path (a projection's, a selection's): a path asked there is a gap.
    pub path_marks: &'w [Option<blaze_zir::body::mark_site::TextMark>],
    /// Parallel to the same paths: the namespace each is resolved in (blaze-zir
    /// `TypeckBody::path_ns`; rustc `PathSource::namespace`). Empty where `path_marks` is.
    pub path_ns: &'w [blaze_typeck::zir::PathNs],
    pub fills: RefCell<Vec<Fill, Global>>,
    pub gaps: RefCell<Vec<Gap, Global>>,
    /// Which opaques this world answers the hidden type of: a body's check sees only its leak
    /// list's, a resolution at ground arguments after checking sees every one.
    pub reveal: super::opaque_auto::Reveal,
}

/// `f` over the world of the ctor `ctor`, a fn row with no body: its types are its ADT's, so
/// the questions the back half asks while building it (the ADT's `Drop` impl and layout facts,
/// a selection or a projection at ground arguments, a callee's instance) are asked in the ADT's
/// own scope. No path is resolved there (no body has paths), no parameter is in scope (every
/// question is at ground arguments) and every opaque is its hidden type, as in a built body's
/// world after its check. Head replay can also use a held function or a trait as
/// its owner. An unknown owner or module refuses the request before making a world.
///
/// What the questions found unmade (`fills`) or refused (`gaps`) is handed to the program's
/// `asked` and `asked_gaps`, as a body's world hands its own (program.rs `in_world`). Before,
/// this world was dropped with them: a ctor's `Missing` (an ADT's `Drop` bucket no check made)
/// reached `make_asked` with nothing to make, and the instance was refused by the bare "the
/// world has no answer to ..", which no round could fill (rule 3: nothing quietly dropped).
pub(super) fn ctor_world<'n, S: NamesSource<'n>, T>(
    names: S,
    keys: &Keys,
    index: &Index<'n>,
    store: &Store<'n>,
    buckets: Option<&Buckets>,
    ctor: ItemKey,
    asked: &RefCell<Vec<Fill, Global>>,
    asked_gaps: &RefCell<Vec<Gap, Global>>,
    f: impl FnOnce(&BodyWorld<'_, 'n, S>) -> T,
) -> Result<T, tc::ResolveError> {
    let refused = tc::ResolveError::Missing(tc::Question::FnSig(ctor));
    // A ctor's world is its ADT's. The other bodiless row that builds calls is a trait's method
    // tabled for a function the language gives (the lang `Clone::clone` at a tuple or a
    // closure, clone_shim.rs `language_clone`: each field's `clone` is resolved here): its
    // world is its trait's. Every question it asks is at ground arguments (`Reveal::All`, the
    // whole program's impls: coherence makes the answer the same in every world).
    // A fn row with a head and no live body: the world of its own module, for the same reason
    // (every question at ground arguments). Asked only by a found code entry's read list asked
    // again before any body is checked (run/make_one.rs `verify_instance`: its `Resolve`,
    // `DropImpl` and `Normalize` rows); a make checks its fn first, so its world is the body's.
    let at = match store.ctors.get(&ctor) {
        Some(c) => c.adt,
        None => match keys.origin(ctor) {
            Some(super::keys::Origin::Member { container, .. }) if super::heads::is_trait_container(names, keys, store, *container) => *container,
            // An impl's fn: the impl's module, as its library item.
            Some(super::keys::Origin::Member { container, .. }) if store.fns.contains_key(&ctor) => *container,
            // A semantic read of a trait's attributes has no callable owner
            // when replayed in isolation (ProjectWorld::attrs_holds).
            Some(_) | None if store.fns.contains_key(&ctor) || super::heads::is_trait_container(names, keys, store, ctor) => ctor,
            Some(_) | None => return Err(refused),
        },
    };
    let Some(module) = keys.library_in(names, at) else { return Err(refused) };
    let spell = Spelling::fixed();
    let blocks = super::block_traits::BlockTraits::module(store.work_alloc());
    let self_ = SelfTy::None;
    let world = BodyWorld {
        names,
        keys,
        index,
        store,
        buckets,
        owner: ctor,
        module,
        params: &[],
        self_: &self_,
        spell: &spell,
        traits: &[],
        blocks: &blocks,
        path_marks: &[],
        path_ns: &[],
        fills: RefCell::new(Vec::new_in(Global)),
        gaps: RefCell::new(Vec::new_in(Global)),
        reveal: super::opaque_auto::Reveal::All,
    };
    let out = f(&world);
    asked.borrow_mut().extend(world.fills.into_inner());
    asked_gaps.borrow_mut().extend(world.gaps.into_inner());
    Ok(out)
}

#[cfg(test)]
#[test]
fn variant_attributes_and_indexed_field_visibility_across_crates() {
    use super::index::IndexIn;
    use super::tables::head_tests::{a, cells, world_of};

    let (names, sized, frame) = world_of(r#"#![no_std]
        pub enum Message {
            #[non_exhaustive] Unit,
            #[non_exhaustive] Tuple(u32),
            #[non_exhaustive] Record { value: u32 },
            Open,
        }
        pub struct Packet { pub first: u32, hidden: u32, pub last: u32 }
    "#);
    let foreign = crate::must_some(names.crate_of(crate::must_some(sized, "fixture Sized")), "core crate");
    let shared: &'static IndexIn = frame.alloc(
        crate::must_ok(IndexIn::from_source_in(names, &[0, foreign], blaze_own::testing::heap().shared()), "fixture index"),
    );
    let index = shared.borrow();
    names.name_lang_crates(index.scope());
    let mut keys = Keys::new_in(a());
    let mut store = Store::new(sized, frame, a());
    for want in cells(names).iter().copied() {
        crate::must_ok(store.ensure(names, &mut keys, want), "fixture head");
    }
    let blocks = super::block_traits::BlockTraits::module(a());
    let spell = Spelling::fixed();
    for krate in [0, foreign] {
        let module = crate::must_some(names.root_module(krate), "fixture module");
        let world = BodyWorld {
            names, keys: &keys, index: &index, store: &store, buckets: None,
            owner: checker_of(module), module, params: &[], self_: &SelfTy::None,
            spell: &spell, traits: &[], blocks: &blocks, path_marks: &[], path_ns: &[],
            fills: RefCell::new(Vec::new_in(Global)), gaps: RefCell::new(Vec::new_in(Global)),
            reveal: super::opaque_auto::Reveal::InBody,
        };
        assert!(world.supports_variant_attrs());
        let (key, message) = crate::must_some(store.adts.iter().find(|(_, row)| row.kind == tc::AdtKind::Enum), "Message");
        assert_eq!(world.same_crate_once(*key), Ok(krate == 0));
        assert_eq!(crate::must_ok(world.attrs_once(*key), "Message attributes").0 & TypeAttrs::NON_EXHAUSTIVE, 0);
        assert_eq!(message.variants.len(), 4);
        for variant in message.variants.iter() {
            let expected = if variant.name == Name::of("Open") { 0 } else { TypeAttrs::NON_EXHAUSTIVE };
            assert_eq!(world.attrs_once(variant.key), Ok(TypeAttrs(expected)));
        }
        let (packet, row) = crate::must_some(store.adts.iter().find(|(_, row)| row.kind == tc::AdtKind::Struct), "Packet");
        for (at, name) in ["first", "hidden", "last"].iter().enumerate() {
            let field = Name::of(name);
            assert_eq!(row.field_index.0.get(&field), Some(&at));
            assert_eq!(world.member_visible_once(*packet, field), Ok(at != 1 || krate == 0));
        }
        assert_eq!(world.member_visible_once(*packet, Name::of("missing")), Ok(true));
    }
}

#[cfg(test)]
#[test]
fn variant_construction_checks_the_marker_and_the_defining_crate() {
    use super::project::{BodyRef, ProjectWorld};
    use super::tables::head_tests::{CORE, CORE_AT, a, paired_world_with_core};

    const ENUMS: &str = r#"
        pub enum Message {
            #[non_exhaustive] Unit,
            #[non_exhaustive] Tuple(u32),
            #[non_exhaustive] Record { value: u32 },
        }
        #[non_exhaustive]
        pub enum Extensible { Unit, Tuple(u32), Record { value: u32 } }
    "#;
    const BODIES: &str = r#"
        pub fn unit() -> Message { Message::Unit }
        pub fn tuple() -> Message { Message::Tuple(1u32) }
        pub fn record() -> Message { Message::Record { value: 1u32 } }
        pub fn open_unit() -> Extensible { Extensible::Unit }
        pub fn open_tuple() -> Extensible { Extensible::Tuple(1u32) }
        pub fn open_record() -> Extensible { Extensible::Record { value: 1u32 } }
    "#;

    // Move only the declarations across the crate boundary. The constructors
    // of an extensible enum remain usable unless the variant itself is marked.
    for foreign in [false, true] {
        let declarations = if foreign { "use core::Message; use core::Extensible;" } else { ENUMS };
        let app: &'static str = alloc::format!("#![no_std]\n{declarations}\n{BODIES}").leak();
        let core: &'static str = if foreign { alloc::format!("{CORE}\n{ENUMS}").leak() } else { CORE };
        let (solved, records, frame) = paired_world_with_core(app, core);
        let mut world = crate::must_ok(ProjectWorld::from_records(records, frame, &[CORE_AT], a()), "project world");
        for (name, marked) in [
            ("unit", true), ("tuple", true), ("record", true),
            ("open_unit", false), ("open_tuple", false), ("open_record", false),
        ] {
            let key = solved.items(0)
                .find_map(|(key, _, _)| (solved.item_text(key)?.name == Some(name)).then_some(key))
                .unwrap_or_else(|| panic!("missing fixture fn {name}"));
            let verdict = world.check(BodyRef::Free(key), a());
            assert!(records.errors().is_empty(), "{:?}", records.errors().as_slice());
            assert!(verdict.gaps.is_empty() && verdict.refused.is_none() && verdict.undecided.is_empty(),
                "{name} foreign={foreign}: {verdict:?}");
            if foreign && marked {
                assert_eq!(verdict.diagnostics.len(), 1, "{name}: {verdict:?}");
                assert_eq!(verdict.diagnostics[0].code, "E0063", "{name}: {verdict:?}");
            } else {
                assert!(verdict.is_clean(), "{name} foreign={foreign}: {verdict:?}");
            }
        }
    }
}

#[cfg(test)]
#[test]
fn checked_scopes_partition_one_cache_and_track_impl_edits() {
    use super::index::IndexIn;
    use super::tables::head_tests::{Src, a, world_of};

    const WITH_IMPL: &str = "#![no_std]\npub trait Marker        {} impl Marker for u8 {}";
    let initial = world_of(WITH_IMPL);
    let (base, sized_key, owner) = initial;
    let core_at = crate::must_some(base.crate_of(crate::must_some(sized_key, "fixture Sized")), "core crate");
    let shared: &'static IndexIn = owner.alloc(
        crate::must_ok(IndexIn::from_source_in(base, &[0, core_at], blaze_own::testing::heap().shared()), "fixture index"),
    );
    let scopes = |(names, sized, frame): (Src, Option<LibKey>, &'static blaze_mem::Frame)| {
        assert_eq!(names.crate_key(0), base.crate_key(0));
        assert_eq!(names.crate_key(core_at), base.crate_key(core_at));
        assert_eq!(sized, sized_key);
        let index = shared.borrow();
        names.name_lang_crates(index.scope());
        let keys = Keys::new_in(a());
        let store = Store::new(sized, frame, a());
        let blocks = super::block_traits::BlockTraits::module(a());
        let spell = Spelling::fixed();
        let body = |krate| {
            let module = crate::must_some(names.root_module(krate), "fixture crate");
            BodyWorld {
                names, keys: &keys, index: &index, store: &store, buckets: None,
                owner: checker_of(module), module, params: &[], self_: &SelfTy::None,
                spell: &spell, traits: &[], blocks: &blocks, path_marks: &[], path_ns: &[],
                fills: RefCell::new(Vec::new_in(Global)), gaps: RefCell::new(Vec::new_in(Global)),
                reveal: super::opaque_auto::Reveal::InBody,
            }
        };
        let app = body(0);
        let core_body = body(core_at);
        assert!(core::ptr::eq(
            crate::must_some(app.obligation_cache(), "app cache"),
            crate::must_some(core_body.obligation_cache(), "core cache"),
        ));
        let app_scope = crate::must_some(app.impl_scope_fingerprint(), "app snapshot");
        let core_scope = crate::must_some(core_body.impl_scope_fingerprint(), "core snapshot");
        // Every shared table compares the full scope, even on a slot collision.
        assert_ne!(app_scope, core_scope, "core cannot see the downstream impl");
        (app_scope, core_scope)
    };

    let original = scopes(initial);
    assert_eq!(original, scopes(world_of(WITH_IMPL)));
    assert_ne!(original.0, scopes(world_of("#![no_std]\npub trait Marker        {}")).0);
    // Keep the impl text and its offset fixed. Only the supertrait changes.
    let changed = scopes(world_of("#![no_std]\npub trait Marker: Sized {} impl Marker for u8 {}"));
    assert_ne!(original.0, changed.0);
    assert_eq!(original, scopes(initial));
}

#[cfg(test)]
#[test]
fn lint_only_adt_and_trait_reads_replay_in_a_fresh_world() {
    use super::project::ProjectWorld;
    use super::tables::head_tests::{CORE, CORE_AT, a, cells, paired_world_with_core};
    use tc::{Question, ReadList, Replay};

    let fixture = |attribute: &str, scalar: &str| {
        let app = alloc::format!("#![no_std]
            {attribute} pub trait Clock {{}}
            pub struct Payload<T> {{ source: (T, *const {scalar}), extra: T }}
            pub fn observe<T: Clock>(clock: &T) {{}}
        ").leak();
        let (names, records, frame) = paired_world_with_core(app, CORE);
        let mut project = crate::must_ok(ProjectWorld::from_records(records, frame, &[CORE_AT], a()), "project");
        for want in cells(records).iter().copied() {
            crate::must_ok(project.store.ensure(records, &mut project.front.keys, want), "head");
        }
        let key = |name: &str| checker_of(crate::must_some(names.items(0).find_map(|(key, _, _)| {
            (names.item_text(key)?.name == Some(name)).then_some(key)
        }), name));
        (project, key("observe"), key("Clock"), key("Payload"))
    };
    let marked = "#[blaze::capability]";
    let (original, owner, clock, payload) = fixture(marked, "u8");
    // Ask the same world methods as semantic_lints. No checker read is
    // available to shadow a wrong digest in the supplemental list.
    let empty = ReadList { rows: blaze_own::Soa::with_capacity_in(0, a()) };
    let pending = crate::must_ok(ctor_world(
        original.front.names, &original.front.keys, &original.front.index, &original.store, None, owner,
        &RefCell::new(Vec::new_in(Global)), &RefCell::new(Vec::new_in(Global)), |world| {
            assert!(world.store.lint_reads.replace(Some(LintReads::new(a()))).is_none());
            assert!(crate::must_ok(world.lint_adt(payload), "payload").is_some());
            assert!(crate::must_ok(world.lint_attrs(clock), "bound").is_capability());
            crate::must_some(world.store.lint_reads.take(), "lint reads")
        },
    ), "owner");
    let mut answers = crate::must_ok(pending.finish(&original.store, &empty, a()), "lint digests");
    answers.sort_unstable_by_key(|&(q, _)| q);
    let mut rows = blaze_own::Soa::with_capacity_in(2, a());
    for &row in answers.iter() {
        rows.push(row);
    }
    let kept = ReadList { rows };
    assert!(kept.holds(&Question::Adt(payload)) && kept.holds(&Question::Attrs(clock)));
    let bound_answer = crate::must_some(kept.hash_of(&Question::Attrs(clock)), "trait attributes");
    for (attr, scalar, expected) in [
        (marked, "u8", Replay::Holds),
        ("", "u8", Replay::Moved(Question::Attrs(clock))),
        (marked, "u16", Replay::Moved(Question::Adt(payload))),
    ] {
        let (today, observer, bound, error) = fixture(attr, scalar);
        assert_eq!((observer, bound, error), (owner, clock, payload));
        assert_eq!(today.replay_head_reads(owner, &kept, a()), Ok(expected));
        assert_eq!(today.attrs_holds(bound, bound_answer, a()), attr == marked);
    }
}

/// The standalone pass owns a private typeck recorder. Keep ordinary
/// answers directly and defer tabled ones until checker reuse is known.
pub(super) struct LintReads {
    ordinary: OwnedVec<'static, (tc::Question, u64)>,
    adts: OwnedVec<'static, ItemKey>,
}

impl LintReads {
    pub(super) fn new(alloc: blaze_own::Alloc<'static>) -> Self {
        Self { ordinary: OwnedVec::new_in(alloc), adts: OwnedVec::new_in(alloc) }
    }

    pub(super) fn finish(
        mut self, store: &Store<'_>, kept: &tc::ReadList<'_>, scratch: blaze_own::Alloc<'_>,
    ) -> Result<OwnedVec<'static, (tc::Question, u64)>, tc::CheckError> {
        use tc::ContentHash;
        if self.adts.is_empty() {
            return Ok(self.ordinary);
        }
        self.adts.sort_unstable();
        self.adts.dedup();
        let types = store.tys.view();
        let mut memo = blaze_hash::HashMap::<PTy, u64, _>::new_in(scratch);
        let mut work = OwnedVec::new_in(scratch);
        let mut kids = OwnedVec::new_in(scratch);
        for &item in self.adts.iter() {
            let question = tc::Question::Adt(item);
            if kept.holds(&question) {
                continue;
            }
            // world.rs: Hashes::rooted<Option<Adt>>. All ADTs read by
            // adt_once share this store's type table throughout the round.
            let mut h = tc::StableHasher::new("answer shape");
            let adt = store.adts.get(&item);
            h.tag(u8::from(adt.is_some()));
            if let Some(a) = adt {
                h.tag(match a.kind {
                    tc::AdtKind::Struct => 0, tc::AdtKind::Enum => 1, tc::AdtKind::Union => 2,
                });
                h.u32(a.generics);
                a.variants.as_slice().hash_into(&mut h);
                h.u64(blaze_own::blaze_int::Cast::<usize, u64>::widen(a.fields.len()));
                for field in a.fields.iter() {
                    h.u64(field.name.0);
                }
                for field in a.fields.iter() {
                    work.push_in((field.ty, false));
                    while let Some((ty, expanded)) = work.pop() {
                        if memo.contains_key(&ty) {
                            continue;
                        }
                        let node = types.node(ty)?;
                        kids.clear();
                        types.children_of(node, &mut kids)?;
                        let invalid = |child: PTy| tc::CheckError::Malformed(tc::Malformed::TypeOrder {
                            node: ty.0, child: child.0,
                        });
                        if !expanded {
                            work.push_in((ty, true));
                            for &child in kids.iter() {
                                if child >= ty {
                                    return Err(invalid(child));
                                }
                                work.push_in((child, false));
                            }
                        } else {
                            let mut term = lint_term_shape(node);
                            if matches!(node, tc::PNode::Record(..)) {
                                term.u64(types.record_defaults_tag(ty));
                            }
                            for child in kids.iter() {
                                term.u64(*memo.get(child).ok_or_else(|| invalid(*child))?);
                            }
                            memo.insert(ty, term.finish());
                        }
                    }
                    h.u64(*memo.get(&field.ty).ok_or(tc::CheckError::Malformed(tc::Malformed::NoRecord(question)))?);
                }
            }
            self.ordinary.push_in((question, h.finish()));
        }
        Ok(self.ordinary)
    }
}

/// Typeck's portable::hash_node_shape is private. Use its handle erasure
/// and exact read-list tags here (the head wire format has different tags).
fn lint_term_shape(node: tc::PNode) -> tc::StableHasher {
    use super::head_record::{float_tag, mutbl_tag};
    use tc::PNode;
    let mut h = tc::StableHasher::new("term shape");
    let list = |h: &mut tc::StableHasher, l: tc::List| { h.u32(l.start); h.u32(l.len); };
    match tc::node_shape(node) {
        PNode::Bool => h.tag(0),
        PNode::Char => h.tag(1),
        PNode::Int(i) => { h.tag(2); h.tag(i.code_u8()); }
        PNode::Uint(u) => { h.tag(3); h.tag(u.code_u8()); }
        PNode::Float(f) => { h.tag(4); h.tag(float_tag(f)); }
        PNode::Str => h.tag(5),
        PNode::Never => h.tag(6),
        PNode::Tuple(l) => { h.tag(7); list(&mut h, l); }
        PNode::Ref(m, t) => { h.tag(8); h.tag(mutbl_tag(m)); h.u32(t.0); }
        PNode::Ptr(m, t) => { h.tag(9); h.tag(mutbl_tag(m)); h.u32(t.0); }
        PNode::Array(t, n) => { h.tag(10); h.u32(t.0); h.u32(n.0); }
        PNode::Slice(t) => { h.tag(11); h.u32(t.0); }
        PNode::Adt(k, l) => { h.tag(12); h.u128(k.0); list(&mut h, l); }
        PNode::FnDef(k, l) => { h.tag(13); h.u128(k.0); list(&mut h, l); }
        PNode::FnPtr(l, hdr) => { h.tag(14); list(&mut h, l); h.u32(u32::from(hdr.bits())); }
        PNode::Closure { owner, ordinal, args } => { h.tag(15); h.u128(owner.0); h.u32(ordinal); list(&mut h, args); }
        PNode::Param(i) => { h.tag(16); h.u32(i); }
        PNode::Alias { trait_, name, args } => { h.tag(17); h.u128(trait_.0); h.u64(name.0); list(&mut h, args); }
        PNode::Opaque(k, l) => { h.tag(18); h.u128(k.0); list(&mut h, l); }
        PNode::Infer => h.tag(19),
        PNode::Error => h.tag(20),
        PNode::Future(e, output, interior) => { h.tag(21); h.u32(e.0); h.u32(output.0); h.u32(interior.0); }
        PNode::ConstValue { ty, bits } => { h.tag(22); h.u32(ty.0); h.u128(bits); }
        PNode::ConstParam(i) => { h.tag(23); h.u32(i); }
        PNode::Pat(t, l) => { h.tag(24); h.u32(t.0); list(&mut h, l); }
        PNode::Dynamic(l) => { h.tag(25); list(&mut h, l); }
        PNode::ExTrait(k, l) => { h.tag(26); h.u128(k.0); list(&mut h, l); }
        PNode::ExProj { trait_, name, args, term } => {
            h.tag(27); h.u128(trait_.0); h.u64(name.0); list(&mut h, args); h.u32(term.0);
        }
        PNode::ExAuto(k) => { h.tag(28); h.u128(k.0); }
        PNode::Coroutine { owner, ordinal, args } => { h.tag(29); h.u128(owner.0); h.u32(ordinal); list(&mut h, args); }
        PNode::Foreign(k) => { h.tag(30); h.u128(k.0); }
        PNode::Record(s, l) => { h.tag(31); h.u64(s.0); list(&mut h, l); }
        PNode::Union(l) => { h.tag(32); list(&mut h, l); }
        PNode::OutRef(t) => { h.tag(33); h.u32(t.0); }
    }
    h
}

impl<'w, 'n, S: NamesSource<'n>> BodyWorld<'w, 'n, S> {
    fn lint_adt(&self, item: ItemKey) -> Fetch<Option<tc::Adt<'_>>> {
        let adt = self.again(|| self.adt_once(item))?;
        if let Some(rows) = self.store.lint_reads.borrow_mut().as_mut() {
            rows.adts.push_in(item);
        }
        Ok(adt)
    }

    fn lint_attrs(&self, item: ItemKey) -> Fetch<TypeAttrs> {
        let answer = self.again(|| self.attrs_once(item))?;
        // The semantic pass asks only about trait bounds. A trait has no
        // const initializer, so Reads::attrs records these bits unchanged.
        self.note_lint_read(tc::Question::Attrs(item), |h| tc::ContentHash::hash_into(&answer, h));
        Ok(answer)
    }

    /// Typeck's standalone semantic pass hides its Reads. Capture its
    /// additional answers at the World seam, including negative answers.
    fn note_lint_read(&self, q: tc::Question, hash: impl FnOnce(&mut tc::StableHasher)) {
        if let Some(rows) = self.store.lint_reads.borrow_mut().as_mut() {
            let mut h = tc::StableHasher::new("answer");
            hash(&mut h);
            rows.ordinary.push_in((q, h.finish()));
        }
    }

    fn body_proofs(&self) -> Option<(&tc::SharedObligationCache<'static>, u128)> {
        // Whole-program revelation, local definitions and provisional rounds
        // are outside the immutable crate snapshot used for body checking.
        let Seen::From(krate) = self.seen().ok()? else { return None };
        if !self.store.provisional_impls.is_empty()
            || !self.store.inferring_output_stack.is_empty()
            || !self.store.inferred_outputs.is_empty()
            || self.store.inline_for_probe
            || self.keys.local_kind(self.owner).is_some()
            || self.keys.source_local_body(self.owner).is_some()
            || self.spell.default_paths().is_some()
            || self.store.locals.body(self.owner).is_some_and(|body| !body.rows.is_empty())
        {
            return None;
        }
        self.index.obligations(self.names, krate)
    }

    pub(super) fn resolver(&self) -> Paths<S> {
        Paths { names: self.names }
    }

    /// Where the impl `k` is, for a gap's text: over the solved names its file and line
    /// ([`item_place`]); over records its module's path (no text is opened to count lines).
    fn place_shown(&self, k: LibKey) -> Box<str> {
        match self.names.solved() {
            Some(solved) => item_place(solved, k),
            None => match self.names.home_of(k).and_then(|m| self.names.module_path(m)) {
                Some(path) => format!("in {path}").into_boxed_str(),
                None => "(no place in the records)".into(),
            },
        }
    }

    pub(super) fn fill<T>(&self, f: Fill) -> Fetch<T> {
        self.fills.borrow_mut().push(f);
        Err(Missing)
    }

    pub(super) fn gap<T>(&self, g: Gap) -> Fetch<T> {
        self.gaps.borrow_mut().push(g);
        Err(Missing)
    }

    /// Want `w` made, the one seam between the two ways a body's check meets a head it does
    /// not hold (rule 78; the cost test runs both and asserts equal answers and read lists):
    /// - IMPORT NOW: over a seeded store (`Store::seeds`, a body task's frozen heads) `w`'s
    ///   cell is filed from its frozen record through shared borrows, the same `HeadSeed::seed`
    ///   `Store::ensure` calls between rounds, and the answer is `Missing` with no fill:
    ///   [`Self::again`] asks the question again at once, and the round goes on;
    /// - NEXT ROUND: over a lowering store (no `seeds`), the fill `Store::ensure` makes
    ///   between rounds (`check.rs` `make_round`). A seed that files nothing, or refuses, is
    ///   left to that same fill: `Store::ensure` asks the seed again and stops the body with
    ///   its typed refusal naming the head (`HeadError::Seed`), as before (rule 3).
    /// - ONE ASK (`AsksMet::Once`, front2 asks.rs, D161 step 3): over a seeded store the import
    ///   is `w`'s need asked once on the store's board ([`super::asks::ask_seed`]); made, the
    ///   question is asked again at once; failed, the round's fill; refused, a gap naming it.
    pub(super) fn store_want<T>(&self, w: Want) -> Fetch<T> {
        // A default holds a PortableTys overlay lease. Import only after the
        // lease is dropped so appending to stable columns cannot renumber it.
        if self.spell.default_paths().is_some() {
            return self.fill(Fill::Store(w));
        }
        if let Some(seeds) = self.store.seeds {
            if self.store.asks.once() {
                use super::asks::Imported;
                return match super::asks::ask_seed(self.store, self.keys, seeds, w) {
                    Ok(Imported::Made) => Err(Missing),
                    Ok(Imported::Read | Imported::Failed) => self.fill(Fill::Store(w)),
                    Err(refused) => {
                        self.store.asks.take_refused();
                        self.gap(Gap::Ask(refused))
                    }
                };
            }
        }
        if let Some(seeds) = self.store.seeds {
            let _cost = super::tables::cost::Cost::enter_want(self.store.cost, w);
            let filed = seeds.seed(self.store, self.keys, w, self.store.work_alloc());
            if matches!(filed, Ok(Seeded::Filed)) && self.store.made(w) {
                self.store.imported.set(self.store.imported.get() + 1);
                return Err(Missing);
            }
        }
        self.fill(Fill::Store(w))
    }

    /// An impl question (`fill`, `Fill::Impls` or `Fill::Inherent`) the body's buckets hold no
    /// answer to: the one seam between the two ways a body's check meets it (rule 78, chosen by
    /// `Store::seeds` as [`Self::store_want`]'s is; the cost test runs both and asserts equal
    /// answers and read lists):
    /// - ON THE SPOT: over a seeded store with the body's buckets made (check.rs
    ///   `check_rounds_as` makes them before round 0), the question is answered now through
    ///   shared borrows, by the same body `make_once` runs between rounds (check.rs
    ///   `trait_question` / `inherent_question` over `Importing`: the trait's head and the
    ///   candidates' headers imported from their frozen records, the impls filed through the
    ///   buckets' one index borrow, which records the bucket cells read, `names.impls_read`, as
    ///   between rounds; the answer filed as a new row). `Store::imported` counts it, so
    ///   [`Self::again`] asks at once and reads the filed answer.
    /// - NEXT ROUND: over a lowering store, or where the on-the-spot path leaves it (a head its
    ///   seed does not file through a shared borrow, `check::NotHere`; or a refusal: a table
    ///   read, a candidate without its header), the fill `make_once` makes between rounds,
    ///   which meets the same seed or refusal and names it there (rule 3: nothing is dropped;
    ///   the fill repeats the work through `&mut`, where the refusal is kept).
    fn impl_question<T>(&self, fill: Fill) -> Fetch<T> {
        if self.spell.default_paths().is_some() {
            return self.fill(fill);
        }
        let (Some(seeds), Some(b)) = (self.store.seeds, self.buckets) else { return self.fill(fill) };
        use super::check::{BuildOrder, Importing, Made, inherent_question, trait_question};
        let mut heads = Importing { keys: self.keys, store: self.store, seeds };
        // The order a question's candidate headers are imported in: an answer depends on none
        // (each is a function of its own record), and the check's `BuildOrder` is the round
        // loop's, which a body answered in one round never reaches.
        let made = match fill {
            Fill::Impls(trait_, shape, seen) => trait_question(self.names, &mut heads, b, trait_, shape, seen, BuildOrder::AsAsked),
            Fill::Inherent(shape, name) => inherent_question(self.names, &mut heads, b, shape, name, BuildOrder::AsAsked),
            Fill::Store(_) | Fill::InferredOutput(_) | Fill::ConstValue(_) | Fill::ConstHolds(..) | Fill::DefineOpaque(_) | Fill::OwnerBody(_) => return self.fill(fill),
        };
        // Under the one ask, an import its question met refused is the question's gap.
        if let Some(refused) = self.store.asks.take_refused() {
            return self.gap(Gap::Ask(refused));
        }
        match made {
            Ok(Made::Made) if self.store.asks.once() => {
                let fact = if matches!(fill, Fill::Inherent(..)) { blaze_ask::Fact::Inherent } else { blaze_ask::Fact::ImplsOf };
                self.store.answered(fact);
                Err(Missing)
            }
            Ok(Made::Made) => {
                self.store.imported.set(self.store.imported.get() + 1);
                Err(Missing)
            }
            Ok(Made::Later(_)) | Err(_) => self.fill(fill),
        }
    }

    /// `ask` answered, asked again after each head it imported ([`Self::store_want`]). Each
    /// import files a cell not filed before (`want_unmade` asks only an unmade want), so the
    /// asks are bounded by the cells the question reads; past [`MOST_IMPORTS_A_QUESTION`] the
    /// last `Missing` stands and the round ends (check.rs `check_rounds_as` goes on).
    ///
    /// Under the one ask (`AsksMet::Once`) the count watched is what the store's asks made
    /// (`Store::imports`), and the bound the board's slots: each pass past the first made a
    /// fact never made before in the store. (The question itself is read again: a read of
    /// published rows, no work made again.)
    fn again<T>(&self, ask: impl Fn() -> Fetch<T>) -> Fetch<T> {
        for _ in 0..self.store.asks.most_asks_again() {
            let before = self.store.imports();
            let got = ask();
            if got.is_ok() || self.store.imports() == before {
                return got;
            }
        }
        ask()
    }

    /// `Missing`, noting the want that makes `key`'s record, by what `key` is
    /// ([`super::by_origin::want_unmade`]): a kind no want makes is its named gap, and a want
    /// already made (whose answer is still not in the store) is `KindGap::MadeWithoutRow`,
    /// never asked again.
    pub(super) fn want<T>(&self, key: ItemKey) -> Fetch<T> {
        self.unmade(super::by_origin::want_unmade(self.names, self.keys, self.store, key))
    }

    /// A member fn's signature row: made, a typed gap where it could not be made, else asked
    /// of the store.
    fn fn_row(&self, f: ItemKey) -> Fetch<&super::heads::FnHead<'_>> {
        if let Some(row) = self.store.fns.get(&f) {
            return Ok(row);
        }
        match self.store.fn_gaps.get(&f) {
            Some(why) => self.gap(Gap::FnHead(f, format!("{why:?}").into_boxed_str())),
            None => self.want(f),
        }
    }

    /// The gap of a candidate impl whose header failed: unread as written, else refused.
    /// `asked` says the question (which trait at which shape, or the inherent items of which
    /// shape): it follows the place, so a gap names what was asked beside who could not answer.
    fn failed_impl(&self, k: LibKey, why: &str, asked: &str) -> Gap {
        let place = format!("{} [asked: {asked}]", self.place_shown(k));
        match self.buckets.is_some_and(|b| b.is_unread(k)) {
            // The place leads the why: a census cuts the text, and the impl is to be found.
            true => Gap::UnreadImpl(k, format!("at {place}: {why}").into_boxed_str()),
            false => Gap::RefusedImpl { impl_: k, place: place.into_boxed_str(), why: why.into() },
        }
    }

    /// The library's outline entry of a checker key's item (`None` for a member or a variant).
    pub(super) fn detail(&self, key: ItemKey) -> Option<ItemDetail> {
        self.resolver().detail(self.keys.library_in(self.names, key)?)
    }

    fn types(&self) -> PTys<'_> {
        self.store.tys.view()
    }

    /// The enum `variant` is in and its index there.
    pub(super) fn enum_of(&self, variant: LibKey) -> Option<(LibKey, u32)> {
        self.resolver().variant_of(variant)
    }

    /// A ctor fn's signature not yet made: its ADT's head makes it, so want that; once the head
    /// is made and still has no ctor row, the variant is unit or braced: no fn (`None`).
    fn ctor_owner<'s>(&'s self, ctor: ItemKey, adt: ItemKey) -> Fetch<Option<FnSig<'s>>> {
        match self.store.adts.get(&adt) {
            Some(a) if a.variants.iter().any(|v| v.key == ctor) => Ok(None),
            Some(_) => self.gap(Gap::CtorFn(ctor)),
            None => self.want(adt),
        }
    }

    /// A variant's (or a struct's, index 0) definition as the body names it.
    /// An index past the made ADT's variants is `KindGap::NoVariant` naming the ADT and the
    /// index ([`super::by_origin::ctor_def`]), never "unknown key".
    pub(super) fn ctor(&self, adt: LibKey, variant: u32) -> Fetch<Def> {
        match super::by_origin::ctor_def(self.names, self.keys, self.store, adt, variant) {
            Ok(def) => Ok(def),
            Err(u) => self.unmade(u),
        }
    }
}

/// The extras and deferred check entry points build private, uncounted Reads.
/// Count their question boundaries here. A single question (e.g. FnSig) can
/// fetch several columns. Cold syntactic probes between the two prefetch
/// rounds are not reads. Warm hints need only the final round.
pub(super) struct Counted<'a, W> {
    world: &'a W,
    tally: RefCell<&'a mut tc::Tally>,
    clock: &'a dyn tc::Clock,
    phase: Cell<QuestionPhase>,
}

#[derive(Clone, Copy)]
enum QuestionPhase {
    Paths,
    Prefetch,
    Ready,
    Asking(u64),
}

impl<'a, W: World> Counted<'a, W> {
    pub(super) fn run<T>(
        world: &'a W, tally: &'a mut tc::Tally, clock: &'a dyn tc::Clock,
        empty_hints: bool, check: impl FnOnce(&Self) -> T,
    ) -> T {
        let start = clock.now_ns();
        let phase = if empty_hints { QuestionPhase::Paths } else { QuestionPhase::Prefetch };
        let counted = Self { world, tally: RefCell::new(tally), clock, phase: Cell::new(phase) };
        let result = check(&counted);
        let tally = counted.tally.into_inner();
        tally.checks = tally.checks.saturating_add(1);
        tally.check_ns = tally.check_ns.saturating_add(clock.now_ns().saturating_sub(start));
        result
    }
}

macro_rules! counted_fetches {
    ($($name:ident($($arg:ident: $ty:ty),*) -> $answer:ty;)*) => {
        $(fn $name(&self, seal: Seal, $($arg: $ty),*) -> Fetch<$answer> {
            let got = self.world.$name(seal, $($arg),*);
            if got.is_err() && matches!(self.phase.get(), QuestionPhase::Asking(_)) {
                let mut tally = self.tally.borrow_mut();
                tally.missing = tally.missing.saturating_add(1);
            }
            got
        })*
    };
}

impl<W: World> World for Counted<'_, W> {
    fn prefetch(&self, seal: Seal, questions: &[tc::Question]) {
        self.world.prefetch(seal, questions);
        self.phase.set(match self.phase.get() {
            QuestionPhase::Paths => QuestionPhase::Prefetch,
            QuestionPhase::Prefetch => QuestionPhase::Ready,
            phase @ (QuestionPhase::Ready | QuestionPhase::Asking(_)) => phase,
        });
    }

    fn asking(&self, seal: Seal, ask: Option<tc::Asking>) {
        self.world.asking(seal, ask);
        match (self.phase.get(), ask) {
            (QuestionPhase::Paths | QuestionPhase::Prefetch, Some(_) | None) | (QuestionPhase::Ready, None) => {}
            (QuestionPhase::Ready | QuestionPhase::Asking(_), Some(question)) => {
                if let Some(n) = self.tally.borrow_mut().asks.get_mut(question.kind) {
                    *n = n.saturating_add(1);
                }
                self.phase.set(QuestionPhase::Asking(self.clock.now_ns()));
            }
            (QuestionPhase::Asking(start), None) => {
                let elapsed = self.clock.now_ns().saturating_sub(start);
                let mut tally = self.tally.borrow_mut();
                tally.world_ns = tally.world_ns.saturating_add(elapsed);
                self.phase.set(QuestionPhase::Ready);
            }
        }
    }

    fn obligation_cache(&self) -> Option<&tc::SharedObligationCache<'_>> { self.world.obligation_cache() }
    fn impl_scope_fingerprint(&self) -> Option<u128> { self.world.impl_scope_fingerprint() }
    fn goal_share(&self) -> Option<&dyn blaze_solve::share::GoalShare> { self.world.goal_share() }
    fn stops_at_holes(&self) -> bool { self.world.stops_at_holes() }
    fn supports_variant_attrs(&self) -> bool { self.world.supports_variant_attrs() }
    fn tracks_effect_rows(&self, seal: Seal) -> bool { self.world.tracks_effect_rows(seal) }
    fn tracks_using_caps(&self, seal: Seal) -> bool { self.world.tracks_using_caps(seal) }

    counted_fetches! {
        fn_sig(item: ItemKey) -> Option<FnSig<'_>>;
        fn_param_names(item: ItemKey) -> Option<&[Option<Name>]>;
        fn_unsafe_hazards(item: ItemKey) -> Option<blaze_zir::UnsafeHazards>;
        intrinsic_name(item: ItemKey) -> Option<Name>;
        fn_param_defaults(item: ItemKey) -> &[bool];
        fn_param_callables(item: ItemKey) -> &[Option<tc::effect_row::Callable>];
        fn_param_positional_opt_out(item: ItemKey) -> Option<&[bool]>;
        fn_effect_row(item: ItemKey) -> Option<blaze_ty::effect_ty::EffectRow>;
        fn_using_caps(item: ItemKey) -> Option<blaze_air::const_eval_seam::ConstUsingCaps>;
        predicates(item: ItemKey) -> Predicates<'_>;
        field_defaults(adt: ItemKey) -> &[Option<ItemKey>];
        member_visible(container: ItemKey, name: Name) -> bool;
        member_unstable(container: ItemKey, name: Name) -> bool;
        adt(item: ItemKey) -> Option<tc::Adt<'_>>;
        adt_header(item: ItemKey) -> Option<tc::AdtHeader<'_>>;
        const_call(caller: ItemKey, callee: ItemKey) -> tc::ConstCallStatus;
        same_crate(caller: ItemKey, item: ItemKey) -> bool;
        impls_of(trait_: ItemKey, shape: Shape) -> &[ItemKey];
        impl_header(item: ItemKey) -> Option<ImplHeader<'_>>;
        inherent(shape: Shape, name: Name) -> &[AssocItem];
        assoc_item(container: ItemKey, name: Name) -> Option<AssocItem>;
        traits_in_scope(scope: ScopeId) -> &[ItemKey];
        resolve_path(scope: ScopeId, p: PathIdx, segments: &[Name]) -> tc::PathAnswer;
        lang_item(item: LangItem) -> Option<ItemKey>;
        lang_path(item: LangItem) -> Option<Def>;
        const_(item: ItemKey) -> Option<()>;
        const_value(item: ItemKey) -> Option<u64>;
        opaque_hidden(item: ItemKey) -> Option<Hidden<'_>>;
        coroutine(owner: ItemKey, ordinal: u32) -> Option<tc::CoroutineFacts<'_>>;
        closure(owner: ItemKey, ordinal: u32) -> Option<tc::ClosureFacts<'_>>;
        closure_with_captures(owner: ItemKey, ordinal: u32) -> Option<(tc::ClosureFacts<'_>, Option<tc::PTy>)>;
        attrs(item: ItemKey) -> TypeAttrs;
        trait_def(trait_: ItemKey) -> Option<TraitDef<'_>>;
        assoc_parent(item: ItemKey) -> Option<AssocParent>;
        const_holds(cond: ItemKey, args: &[PTy], types: PTys<'_>) -> tc::ConstHolds;
        const_params(item: ItemKey) -> tc::ConstParams<'_>;
        assoc_generics(trait_: ItemKey, name: Name) -> Option<tc::AssocGenerics>;
        type_alias(item: ItemKey) -> Option<tc::AliasDef<'_>>;
        comptime_type_nominal(item: ItemKey) -> Option<tc::comptime_types::ComptimeAlias<'_>>;
    }
}

/// The world's answers, each asked again after an import on the spot ([`BodyWorld::again`]).
impl<'n, S: NamesSource<'n>> World for BodyWorld<'_, 'n, S> {
    // Rule 21: typeck skips solving, not the World queries. Selection re-asks
    // both buckets, the sole header (including trait arity) and predicates.
    // Structural witnesses re-ask trait definitions, empty buckets and lang
    // items through Reads. Other questions disqualify a structural witness.
    // Thus asking(), again(), fills/gaps, head imports and Tables' independent
    // recorder all see the queries in this body. ProjectWorld::check_then expands the
    // resulting ReadList with this body's sight. No TableRead from the body
    // that populated the cache can be substituted for those local effects.
    fn obligation_cache(&self) -> Option<&tc::SharedObligationCache<'_>> {
        Some(self.body_proofs()?.0)
    }

    fn impl_scope_fingerprint(&self) -> Option<u128> {
        Some(self.body_proofs()?.1)
    }

    fn goal_share(&self) -> Option<&dyn blaze_solve::share::GoalShare> {
        let goals = self.store.goals?;
        // Structural witnesses require fresh facts and a single source of
        // reads. Preserve audited sharing and the stretch's warm fact path.
        if self.store.stretch_facts_crate.is_none()
            && goals.opts() == super::tables::goals::share_opts_same_scope()
            && self.body_proofs().is_some()
        {
            return None;
        }
        Some(goals)
    }
    /// Under the one ask over frozen heads (`AsksMet::Once` with `Store::seeds`: D161, front2
    /// asks.rs) every head and impl answer that can be made is made on the spot, so a hole is a
    /// fact this world cannot make inline (a body-local item's head, an impl candidate left
    /// `NotHere`, another body's record): the run stops at it, never reading a stand-in past
    /// it, and the round's fill is exactly that fact. Elsewhere the stand-in path, as before.
    fn stops_at_holes(&self) -> bool {
        self.store.stops_at_holes()
    }
    /// The syntactic prefetch of a body with no record: the questions its text names, before
    /// the walk enters it. Not answered here (no read enters the list); collected as the
    /// body's gate set while round 0 collects (front2 asks.rs `Gate`).
    fn prefetch(&self, _: Seal, questions: &[tc::Question]) {
        self.store.gate.borrow_mut().note(questions);
    }
    /// The checker's run memo, handed to the recorder the names are read through (tables/
    /// recorder.rs `Repeats`): a question this run answered already offers none of its reads.
    fn asking(&self, _: Seal, ask: Option<tc::Asking>) {
        self.names.asking(ask);
    }
    fn fn_sig(&self, _: Seal, item: ItemKey) -> Fetch<Option<FnSig<'_>>> {
        self.again(|| self.fn_sig_once(item))
    }
    // Reads::fn_facts resolves fn_sig first, including lazy imports. Constructors
    // have a signature but no source parameter column.
    fn fn_param_names(&self, _: Seal, item: ItemKey) -> Fetch<Option<&[Option<Name>]>> {
        Ok(self.store.fns.get(&item).map(|head| head.front_function().fn_param_names()))
    }

    fn fn_unsafe_hazards(&self, _: Seal, item: ItemKey) -> Fetch<Option<blaze_zir::UnsafeHazards>> {
        Ok(self.store.fns.get(&item).and_then(|head| head.unsafe_hazards))
    }

    fn intrinsic_name(&self, _: Seal, item: ItemKey) -> Fetch<Option<Name>> {
        let Some(head) = self.store.fns.get(&item) else { return Ok(None) };
        if head.qualifiers.typing().0 & TypeAttrs::INTRINSIC == 0 {
            return Ok(None);
        }
        match super::consts::written_name(self.names, head.lib) {
            Some(name) => Ok(Some(Name::of(name))),
            None => self.gap(Gap::Fill(FillError::NoDetail(head.lib))),
        }
    }

    fn fn_param_defaults(&self, _: Seal, item: ItemKey) -> Fetch<&[bool]> {
        Ok(self.store.fns.get(&item).map(|head| head.param_defaults.as_slice()).unwrap_or_default())
    }

    fn fn_param_callables(&self, _: Seal, item: ItemKey) -> Fetch<&[Option<tc::effect_row::Callable>]> {
        // Heads already apply the defining edition. Explicit legacy rows survive here.
        Ok(self.store.fns.get(&item).map(|head| head.param_callables.as_slice()).unwrap_or_default())
    }

    fn fn_param_positional_opt_out(&self, _: Seal, item: ItemKey) -> Fetch<Option<&[bool]>> {
        Ok(self.store.fns.get(&item).map(|head| head.positional_opt_out.as_slice()))
    }
    fn fn_effect_row(&self, _: Seal, item: ItemKey) -> Fetch<Option<blaze_ty::effect_ty::EffectRow>> {
        let Some(head) = self.store.fns.get(&item) else { return Ok(None) };
        // Typeck selects the call policy from the body edition. The bound
        // belongs to the defining module, including for methods and locals.
        let Some(callee) = super::const_fn_fact::unit_config(self.names, head.module) else {
            return self.gap(Gap::Fill(FillError::NoDetail(head.module)));
        };
        // Legacy bodies skip check_effect_rows in typeck. Keep the same
        // guarantee for recursive calls as for calls from another item.
        Ok(Some(blaze_driver::edition::CalleeEdition::new(callee).callee_effect_row(head.front_function())))
    }
    fn fn_using_caps(&self, _: Seal, item: ItemKey) -> Fetch<Option<blaze_air::const_eval_seam::ConstUsingCaps>> {
        // Both World tracking flags stay false. An absent row or withheld
        // unsafe-call proof must never be read as a known empty summary.
        Ok(self.store.fns.get(&item).and_then(|head| head.front_function().const_using_caps()))
    }
    fn predicates(&self, _: Seal, item: ItemKey) -> Fetch<Predicates<'_>> {
        self.again(|| self.predicates_once(item))
    }
    fn field_defaults(&self, _: Seal, adt: ItemKey) -> Fetch<&[Option<ItemKey>]> {
        self.again(|| self.field_defaults_once(adt))
    }
    fn member_visible(&self, _: Seal, container: ItemKey, name: Name) -> Fetch<bool> {
        self.again(|| self.member_visible_once(container, name))
    }
    fn member_unstable(&self, _: Seal, container: ItemKey, name: Name) -> Fetch<bool> {
        self.again(|| self.member_unstable_once(container, name))
    }
    fn adt(&self, _: Seal, item: ItemKey) -> Fetch<Option<tc::Adt<'_>>> {
        self.lint_adt(item)
    }
    fn adt_header(&self, _: Seal, item: ItemKey) -> Fetch<Option<tc::AdtHeader<'_>>> {
        self.again(|| self.adt_header_once(item))
    }
    fn const_call(&self, _: Seal, caller: ItemKey, callee: ItemKey) -> Fetch<tc::ConstCallStatus> {
        self.again(|| self.const_call_once(caller, callee))
    }
    fn same_crate(&self, _: Seal, _: ItemKey, item: ItemKey) -> Fetch<bool> {
        self.again(|| self.same_crate_once(item))
    }
    fn impls_of(&self, _: Seal, trait_: ItemKey, shape: Shape) -> Fetch<&[ItemKey]> {
        self.again(|| self.impls_of_once(trait_, shape))
    }
    fn impl_header(&self, _: Seal, item: ItemKey) -> Fetch<Option<ImplHeader<'_>>> {
        self.again(|| self.impl_header_once(item))
    }
    fn inherent(&self, _: Seal, shape: Shape, name: Name) -> Fetch<&[AssocItem]> {
        let answer = self.again(|| self.inherent_once(shape, name))?;
        self.note_lint_read(tc::Question::Inherent(shape, name), |h| tc::ContentHash::hash_into(answer, h));
        Ok(answer)
    }
    fn assoc_item(&self, _: Seal, container: ItemKey, name: Name) -> Fetch<Option<AssocItem>> {
        self.again(|| self.assoc_item_once(container, name))
    }
    fn traits_in_scope(&self, _: Seal, scope: ScopeId) -> Fetch<&[ItemKey]> {
        self.traits_in_scope_once(scope)
    }
    fn resolve_path(&self, _: Seal, scope: ScopeId, p: PathIdx, segments: &[Name]) -> Fetch<tc::PathAnswer> {
        self.again(|| self.path(scope, p, segments))
    }
    fn lang_item(&self, _: Seal, item: LangItem) -> Fetch<Option<ItemKey>> {
        let answer = self.lang_item_once(item)?;
        self.note_lint_read(tc::Question::Lang(item), |h| tc::ContentHash::hash_into(&answer, h));
        Ok(answer)
    }
    fn lang_path(&self, _: Seal, item: LangItem) -> Fetch<Option<Def>> {
        self.again(|| self.lang_path_once(item))
    }
    fn const_(&self, _: Seal, item: ItemKey) -> Fetch<Option<()>> {
        // Reads::attrs has already demanded the head. Never evaluate an
        // initializer to discover its identity while checking its own body.
        Ok(self.store.fns.get(&item).and_then(|head| head.front_function().const_()))
    }
    fn const_value(&self, _: Seal, item: ItemKey) -> Fetch<Option<u64>> {
        let key = if let Some(key) = self.keys.library_in(self.names, item) {
            key
        } else if let Some(Origin::Member { kind: MemberKind::Const, .. }) = self.keys.origin(item) {
            let head = self.fn_row(item)?;
            // Trait selection and generic substitution require arguments that
            // this item-only question cannot supply. A ground impl constant
            // already has its own checker key. Preserve it through eval_len.
            if head.parent != 0 || !head.has_body {
                return Ok(None);
            }
            super::anon::body_need_key(item)
        } else {
            return self.gap(Gap::BodyRecord(tc::Question::Const(item)));
        };
        // Match domains use the scalar's own-width bit pattern, including
        // signed values. Wider values remain intact in Maps for consteval.
        match self.store.maps.const_bits(key) {
            Some(bits) => match u64::try_from(bits) {
                Ok(value) => Ok(Some(value)),
                Err(_) => Ok(None),
            },
            None => self.fill(Fill::ConstValue(key)),
        }
    }
    fn opaque_hidden(&self, _: Seal, item: ItemKey) -> Fetch<Option<Hidden<'_>>> {
        self.opaque_hidden_once(item)
    }
    fn coroutine(&self, _: Seal, owner: ItemKey, ordinal: u32) -> Fetch<Option<tc::CoroutineFacts<'_>>> {
        self.coroutine_once(owner, ordinal)
    }
    fn closure(&self, _: Seal, owner: ItemKey, ordinal: u32) -> Fetch<Option<tc::ClosureFacts<'_>>> {
        self.closure_once(owner, ordinal).map(|row| row.map(|(call, _)| call))
    }
    fn closure_with_captures(&self, _: Seal, owner: ItemKey, ordinal: u32) -> Fetch<Option<(tc::ClosureFacts<'_>, Option<tc::PTy>)>> {
        self.closure_once(owner, ordinal)
    }
    fn attrs(&self, _: Seal, item: ItemKey) -> Fetch<TypeAttrs> {
        self.lint_attrs(item)
    }
    fn supports_variant_attrs(&self) -> bool {
        true
    }
    fn trait_def(&self, _: Seal, trait_: ItemKey) -> Fetch<Option<TraitDef<'_>>> {
        self.again(|| self.trait_def_once(trait_))
    }
    fn assoc_parent(&self, _: Seal, item: ItemKey) -> Fetch<Option<AssocParent>> {
        self.again(|| self.assoc_parent_once(item))
    }
    fn const_holds(&self, _: Seal, cond: ItemKey, args: &[PTy], types: PTys<'_>) -> Fetch<tc::ConstHolds> {
        self.const_holds_once(cond, args, types)
    }
    fn const_params(&self, _: Seal, item: ItemKey) -> Fetch<tc::ConstParams<'_>> {
        self.again(|| self.const_params_once(item))
    }
    fn assoc_generics(&self, _: Seal, trait_: ItemKey, name: Name) -> Fetch<Option<tc::AssocGenerics>> {
        self.again(|| self.assoc_generics_once(trait_, name))
    }
    fn type_alias(&self, _: Seal, item: ItemKey) -> Fetch<Option<tc::AliasDef<'_>>> {
        self.again(|| self.type_alias_once(item))
    }
}

/// Each question answered once: `Missing` with a fill or a gap noted, or with a head imported
/// on the spot ([`BodyWorld::store_want`]), which the trait's method above asks again.
impl<'n, S: NamesSource<'n>> BodyWorld<'_, 'n, S> {
    fn fn_sig_once(&self, item: ItemKey) -> Fetch<Option<FnSig<'_>>> {
        if let Some(f) = self.store.fns.get(&item) {
            if item != self.owner && self.store.has_unresolved_inferred_output(item) {
                if self.store.inferring_output_stack.scan_for(&item).is_some() {
                    return self.gap(Gap::InferredOutputCycle { owner: self.owner, callee: item });
                }
                return self.fill(Fill::InferredOutput(item));
            }
            return Ok(Some(f.fn_sig(self.store.fn_output(item).unwrap_or(f.output), self.types())));
        }
        if let Some(c) = self.store.ctors.get(&item) {
            return Ok(Some(c.fn_sig(self.types())));
        }
        if let Some(why) = self.store.fn_gaps.get(&item) {
            return self.gap(Gap::FnHead(item, format!("{why:?}").into_boxed_str()));
        }
        match self.keys.origin(item) {
            Some(Origin::Member { kind: MemberKind::Fn, .. }) => self.want(item),
            Some(Origin::Member { kind: MemberKind::Ctor, container, .. }) => self.ctor_owner(item, *container),
            Some(Origin::Member { .. }) => Ok(None),
            // What the key is, from the one classifier (super::by_origin::kind_of_key): the
            // library's outline, or the kind a body's lowering filed for an item declared in a
            // body (whose key the library holds no entry for: hello-main-ctorfn). A key in no
            // row of the map is asked of the source (`Keys::library_in`); a key of nothing has
            // no signature. A key the library holds no entry for is refused by name, never
            // read as a variant (a path to a fn is never asked as a ctor).
            Some(Origin::Item(_)) | None => {
                use super::by_origin::{ItemKind, KeyKind};
                match super::by_origin::kind_of_key(self.names, self.keys, item) {
                    Ok(KeyKind::Item(ItemKind::Fn(_) | ItemKind::Const(_) | ItemKind::Static(_))) => self.want(item),
                    // A variant: its enum's head makes its ctor fn.
                    Ok(KeyKind::Item(ItemKind::Variant { enum_, .. })) => self.ctor_owner(item, checker_of(enum_)),
                    // A member keyed by the library: its container's head makes it (by kind;
                    // a made head still without it is `KindGap::MadeWithoutRow`).
                    Ok(KeyKind::Item(ItemKind::LibMember { .. })) => self.want(item),
                    Ok(KeyKind::Item(
                        ItemKind::Adt(_) | ItemKind::Trait(_) | ItemKind::TraitAlias(_) | ItemKind::Impl(_) | ItemKind::TypeAlias(_) | ItemKind::Other { .. },
                    )) => Ok(None),
                    // A member's key (filed under `Origin::Member`, answered above).
                    Ok(KeyKind::MemberFn { .. } | KeyKind::MemberConst { .. } | KeyKind::MemberType { .. } | KeyKind::Ctor { .. } | KeyKind::Anon { .. }) => Ok(None),
                    Err(FillError::UnknownKey(_)) => Ok(None),
                    Err(e) => self.gap(Gap::Fill(e)),
                }
            }
        }
    }

    fn predicates_once(&self, item: ItemKey) -> Fetch<Predicates<'_>> {
        // A ctor fn's where-clauses are its type's.
        let item = self.store.ctors.get(&item).map_or(item, |c| c.adt);
        // The default of a provided trait fn's `impl Trait` (super::rpitit `Twin`): its
        // source's bounds with itself as `Self`, filed with its trait's rows.
        if let Some(twin) = self.store.rpitit_defaults.get(&item) {
            return Ok(Predicates { clauses: &twin.clauses, types: self.types(), regions: None });
        }
        match self.store.preds.get(&item) {
            Some(p) if !p.conds.is_empty() => self.gap(Gap::WhereConst(item)),
            Some(p) => Ok(Predicates {
                clauses: &p.clauses,
                types: self.types(),
                regions: self.store.regions.made(item).map(|r| r as &dyn tc::region_facts::HeadRegionRead),
            }),
            // A trait's associated type whose bounds were refused (`Store::trait_members`
            // files the refusal under the type's own key): the gap names it and why.
            None if self.store.fn_gaps.contains_key(&item) => {
                let why = self.store.fn_gaps.get(&item).map(|w| format!("{w:?}")).unwrap_or_default();
                self.gap(Gap::FnHead(item, why.into_boxed_str()))
            }
            // By what the key is: an opaque's bounds come with its fn's head, an anonymous
            // constant's with its own filing; any other kind's row with its own want.
            None => self.unmade(super::by_origin::predicates_unmade(self.names, self.keys, self.store, item)),
        }
    }

    fn field_defaults_once(&self, adt: ItemKey) -> Fetch<&[Option<ItemKey>]> {
        if let Some(d) = self.store.field_defaults.get(&adt) {
            return Ok(d);
        }
        // A row filed with no defaults entry: the gap, never "no defaults".
        if self.store.adts.contains_key(&adt) {
            return self.gap(Gap::FieldDefaults(adt));
        }
        match self.detail(adt) {
            Some(ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union) => self.want(adt),
            Some(_) | None => Ok(&[]),
        }
    }

    /// The Reference, "Visibility and privacy", for member fn `name` of inherent impl
    /// `container` against the body's module ([`World::member_visible`]). The member's
    /// visibility is its impl head's (`ImplHead::fn_vis`, as written); the module it is
    /// relative to is the impl's (its members' frame). As rustc's `Visibility::Restricted`, a
    /// restriction names the nearest NORMAL module (a block's module is passed over:
    /// `written_module(m, 0)`), and a module sees it when that module is on its chain
    /// (`written_module(body, n)` for n = 0, 1, ..). What cannot be told is a named gap.
    /// Whether member `name` of inherent impl `container` is unstable under a library feature
    /// the body's crate does not turn on ([`World::member_unstable`]): rustc_middle
    /// stability.rs `eval_stability_allow_unstable`. The member's stability is its impl head's
    /// (`ImplHead::unstable`, read from its `#[unstable(..)]`); an item of the body's own crate
    /// is allowed ("Only the cross-crate scenario matters"), and so is one whose `feature` or
    /// `implied_by` the body's crate root turns on (`NamesSource::has_feature`, the crate
    /// root's `#![feature]` list: a read of the root over records). Not read: a macro's
    /// `#[allow_internal_unstable(..)]` at the call (rustc's `span.allows_unstable`) and a
    /// module's own `#[unstable]` over an unmarked impl.
    fn member_unstable_once(&self, container: ItemKey, name: Name) -> Fetch<bool> {
        let Some((i, provisional)) = self.store.impl_or_provisional(container) else {
            return match self.detail(container) {
                Some(ItemDetail::Impl) => self.want(container),
                // No inherent impl: the question was asked of no member, nothing marks it.
                Some(_) | None => Ok(false),
            };
        };
        if provisional {
            self.store.note_provisional_read(container);
        }
        let Some((_, u)) = i.unstable.iter().find(|(n, _)| *n == name) else { return Ok(false) };
        let gap = |why: &'static str| self.gap(Gap::MemberStability { impl_: container, name, why });
        let home = self.keys.library_in(self.names, container).and_then(|k| self.names.crate_of(k));
        let (Some(home_crate), Some(body_crate)) = (home, self.names.crate_of(self.module)) else {
            return gap("the names hold no crate for the impl or the body's module");
        };
        if home_crate == body_crate {
            return Ok(false);
        }
        let Some(on) = self.names.has_feature(body_crate, &u.feature) else {
            return gap("the body's crate root features are not answered");
        };
        if on {
            return Ok(false);
        }
        match u.implied_by.as_deref() {
            None => Ok(true),
            Some(by) => match self.names.has_feature(body_crate, by) {
                Some(on) => Ok(!on),
                None => gap("the body's crate root features are not answered"),
            },
        }
    }

    fn member_visible_once(&self, container: ItemKey, name: Name) -> Fetch<bool> {
        use super::heads::MemberVis;
        // What cannot be told is a gap for an ADT's field as for an impl's member: never
        // "visible" (before: every unread chain, crate or form of an ADT field's restriction
        // answered `Ok(true)`, so a privacy violation could check clean).
        let (vis, home, is_adt) = if let Some((i, provisional)) = self.store.impl_or_provisional(container) {
            let gap = |why: &'static str| self.gap(Gap::MemberVisibility { impl_: container, name, why });
            if provisional {
                self.store.note_provisional_read(container);
            }
            let Some(at) = i.fns.iter().position(|(n, _)| *n == name) else { return Ok(true) };
            let Some(&vis) = i.fn_vis.as_slice().get(at) else {
                return gap("its impl's head holds no visibility for it");
            };
            if vis == MemberVis::Public {
                return Ok(true);
            }
            let Some(frame) = self.store.member_frame(container) else {
                return gap("its impl's head holds no members' frame (the impl's module)");
            };
            (vis, frame.module, false)
        } else if let Some(adt) = self.store.adts.get(&container) {
            let gap = |why: &'static str| self.gap(Gap::FieldVisibility { adt: container, name, why });
            let Some(&at) = adt.field_index.0.get(&name) else { return Ok(true) };
            // One visibility per field (head_record.rs refuses a row whose counts differ).
            let Some(&vis) = adt.field_vis.as_slice().get(at) else {
                return gap("its head row holds no visibility for it");
            };
            if vis == MemberVis::Public {
                return Ok(true);
            }
            let Some(lib) = self.keys.library_in(self.names, container) else {
                return gap("the ADT has no library key in the names");
            };
            let Some(home) = self.names.home_of(lib) else {
                return gap("the names hold no module for the ADT");
            };
            (vis, home, true)
        } else {
            return match self.detail(container) {
                Some(ItemDetail::Impl | ItemDetail::Struct | ItemDetail::Union) => self.want(container),
                // Neither an inherent impl nor a struct/union: nothing hides the member.
                Some(_) | None => Ok(true),
            };
        };
        let gap = |why: &'static str| {
            if is_adt {
                self.gap(Gap::FieldVisibility { adt: container, name, why })
            } else {
                self.gap(Gap::MemberVisibility { impl_: container, name, why })
            }
        };
        let (Some(home_crate), Some(body_crate)) = (self.names.crate_of(home), self.names.crate_of(self.module)) else {
            return gap("the names hold no crate for the item's module or the body's");
        };
        // `pub(crate)`, `pub(super)`, `pub(in ..)` and private never reach past the crate.
        if home_crate != body_crate {
            return Ok(false);
        }
        if home == self.module {
            return Ok(true);
        }
        let up = match vis {
            MemberVis::Public | MemberVis::Crate => return Ok(true),
            MemberVis::SelfMod => 0,
            MemberVis::Super => 1,
            MemberVis::Up { up } => up,
            // The ancestor `depth` modules below the root: the item's module's own depth, less
            // `depth`, steps up (the path names an ancestor: heads.rs `MemberVis::InCrate`).
            MemberVis::InCrate { depth } => {
                let mut deepest = None;
                for n in 0..=u8::MAX {
                    match self.names.written_module(home, n) {
                        Ok(_) => deepest = Some(n),
                        Err(e) if matches!(e.why, blaze_scope::names::Why::SuperPastRoot) => break,
                        Err(_) => return gap("the item's module chain is not held"),
                    }
                }
                let Some(at_root) = deepest else {
                    return gap("the item's module chain is not held");
                };
                match at_root.checked_sub(depth) {
                    Some(up) => up,
                    None => return gap("its `pub(in crate::..)` path is deeper than the item's module: no ancestor (rustc E0742)"),
                }
            }
            MemberVis::InPath => {
                return gap("it is `pub(in path)` in a form other than `crate::..` or `super::..`, and the body is in the item's crate");
            }
        };
        let Ok(scope) = self.names.written_module(home, up) else {
            return gap("the item's module chain is not held (or `pub(super)` at the crate's root)");
        };
        for n in 0..=u8::MAX {
            match self.names.written_module(self.module, n) {
                Ok(m) if m == scope => return Ok(true),
                Ok(_) => {}
                Err(e) if matches!(e.why, blaze_scope::names::Why::SuperPastRoot) => return Ok(false),
                Err(_) => return gap("the body's module chain is not held"),
            }
        }
        gap("the body's module is deeper than 256 modules (rule 18)")
    }

    fn adt_once(&self, item: ItemKey) -> Fetch<Option<tc::Adt<'_>>> {
        if let Some(a) = self.store.adts.get(&item) {
            return Ok(Some(tc::Adt { kind: a.kind, generics: a.generics, variants: &a.variants, fields: &a.fields, types: self.types() }));
        }
        match self.detail(item) {
            Some(ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union) => self.want(item),
            Some(_) | None => Ok(None),
        }
    }

    fn adt_header_once(&self, item: ItemKey) -> Fetch<Option<tc::AdtHeader<'_>>> {
        if let Some(decl) = self.store.adt_declarations.get(&item) {
            return Ok(Some(tc::AdtHeader {
                kind: decl.kind,
                generics: decl.generics,
                always_sized: decl.always_sized,
                variants: tc::AdtVariantNames::Names(&decl.variant_names),
            }));
        }
        if let Some(local) = self.store.locals.head(item) {
            if matches!(local.kind, super::locals::LocalKind::Struct | super::locals::LocalKind::Enum | super::locals::LocalKind::Union) {
                return self.store_want(Want::Head(local.lib));
            }
        }
        if let Some(lib) = self.keys.library_in(self.names, item) {
            if matches!(self.resolver().detail(lib), Some(ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union)) {
                return self.store_want(Want::Head(lib));
            }
        }
        Ok(None)
    }

    /// Whose impls this world's trait questions see (buckets.rs [`Seen`]): checking a body
    /// (`Reveal::InBody`), its crate's and the crates it links; at ground arguments after
    /// checking (`Reveal::All`), the whole program's.
    fn seen(&self) -> Result<Seen, Unseen> {
        match self.reveal {
            super::opaque_auto::Reveal::All => Ok(Seen::Program),
            super::opaque_auto::Reveal::InBody => Seen::of_checked_body(self.names, self.module),
        }
    }

    fn impls_of_once(&self, trait_: ItemKey, shape: Shape) -> Fetch<&[ItemKey]> {
        let seen = match self.seen() {
            Ok(seen) => seen,
            Err(why) => return self.gap(Gap::Sight(why)),
        };
        if let Some((k, why)) = self.buckets.and_then(|b| b.trait_gap_seen(trait_, shape, seen)) {
            let asked = match self.keys.library_in(self.names, trait_) {
                Some(lib) => format!("the impls of the trait {lib:x} at {shape:?}"),
                None => format!("the impls of the trait {trait_:?} at {shape:?}"),
            };
            return self.gap(self.failed_impl(k, &why, &asked));
        }
        match self.buckets.and_then(|b| b.impls_seen(trait_, shape, seen)) {
            Some(v) => Ok(v),
            None => self.impl_question(Fill::Impls(trait_, shape, seen)),
        }
    }

    fn impl_header_once(&self, item: ItemKey) -> Fetch<Option<ImplHeader<'_>>> {
        if let Some((i, provisional)) = self.store.impl_or_provisional(item) {
            if provisional {
                self.store.note_provisional_read(item);
            }
            // An impl of a trait with a fn returning `impl Trait`: that type's value
            // here is a synthetic associated type's row (super::rpitit). Skip rpitit
            // caching while provisional so incomplete assoc types are never cached.
            let assoc_types = if provisional {
                i.assoc.as_slice()
            } else {
                match i.trait_ {
                    Some(trait_) => match self.rpitit_rows(trait_)? {
                        Some(rows) => self.rpitit_retry(item, || super::rpitit::impl_assoc(self.store, item, i, rows))?,
                        None => i.assoc.as_slice(),
                    },
                    None => i.assoc.as_slice(),
                }
            };
            return Ok(Some(ImplHeader {
                generics: i.generics,
                self_ty: i.self_ty,
                trait_: i.trait_,
                trait_args: i.trait_args,
                assoc_types,
                types: self.types(),
                polarity: i.polarity,
                regions: self.store.regions.made(item).map(|r| r as &dyn tc::region_facts::HeadRegionRead),
            }));
        }
        match self.detail(item) {
            Some(ItemDetail::Impl) => self.want(item),
            Some(_) | None => Ok(None),
        }
    }

    fn inherent_once(&self, shape: Shape, name: Name) -> Fetch<&[AssocItem]> {
        if let Some((k, why)) = self.buckets.and_then(|b| b.inherent_gap(shape, name)) {
            return self.gap(self.failed_impl(k, &why, &format!("the inherent items of {shape:?} named {name:?}")));
        }
        match self.buckets.and_then(|b| b.inherent(shape, name)) {
            Some(v) => Ok(v),
            None => self.impl_question(Fill::Inherent(shape, name)),
        }
    }

    fn assoc_item_once(&self, container: ItemKey, name: Name) -> Fetch<Option<AssocItem>> {
        if let Some((i, provisional)) = self.store.impl_or_provisional(container) {
            if provisional {
                self.store.note_provisional_read(container);
            }
            // The fn's `self` from its text (`ImplHead::fn_self`): naming a member makes no
            // signature; `fn_sig` asks for it (`Want::MemberFn`) when the fn is used.
            if let Some((at, &(_, f))) = i.fns.iter().enumerate().find(|(_, entry)| entry.0 == name) {
                let Some(&self_param) = i.fn_self.as_slice().get(at) else {
                    return self.gap(Gap::FnHead(f, "its impl's head holds no `self` flag for it".into()));
                };
                return Ok(Some(AssocItem { container, item: f, kind: AssocKind::Fn { self_param } }));
            }
            if let Some(&(_, c)) = i.consts.iter().find(|(n, _)| *n == name) {
                return Ok(Some(AssocItem { container, item: c, kind: AssocKind::Const }));
            }
            if i.assoc.iter().any(|(n, _)| *n == name) {
                return self.gap(Gap::ImplAssocType(container, name));
            }
            return Ok(None);
        }
        let Some(lib) = self.keys.library_in(self.names, container) else { return Ok(None) };
        let (Some(t), Some(extra)) = (self.store.maps.traits.get(&lib), self.store.trait_defs.probe(container).loaded()) else {
            return match self.resolver().detail(lib) {
                // Its head is made only when one of its members has this name: method
                // resolution asks every trait in scope, and a trait that declares no such item
                // is no candidate, so its head (refused or not) is never read for this name
                // (member_names.rs; the made head answers from the same member list).
                Some(ItemDetail::Trait | ItemDetail::Impl) if !super::member_names::may_declare_assoc(self.names, lib, name) => Ok(None),
                Some(ItemDetail::Trait | ItemDetail::Impl) => self.want(container),
                Some(_) | None => Ok(None),
            };
        };
        if let Some(&(_, f)) = t.fns.iter().find(|(n, _)| *n == name) {
            let row = self.fn_row(f)?;
            return Ok(Some(AssocItem { container, item: f, kind: AssocKind::Fn { self_param: row.self_param } }));
        }
        // The trait's associated constant (`<B4 as Specifier>::BITS`, `P::WRITE`), declared or
        // defaulted: its row's output is the type the checker gives the path; its value is
        // the constant evaluator's (consts.rs `impl_const`) and only at a concrete `Self`.
        if let Some(&(_, c)) = extra.consts.iter().find(|(n, _)| *n == name) {
            return Ok(Some(AssocItem { container, item: c, kind: AssocKind::Const }));
        }
        Ok(extra.assoc.iter().find(|a| a.name == name).map(|a| AssocItem { container, item: a.item, kind: AssocKind::Type }))
    }

    /// The module's traits, or the block's when a `use` of the block or of one around it brings
    /// in more ([`super::block_traits`]); a block whose imports are not known is the gap
    /// naming the import.
    fn traits_in_scope_once(&self, scope: ScopeId) -> Fetch<&[ItemKey]> {
        let blocks = self.spell.default_paths().map_or(self.blocks, |site| &site.blocks);
        match blocks.at(scope.0) {
            super::block_traits::InScope::Module => Ok(self.traits),
            super::block_traits::InScope::Traits(t) => Ok(t),
            super::block_traits::InScope::Refused(gap) => self.gap(Gap::Local(gap)),
        }
    }

    fn lang_item_once(&self, item: LangItem) -> Fetch<Option<ItemKey>> {
        match super::langs::find(self.index, self.resolver(), item) {
            Ok(found) => {
                if let Some(lib) = found {
                    if let Err(error) = self.keys.item(lib) { return self.gap(Gap::Key(Box::new(error))) }
                }
                Ok(found.map(checker_of))
            }
            Err(why) => self.gap(Gap::Lang(item, why)),
        }
    }

    fn lang_path_once(&self, item: LangItem) -> Fetch<Option<Def>> {
        let Some(name) = lang_name(item) else { return self.gap(Gap::Lang(item, "no `#[lang]` name is known for it")) };
        let Some(lib) = self.index.lang(name) else { return self.gap(Gap::Lang(item, "no item of the program's crates is `#[lang]` under its name")) };
        if let Err(error) = self.keys.item(lib) { return self.gap(Gap::Key(Box::new(error))) }
        match self.resolver().detail(lib) {
            Some(ItemDetail::Fn { .. }) => Ok(Some(Def::Fn(checker_of(lib)))),
            Some(ItemDetail::Struct) => Ok(Some(Def::Adt(checker_of(lib)))),
            Some(_) => self.gap(Gap::Lang(item, "its item is of a kind a path to it is not answered for")),
            // A lang item that is a member: the pinned library marks fns inside a trait
            // (`Try::branch`, which `?` calls; `Iterator::next`) and fns inside an inherent impl
            // (`RangeInclusive::new`, which `a..=b` calls, in `impl<Idx> RangeInclusive<Idx>`;
            // `Pin::new_unchecked`, in `impl<Ptr: Deref> Pin<Ptr>`). Each is the fn its owner's
            // record files under the member's name: a trait's head, an impl's header.
            None => {
                if let Some((owner, name)) = self.resolver().member_of(lib) {
                    let name = Name::of(name);
                    return match self.resolver().detail(owner) {
                        Some(ItemDetail::Trait) => {
                            let Some(t) = self.store.maps.traits.get(&owner) else { return self.store_want(Want::Head(owner)) };
                            match t.fns.iter().find(|(n, _)| *n == name) {
                                Some(&(_, f)) => Ok(Some(Def::Fn(f))),
                                None => self.gap(Gap::Lang(item, "the trait's head holds no fn of its `#[lang]` name")),
                            }
                        }
                        Some(ItemDetail::Impl) => {
                            let ck = checker_of(owner);
                            let Some((i, provisional)) = self.store.impl_or_provisional(ck) else { return self.store_want(Want::Impl(owner)) };
                            if provisional {
                                self.store.note_provisional_read(ck);
                            }
                            match i.fns.iter().find(|(n, _)| *n == name) {
                                Some(&(_, f)) => Ok(Some(Def::Fn(f))),
                                None => self.gap(Gap::Lang(item, "the impl holds no fn of its `#[lang]` name")),
                            }
                        }
                        Some(_) | None => self.gap(Gap::Lang(item, "its item is a member of neither a trait nor an impl")),
                    };
                }
                match self.enum_of(lib) {
                    Some((e, i)) => self.ctor(e, i).map(Some),
                    None => self.gap(Gap::VariantOfNoEnum(lib)),
                }
            }
        }
    }

    /// An opaque type a fn's head made: `None` (a body sees only its bounds: the Reference,
    /// "Impl trait", "Abstract return types") unless the running check's own leak list holds it
    /// (an auto trait of it was asked: "Auto trait leakage") or the world is a ground
    /// resolution's ([`super::opaque_auto::Reveal::All`]), then its hidden type from its
    /// defining body's filed check ([`super::opaque_auto`]). A filed record with no hidden type
    /// for it, and any key no head made, is a gap.
    fn opaque_hidden_once(&self, item: ItemKey) -> Fetch<Option<Hidden<'_>>> {
        // The default of a provided trait fn's `impl Trait` (super::rpitit `Twin`) is answered
        // by that fn's body's row for its source opaque.
        let filed = super::rpitit::filed_as(self.store, item);
        let Some(&(owner, ordinal)) = self.store.opaques.get(&filed) else {
            return self.gap(Gap::Hidden(super::opaque_auto::HiddenFail::NoHead { opaque: item }));
        };
        // A trait fn's `impl Trait` at a place of its return type reveals its synthetic
        // projection, per impl (super::rpitit), required or provided: the answer is the same in
        // every body. An impl's fn's container has no rows (`rpitit_rows` of an impl is `None`).
        let rows = match self.store.fns.get(&owner).and_then(|f| f.container) {
            Some(container) if filed == item => self.rpitit_rows(container)?,
            Some(_) | None => None,
        };
        if let Some(alias) = super::rpitit::hidden_of(rows, item) {
            return Ok(Some(Hidden { ty: alias, types: self.types() }));
        }
        match self.store.hidden.answer(item, filed, owner, self.reveal) {
            // A trait fn's `impl Trait` with no row stands in another's bounds: its body's type
            // (a provided fn's) is not the type through an impl that writes the fn.
            super::opaque_auto::HiddenAnswer::Known(_) if rows.is_some() => {
                let shown = super::check::key_shown_in(self.names, self.keys, self.store, owner);
                self.gap(Gap::Hidden(super::opaque_auto::HiddenFail::TraitFnInBounds { opaque: item, owner, shown }))
            }
            super::opaque_auto::HiddenAnswer::Known(h) => Ok(Some(h)),
            super::opaque_auto::HiddenAnswer::Opaque => Ok(None),
            super::opaque_auto::HiddenAnswer::NoneGiven => {
                if matches!(self.reveal, super::opaque_auto::Reveal::All) {
                    return self.fill(Fill::DefineOpaque(filed));
                }
                if super::tait::of_alias(ordinal) {
                    return self.gap(Gap::Hidden(super::opaque_auto::HiddenFail::AliasOpaque { opaque: item, alias: owner }));
                }
                let path = super::check::key_shown_in(self.names, self.keys, self.store, owner);
                self.gap(Gap::HiddenRow { opaque: item, owner, ordinal, path })
            }
        }
    }
    /// Async block `ordinal` of `owner` (an `async fn`'s hidden type is its root block by
    /// identity, `PNode::Coroutine`): its output and interior from the owner's filed check
    /// (`Store::hidden`); a gap, saying why, while that body is not filed or its row cannot
    /// answer. A row whose flow was refused answers with the check's superset interior
    /// ([`tc::InteriorIs::Superset`]) to a body check only ([`super::opaque_auto::Reveal::InBody`]),
    /// where a failure over it is the checker's typed gap (blaze-typeck rules/async_fn.rs
    /// `Witness::ForeignSuperset`); a resolution after checking decides on exact facts only.
    fn coroutine_once(&self, owner: ItemKey, ordinal: u32) -> Fetch<Option<tc::CoroutineFacts<'_>>> {
        use super::opaque_auto::{CoroutineAnswer, Reveal};
        let why = match self.store.hidden.coroutine(owner, ordinal) {
            CoroutineAnswer::Facts(f) if f.is == tc::InteriorIs::Exact || matches!(self.reveal, Reveal::InBody) => return Ok(Some(f)),
            CoroutineAnswer::Unfiled if matches!(self.reveal, Reveal::All) => return self.fill(Fill::OwnerBody(owner)),
            CoroutineAnswer::Facts(_) => "its flow was refused, so only its check's superset interior is filed, which decides no auto trait outside a body check",
            other => other.why().unwrap_or("no facts were given"),
        };
        let path = super::check::key_shown_in(self.names, self.keys, self.store, owner);
        self.gap(Gap::CoroutineRow { reader: self.owner, owner, ordinal, path, why })
    }
    /// A closure of another body: its kind and signature from its owner's checked record, filed
    /// in the store where that check finished clean ([`super::foreign_closures`]; typeck.md "A
    /// closure's identity"). The checker records the question with its answer's digest, so it
    /// is in this body's read list (rule 21). In post-analysis `Reveal::All` mode (JIT / AOT
    /// across workers or warm code-cache hits), an unfiled owner is requested via
    /// [`Fill::OwnerBody`] so its closures are filed on demand; otherwise an owner with no clean
    /// record, or an ordinal it does not hold, is a gap naming the owner by its path and the
    /// ordinal (rule 19).
    fn closure_once(&self, owner: ItemKey, ordinal: u32) -> Fetch<Option<(tc::ClosureFacts<'_>, Option<tc::PTy>)>> {
        match self.store.closures.with_captures(owner, ordinal) {
            Ok((kind, sig, env)) => Ok(Some((tc::ClosureFacts { kind, sig, types: self.store.tys.view() }, env))),
            Err(super::foreign_closures::Missing::NotChecked) if matches!(self.reveal, super::opaque_auto::Reveal::All) => {
                self.fill(Fill::OwnerBody(owner))
            }
            Err(why) => {
                let path = super::check::key_shown_in(self.names, self.keys, self.store, owner);
                let text = format!("{}", super::foreign_closures::gap_text(owner, &path, ordinal, why)).into_boxed_str();
                self.gap(Gap::ForeignClosure { owner, ordinal, text })
            }
        }
    }
    /// Declaration attributes, including `#[non_exhaustive]`, come from the ADT's head row.
    /// An enum's discriminant type ([`super::heads::discr_ty`]: `isize` with no primitive
    /// repr, else the repr's integer), from its made head; a struct or union has none to give.
    /// A `#[repr(simd)]` struct is [`TypeAttrs::SIMD`] (intr-P9b: an `asm!` operand's vector
    /// type, blaze-typeck asm.rs), from the same made repr (`ReprAttrs::simd`).
    /// A fn item's (the callee of a borrowed call, blaze-typeck rules/promote.rs): read from
    /// its made head's text ([`super::fn_attrs::fn_type_attrs`], `#[rustc_promotable]`,
    /// `#[rustc_intrinsic]`, `#[target_feature]`). Enum constructors use their variant's own
    /// attributes, independent of the enum declaration. A fn's key is never
    /// asked for as an ADT (rung x0-drop-11-zst-temporary: "a fn (asked for as an ADT)").
    fn attrs_once(&self, item: ItemKey) -> Fetch<TypeAttrs> {
        if let Some(a) = self.store.adts.get(&item) {
            let args = if a.args { TypeAttrs::ARGS } else { 0 };
            let capability = if a.capability { TypeAttrs::CAPABILITY } else { 0 };
            let handle = if a.handle { TypeAttrs::HANDLE } else { 0 };
            let sans_io = if a.sans_io { TypeAttrs::SANS_IO } else { 0 };
            let coarse_key = if a.coarse_key { TypeAttrs::COARSE_KEY } else { 0 };
            let pod = if a.pod { TypeAttrs::POD } else { 0 };
            let zeroable = if a.zeroable { TypeAttrs::ZEROABLE } else { 0 };
            let immovable = if a.immovable { TypeAttrs::IMMOVABLE } else { 0 };
            let reflect = if a.reflect { TypeAttrs::REFLECT } else { 0 };
            let soa = if a.soa { TypeAttrs::SOA } else { 0 };
            let non_exhaustive = if a.non_exhaustive { TypeAttrs::NON_EXHAUSTIVE } else { 0 };
            let repr_c = if a.repr.c { TypeAttrs::REPR_C } else { 0 };
            let repr_transparent = if a.repr.transparent { TypeAttrs::REPR_TRANSPARENT } else { 0 };
            let interior_mut = if a.repr.hide_niche { TypeAttrs::INTERIOR_MUT } else { 0 };
            let valid_restricted = if a.valid.start.is_some() || a.valid.end.is_some() {
                TypeAttrs::SCALAR_VALID_RANGE_RESTRICTED
            } else {
                0
            };
            let valid_nonzero = if a.valid.start.is_some_and(|s| s > 0) {
                TypeAttrs::SCALAR_VALID_RANGE_NONZERO
            } else {
                0
            };
            let enum_no_zero = if a.kind == tc::AdtKind::Enum
                && !a.discrs.is_empty()
                && !a.discrs.iter().any(|&d| d == 0)
            {
                TypeAttrs::ENUM_NO_ZERO_DISCR
            } else {
                0
            };
            let base = args
                | capability
                | handle
                | sans_io
                | coarse_key
                | pod
                | zeroable
                | immovable
                | reflect
                | soa
                | non_exhaustive
                | repr_c
                | repr_transparent
                | interior_mut
                | valid_restricted
                | valid_nonzero
                | enum_no_zero;
            // `repr(packed)` in any form (`packed(N)`, `C, packed`): the layout's own fact
            // (`ReprAttrs::packed`), answered for the capture analysis (`TypeAttrs::PACKED`)
            // and exact POD layout checking (`with_repr_packed_log2`).
            let packed = if a.repr.packed.is_some() { TypeAttrs::PACKED } else { 0 };
            let wire = if a.repr.wire_version.is_some() { TypeAttrs::WIRE } else { 0 };
            let auto_bits = if a.kind == tc::AdtKind::Struct {
                let f = self.store.auto_pub_flags(self.names, self.keys, item);
                let mut bits = 0u64;
                if f.has(super::heads::AutoPubFlags::COPY_CLONE) {
                    bits |= TypeAttrs::AUTO_COPY_PUB;
                }
                if f.has(super::heads::AutoPubFlags::STRUCTURAL) {
                    bits |= TypeAttrs::AUTO_STRUCTURAL_PUB;
                }
                if f.has(super::heads::AutoPubFlags::NO_DEBUG) {
                    bits |= TypeAttrs::NO_AUTO_DEBUG;
                }
                if f.has(super::heads::AutoPubFlags::NO_PARTIAL_EQ) {
                    bits |= TypeAttrs::NO_AUTO_PARTIAL_EQ;
                }
                if f.has(super::heads::AutoPubFlags::NO_EQ) {
                    bits |= TypeAttrs::NO_AUTO_EQ;
                }
                if f.has(super::heads::AutoPubFlags::NO_HASH) {
                    bits |= TypeAttrs::NO_AUTO_HASH;
                }
                if f.has(super::heads::AutoPubFlags::NO_CLONE) {
                    bits |= TypeAttrs::NO_AUTO_CLONE;
                }
                if f.has(super::heads::AutoPubFlags::NO_COPY) {
                    bits |= TypeAttrs::NO_AUTO_COPY;
                }
                bits
            } else {
                0
            };
            let attrs = match a.kind {
                tc::AdtKind::Enum => TypeAttrs(base).with_discr(super::heads::discr_ty(a.repr)),
                tc::AdtKind::Struct if a.repr.simd => TypeAttrs(TypeAttrs::SIMD | base | packed | wire | auto_bits),
                tc::AdtKind::Struct | tc::AdtKind::Union => TypeAttrs(base | packed | wire | auto_bits),
            };
            return Ok(attrs.with_repr_align_log2(a.repr.align).with_repr_packed_log2(a.repr.packed));
        }
        if let Some(f) = self.store.fns.get(&item) {
            let mut attrs = super::fn_attrs::fn_type_attrs(f);
            if f.qualifiers.is_const() || f.qualifiers.is_initializer() {
                attrs = TypeAttrs(attrs.0 | TypeAttrs::CONST_BODY);
            }
            if f.qualifiers.do_not_const_check() {
                attrs = TypeAttrs(attrs.0 | TypeAttrs::DO_NOT_CONST_CHECK);
            }
            if self.names.in_sans_io_scope(f.lib, f.module) {
                attrs = TypeAttrs(attrs.0 | TypeAttrs::SANS_IO);
            }
            if matches!(
                super::item_shown::ItemShown::of(self.names, &*self.keys, item).path(),
                Some("core::mem::swap" | "core::mem::replace" | "core::mem::take")
            ) {
                attrs = TypeAttrs(attrs.0 | TypeAttrs::MOVES_POINTED_MUT);
            }
            return Ok(attrs);
        }
        if let Some(&(_, marked, _)) = self.store.variant_non_exhaustive.get(&item) {
            return Ok(TypeAttrs(if marked { TypeAttrs::NON_EXHAUSTIVE } else { 0 }));
        }
        if let Some(ctor) = self.store.ctors.get(&item) {
            // A tuple signature can arrive before its owner. Only a struct ctor
            // is known to have no variant attributes from its signature alone.
            return match self.store.adts.get(&ctor.adt).map(|row| row.kind) {
                Some(tc::AdtKind::Struct | tc::AdtKind::Union) => Ok(TypeAttrs(0)),
                Some(tc::AdtKind::Enum) => self.want(item),
                None => self.want(ctor.adt),
            };
        }
        if let Some(why) = self.store.fn_gaps.get(&item) {
            return self.gap(Gap::FnHead(item, format!("{why:?}").into_boxed_str()));
        }
        match self.keys.origin(item) {
            Some(Origin::Member { kind: MemberKind::Fn | MemberKind::Const, .. }) => self.want(item),
            // A ctor fn's row is made with its ADT's head.
            Some(Origin::Member { kind: MemberKind::Ctor, container, .. }) => self.want(*container),
            Some(Origin::Member { .. }) => self.gap(Gap::Fill(FillError::NotAHead(Box::new(tc::Question::Attrs(item))))),
            Some(Origin::Item(_)) | None => match self.keys.library_in(self.names, item) {
                None => self.gap(Gap::Fill(FillError::UnknownKey(item))),
                Some(lib) => match self.resolver().detail(lib) {
                    Some(ItemDetail::Trait) => match self.store.maps.traits.get(&lib) {
                        Some(head) => Ok(TypeAttrs(if head.capability { TypeAttrs::CAPABILITY } else { 0 })),
                        None => self.want(item),
                    },
                    Some(ItemDetail::Struct | ItemDetail::Enum | ItemDetail::Union) => self.store_want(Want::Adt(lib)),
                    Some(ItemDetail::Fn { .. } | ItemDetail::Const { .. } | ItemDetail::Static { .. }) => self.want(item),
                    // A variant's ctor: its enum's head makes its row.
                    None => match self.enum_of(lib) {
                        Some((e, _)) => self.store_want(Want::Adt(e)),
                        None => self.gap(Gap::Fill(FillError::UnknownKey(item))),
                    },
                    Some(_) => self.gap(Gap::Fill(FillError::NotAHead(Box::new(tc::Question::Attrs(item))))),
                },
            },
        }
    }

    // The body's module identifies the caller's crate even for a method or closure.
    fn same_crate_once(&self, item: ItemKey) -> Fetch<bool> {
        // A block item's synthetic key has no names row. Its enclosing module does.
        let lib = self.store.locals.head(item).map(|local| local.module);
        let Some(lib) = lib.or_else(|| self.keys.library_in(self.names, item)) else {
            return self.gap(Gap::Fill(FillError::UnknownKey(item)));
        };
        let Some(home) = self.names.crate_of(lib) else {
            return self.gap(Gap::Fill(FillError::NoDetail(lib)));
        };
        let Some(caller) = self.names.crate_of(self.module) else {
            return self.gap(Gap::Fill(FillError::NoDetail(self.module)));
        };
        Ok(home == caller)
    }

    fn const_call_once(&self, caller: ItemKey, callee: ItemKey) -> Fetch<tc::ConstCallStatus> {
        if let Some(status) = super::const_fn_fact::const_call_status(
            self.names,
            self.keys,
            self.index,
            self.store,
            caller,
            self.module,
            callee,
        ) {
            return Ok(status);
        }
        if self.store.fn_gaps.contains_key(&callee) {
            return Ok(tc::ConstCallStatus::Allowed);
        }
        match self.keys.origin(callee) {
            Some(Origin::Member { kind: MemberKind::Fn, .. }) => self.want(callee),
            Some(Origin::Member { kind: MemberKind::Ctor, .. }) => Ok(tc::ConstCallStatus::Allowed),
            Some(Origin::Member { .. }) => Ok(tc::ConstCallStatus::Allowed),
            Some(Origin::Item(_)) | None => match self.keys.library_in(self.names, callee) {
                Some(lib) => match self.resolver().detail(lib) {
                    Some(ItemDetail::Fn { .. }) => self.want(callee),
                    Some(_) | None => Ok(tc::ConstCallStatus::Allowed),
                },
                None => Ok(tc::ConstCallStatus::Allowed),
            },
        }
    }

    fn trait_def_once(&self, trait_: ItemKey) -> Fetch<Option<TraitDef<'_>>> {
        let Some(lib) = self.keys.library_in(self.names, trait_) else { return Ok(None) };
        let (Some(t), Some(extra)) = (self.store.maps.traits.get(&lib), self.store.trait_defs.probe(trait_).loaded()) else {
            return match self.resolver().detail(lib) {
                Some(ItemDetail::Trait) => self.want(trait_),
                Some(_) | None => Ok(None),
            };
        };
        Ok(Some(TraitDef {
            generics: t.generics,
            flags: t.flags,
            lang: self.index.lang_name_of(lib).and_then(trait_lang).or_else(|| {
                if t.generics != 2 {
                    return None;
                }
                let from_key = match self.store.from_trait.get() {
                    Some(cached) => cached,
                    None => {
                        let found = super::langs::find(self.index, self.resolver(), LangItem::From).ok().flatten();
                        self.store.from_trait.set(Some(found));
                        found
                    }
                };
                (from_key == Some(lib)).then_some(LangItem::From)
            }),
            supertraits: &extra.supertraits,
            // With a synthetic associated type per `impl Trait` at a place of a fn's return type
            // (super::rpitit), after the written ones.
            assoc_types: match self.rpitit_rows(trait_)? {
                Some(rows) => rows.assoc.as_slice(),
                None => extra.assoc.as_slice(),
            },
            types: self.types(),
            members: blaze_typeck::TraitMembers::Known(&t.members),
            // heads.rs `TraitHead::defaults`: lowered into `store.tys` (as buckets.rs
            // `trait_home` reads them), one per parameter after `Self`.
            defaults: blaze_typeck::TraitDefaults::Known(&t.defaults),
        }))
    }

    fn assoc_parent_once(&self, item: ItemKey) -> Fetch<Option<AssocParent>> {
        let Some(Origin::Member { container, kind, name }) = self.keys.origin(item) else { return Ok(None) };
        let kind = match kind {
            MemberKind::Fn => AssocKind::Fn { self_param: self.fn_row(item)?.self_param },
            MemberKind::Const => AssocKind::Const,
            MemberKind::Type => AssocKind::Type,
            // An anonymous constant is a member of its module: no trait or impl is its parent.
            MemberKind::Ctor | MemberKind::Anon => return Ok(None),
        };
        Ok(Some(AssocParent { container: *container, name: Name::of(name), kind }))
    }

    fn const_holds_once(&self, cond: ItemKey, args: &[PTy], types: PTys<'_>) -> Fetch<tc::ConstHolds> {
        let digest = tc::ground_args_digest(args, types);
        if let Some(&ans) = self.store.where_const_answers.get(&(cond, digest)) {
            return Ok(ans);
        }
        if self.store.maps.evaluating.get() > 0 {
            return self.gap(Gap::BodyRecord(tc::Question::ConstHolds(cond, digest)));
        }
        let alloc = self.store.work_alloc();
        let mut req_tys = blaze_typeck::PortableTys::new_in(alloc);
        let Ok(list) = super::const_at::copy_ground(types, args, &mut req_tys, alloc) else {
            return self.gap(Gap::BodyRecord(tc::Question::ConstHolds(cond, digest)));
        };
        let Ok(slice) = req_tys.view().list(list) else {
            return self.gap(Gap::BodyRecord(tc::Question::ConstHolds(cond, digest)));
        };
        let copied = crate::guarded::OwnedVec::from_slice_in(slice, alloc);
        {
            let mut pending = self.store.where_const_pending.borrow_mut();
            if !pending.iter().any(|p| p.cond == cond && p.digest == digest) {
                pending.push_in(super::heads::PendingConstHolds { cond, digest, tys: req_tys, args: copied });
            }
        }
        self.fill(Fill::ConstHolds(cond, digest))
    }

    /// The item's const generic parameters as its head made them (`Maps::const_params`: a
    /// fn's with its container's first), by what the item is
    /// ([`super::by_origin::const_params_of`]): a head not made is wanted, never answered "no
    /// const parameters"; a kind with none to give is refused by name.
    pub(super) fn const_params_once(&self, item: ItemKey) -> Fetch<tc::ConstParams<'_>> {
        match super::by_origin::const_params_of(self.names, self.keys, self.store, item) {
            Ok(params) => Ok(tc::ConstParams { params, types: self.types() }),
            Err(u) => self.unmade(u),
        }
    }

    /// The generics of the trait's associated type `name` as the trait's head counted them
    /// (`Maps::assoc_generics`, filled by `Store::trait_head`: type and const parameters; a
    /// lifetime is none, as a portable type holds no region): the Reference, "Associated
    /// Types": "Associated types may include generic parameters and where clauses". A trait
    /// whose head is not made is asked for; a trait that declares no such type has no count.
    fn assoc_generics_once(&self, trait_: ItemKey, name: Name) -> Fetch<Option<tc::AssocGenerics>> {
        let Some(lib) = self.keys.library_in(self.names, trait_) else { return Ok(None) };
        let Some(t) = self.store.maps.traits.get(&lib) else {
            return match self.resolver().detail(lib) {
                Some(ItemDetail::Trait) => self.want(trait_),
                Some(_) | None => Ok(None),
            };
        };
        if let Some(&own) = self.store.maps.assoc_generics.get(&(lib, name)) {
            return Ok(Some(tc::AssocGenerics { parent: t.generics, own }));
        }
        // A synthetic associated type (super::rpitit): its trait fn's own parameters.
        let rows = self.rpitit_rows(trait_)?;
        Ok(rows.and_then(|r| r.rows.iter().find(|s| s.name == name)).map(|s| tc::AssocGenerics { parent: t.generics, own: s.own }))
    }

    /// Trait `trait_`'s synthetic associated types ([`super::rpitit::trait_rows`]): `None` for
    /// a key that is no trait, or a trait with no fn returning `impl Trait` (read from
    /// its head's member facts, so such a trait's members are never asked for here). A trait
    /// whose head or members are not made is asked for.
    fn rpitit_rows(&self, trait_: ItemKey) -> Fetch<Option<&super::rpitit::TraitRows>> {
        let Some(lib) = self.keys.library_in(self.names, trait_) else { return Ok(None) };
        let Some(t) = self.store.maps.traits.get(&lib) else {
            return match self.resolver().detail(lib) {
                Some(ItemDetail::Trait) => self.want(trait_),
                Some(_) | None => Ok(None),
            };
        };
        if !super::rpitit::may_have_rows(t) {
            return Ok(None);
        }
        let Some(extra) = self.store.trait_defs.probe(trait_).loaded() else { return self.want(trait_) };
        self.rpitit_retry(trait_, || super::rpitit::trait_rows(self.store, trait_, t, &extra.assoc))
    }

    /// `make` again after each fn signature it needs ([`super::rpitit::Need::Fn`], made or
    /// asked for through [`Self::fn_row`]); a refusal is its gap naming the item (rule 19). A
    /// round makes one more signature, so the cap is never met by a whole program: met, it is
    /// the gap naming `about`.
    fn rpitit_retry<T>(&self, about: ItemKey, make: impl Fn() -> Result<T, super::rpitit::Need>) -> Fetch<T> {
        const ROUNDS: u32 = 4096;
        for _ in 0..ROUNDS {
            match make() {
                Ok(v) => return Ok(v),
                Err(super::rpitit::Need::Fn(f)) => {
                    self.fn_row(f)?;
                }
                Err(super::rpitit::Need::Refused(k, why)) => return self.gap(Gap::FnHead(k, why.into())),
            }
        }
        self.gap(Gap::FnHead(about, "its synthetic associated types (an `impl Trait` of a trait fn) needed more signatures than any trait or impl has".into()))
    }

    /// A type alias's definition from its head (`Maps::aliases`, `Maps::alias_defaults`, made
    /// by `Store::alias`): asked for while its head is not made, the gap naming it when its head
    /// was refused (as `BodyWorld::path` names it), `None` for an item that is no alias.
    fn type_alias_once(&self, item: ItemKey) -> Fetch<Option<tc::AliasDef<'_>>> {
        let Some(lib) = self.keys.library_in(self.names, item) else { return Ok(None) };
        match self.store.maps.aliases.get(&lib) {
            Some(&Some((generics, ty))) => {
                let defaults = self.store.maps.alias_defaults.get(&lib).map(|d| d.as_slice()).unwrap_or(&[]);
                Ok(Some(tc::AliasDef { generics, defaults, ty, types: self.types() }))
            }
            Some(None) => {
                let why = self.store.maps.alias_gaps.get(&lib).map_or_else(|| "(no why recorded)".into(), |w| format!("{w:?}").into_boxed_str());
                self.gap(Gap::AliasHead(lib, why))
            }
            None => match self.resolver().detail(lib) {
                Some(ItemDetail::TypeAlias) => self.store_want(Want::Head(lib)),
                Some(_) | None => Ok(None),
            },
        }
    }
}
