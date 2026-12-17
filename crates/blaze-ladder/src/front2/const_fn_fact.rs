//! What a call of a fn item does in a constant (`ConstWorld::fn_kind`), read from the facts
//! front2 holds. A fact it needs and does not find is the evaluator's own typed kind,
//! `FnKind::Missing(Fact)`, which the evaluator refuses as `Refusal::FnFact` naming the callee
//! and the fact: a PENDING refusal (blaze-consteval machine/late.rs `Wait::FnFact`), so code
//! holding it is compiled again once the fact is made (rule 3: no fallback; rule 19: the error
//! names the thing). For ordinary functions this is the declared kind. [`call_decision`]
//! applies the calling unit's purity rules after the callee head is known.
//!
//! The kinds a call in a constant can reach, each from its own fact:
//! - a constructor (tuple struct and tuple variant constructors are const): the store's ctor
//!   row; with no row yet, a tuple STRUCT's ctor by its key's origin (a `MemberKind::Ctor`
//!   member of the struct, variant 0) and an enum's tuple VARIANT by the names library
//!   (`variant_of`): its ADT's row is made later by the layout's own need (consts.rs
//!   `adt_row`), never guessed;
//! - a free fn of any crate (core's `const fn`s included): its head record;
//! - a fn declared in a body (one a macro call wrote included): its local head fact, never from
//!   the names library, which keys no such item;
//! - an impl's fn (`SpecialFields::new()`, `Vec::new()`: protobuf 3.7.2's generated
//!   `default_instance` statics call only inherent `const fn`s of impls, of its own crate and
//!   of alloc): its signature row (`Store::fns`), its own want (`Want::MemberFn`), made on use:
//!   not made yet is [`Fact::Signature`], which [`answer`] makes;
//! - a trait's fn: never reaches here with its row made (`ConstWorld::resolve` answers `None`
//!   for it); without its row, [`Fact::TraitMembers`], made the same way;
//! - a closure: not a fn item (a call of one in a constant is the evaluator's own `Unsupported`
//!   refusal, blaze-consteval machine/code.rs), so never asked here.

use std::boxed::Box;
use std::format;
use std::vec::Vec;

use blaze_consteval::{Fact, FnKind};
use blaze_driver::edition::{CalleeEdition, CallerEdition, UnitDriverConfig};
use blaze_driver::world_hooks::ConstCallDecision;
use blaze_id::ItemKey as LibKey;
use blaze_own::Alloc;
use blaze_surface::ItemDetail;
use blaze_typeck::{ConstCallStatus, ItemKey, Name};

use super::check::Records;
use super::consts::ConstFail;
use super::heads::{Store, Want};
use super::index::Index;
use super::item_shown::{ItemShown, head_error_shown};
use super::keys::{Keys, MemberKind, Origin, checker_of};
use super::source::NamesSource;

/// A known Rust unit has no Blaze edition. A missing unit has no policy.
pub(super) fn unit_config<'n>(names: impl NamesSource<'n>, module: LibKey) -> Option<UnitDriverConfig> {
    Some(UnitDriverConfig::new(names.std_is(names.crate_of(module)?)?.blaze_edition()))
}

/// The caller selects the CTFE rule. The callee's defining module supplies
/// its effect default, including for methods without independent library keys.
pub(super) fn call_decision<'n>(
    names: impl NamesSource<'n>,
    store: &Store<'n>,
    caller: ItemKey,
    callee: ItemKey,
) -> Result<ConstCallDecision, ItemKey> {
    let caller_head = store.fns.get(&caller).ok_or(caller)?;
    let caller_edition = CallerEdition::new(unit_config(names, caller_head.module).ok_or(caller)?);
    let head = store.fns.get(&callee).ok_or(callee)?;
    let callee_edition = CalleeEdition::new(unit_config(names, head.module).ok_or(callee)?);
    Ok(caller_edition.const_eval_call_decision(callee_edition, head.front_function()))
}

/// Missing authority to interpret a call is a failed head read. Propagate
/// it through the same infrastructure path as an unreadable persisted head.
pub(super) fn missing_metadata<'n, S: NamesSource<'n>>(r: &Records<'_, 'n, S>, item: ItemKey) -> ConstFail {
    use super::head_record::HeadAt;
    use super::heads::HeadError;
    let want = super::heads::member_head_want(r.names, r.keys, item).unwrap_or_else(|| {
        Want::Fn(r.keys.library_in(r.names, item).unwrap_or_else(|| super::anon::need_key(item)))
    });
    let error = HeadError::filed(want, HeadAt::Fn(item), "missing function signature or defining unit for const purity");
    ConstFail::Body { item, error: super::body::BodyError::Head { item: want.key(), error } }
}

/// What a call of `item` does in a constant, from front2's facts; a missing fact is
/// `FnKind::Missing` naming it. A made head carries the qualifiers needed here.
pub fn fn_fact<'n, S: NamesSource<'n>>(names: S, keys: &Keys, index: &Index<'n>, store: &Store<'n>, item: ItemKey) -> FnKind {
    if let Some(c) = store.ctors.get(&item) {
        let variant = keys.library_in(names, item).and_then(|lib| names.variant_of(lib)).map_or(0, |(_, i)| i);
        return FnKind::Ctor { adt: c.adt, variant };
    }
    if let Some(Origin::Member { container, kind, .. }) = keys.origin(item) {
        return member_fact(names, keys, index, store, item, *container, *kind);
    }
    // An item declared in a body (core's `const fn precondition_check`, which
    // `assert_unsafe_precondition!` writes in a block of `Layout::from_size_align_unchecked`;
    // the `const fn gcd` of `<[T]>::align_to_offsets`): `Keys::local` files its key as an
    // `Origin::Item`, so `library_in` gives its library key, but the names library keys no such
    // item. Its head is read from the enclosing body's local facts (locals.rs `Locals::head`).
    if let Some(f) = store.fns.get(&item) {
        return f.const_call(names, index);
    }
    if let Some(local) = store.locals.head(item) {
        use super::locals::LocalKind;
        return match local.kind {
            LocalKind::Fn => FnKind::Missing(Fact::Signature),
            LocalKind::Const | LocalKind::Static | LocalKind::Struct | LocalKind::Enum | LocalKind::Union | LocalKind::Trait
            | LocalKind::TypeAlias | LocalKind::Impl | LocalKind::Use | LocalKind::Mod | LocalKind::ExternBlock
            | LocalKind::ExternCrate | LocalKind::MacroRules | LocalKind::MacroDef | LocalKind::Other => FnKind::Missing(Fact::NotAFn),
        };
    }
    match keys.library_in(names, item) {
        Some(lib) => match names.variant_of(lib) {
            // An enum's tuple variant whose ADT row is not made: a ctor by the names library.
            Some((enum_, variant)) => FnKind::Ctor { adt: checker_of(enum_), variant },
            None => FnKind::Missing(Fact::Signature),
        },
        // A fn declared in a body: its row, made when its enclosing body was lowered.
        None => match store.fns.get(&item) {
            Some(f) => f.const_call(names, index),
            None => FnKind::Missing(Fact::Origin),
        },
    }
}

/// A member's kind: a struct's ctor, or a fn of an impl or a trait by its signature row.
fn member_fact<'n, S: NamesSource<'n>>(
    names: S,
    keys: &Keys,
    index: &Index<'n>,
    store: &Store<'n>,
    item: ItemKey,
    container: ItemKey,
    kind: MemberKind,
) -> FnKind {
    match kind {
        // A tuple struct's ctor (heads.rs files it as the struct's `Ctor` member) whose row is
        // not made: the struct's one variant.
        MemberKind::Ctor => return FnKind::Ctor { adt: container, variant: 0 },
        MemberKind::Fn => {}
        MemberKind::Const | MemberKind::Type | MemberKind::Anon => return FnKind::Missing(Fact::NotAFn),
    }
    if let Some(f) = store.fns.get(&item) {
        return f.const_call(names, index);
    }
    if store.fn_gaps.contains_key(&item) {
        return FnKind::Missing(Fact::SignatureRefused);
    }
    if super::heads::member_fn_want(names, keys, item).is_some() {
        return FnKind::Missing(Fact::Signature);
    }
    match keys.library_in(names, container) {
        Some(trait_) if matches!(names.detail_of(trait_), Some(ItemDetail::Trait)) => FnKind::Missing(Fact::TraitMembers),
        Some(_) | None => FnKind::Missing(Fact::Container),
    }
}

/// The evaluator refused a call of `callee` as `Refusal::FnFact { fact }` (the fact rides on
/// the refusal: nothing is read again here but what makes it). A fact a record supplies (an
/// impl's fn's signature, a trait's members) is made, and `Ok(())` says to evaluate the need
/// again: the code holding the refusal is pending, so the evaluator compiles it again
/// (blaze-consteval machine/late.rs). `made` holds the callees made in this evaluation: each
/// is made at most once (rule 18), so a fact still missing after its record is made is named
/// ([`ConstFail::FnFact`] with `made`), never made again. Any other fact is the refusal.
pub(super) fn answer<'n, S: NamesSource<'n>>(r: &mut Records<'_, 'n, S>, made: &mut Vec<ItemKey, Alloc<'static>>, callee: ItemKey, fact: Fact) -> Result<(), ConstFail> {
    let want = match fact {
        Fact::Signature => super::heads::member_fn_want(r.names, &*r.keys, callee),
        Fact::TraitMembers => match r.keys.origin(callee) {
            Some(Origin::Member { container, .. }) => r.keys.library_in(r.names, *container).map(Want::Members),
            Some(Origin::Item(_)) | None => None,
        },
        Fact::Text | Fact::Crate | Fact::Head | Fact::IntrinsicName | Fact::SignatureRefused | Fact::Container | Fact::NotAFn
        | Fact::Origin => None,
    };
    let Some(want) = want else {
        if matches!(fact, Fact::Signature | Fact::Crate | Fact::Head) {
            return Err(missing_metadata(r, callee));
        }
        // The store's own words for a signature it refused (its `fn_gaps` row).
        let why = match fact {
            Fact::SignatureRefused => r.store.fn_gaps.get(&callee).map(|w| format!("{w:?}").into_boxed_str()),
            Fact::Text | Fact::Crate | Fact::Head | Fact::IntrinsicName | Fact::Signature | Fact::TraitMembers | Fact::Container | Fact::NotAFn
            | Fact::Origin => None,
        };
        return Err(ConstFail::FnFact { callee, shown: shown(r, callee), fact, made: None, why });
    };
    if made.contains(&callee) {
        if fact == Fact::Signature {
            return Err(missing_metadata(r, callee));
        }
        let why = Some(Box::from("it was made once in this evaluation already and the fact is still missing"));
        return Err(ConstFail::FnFact { callee, shown: shown(r, callee), fact, made: Some(want), why });
    }
    made.push(callee);
    match r.store.ensure(r.names, &mut *r.keys, want) {
        Ok(()) => Ok(()),
        Err(e) => {
            if let Some(infra) = super::consts::head_infra_error(&e) {
                return Err(ConstFail::Body {
                    item: callee,
                    error: super::body::BodyError::Head { item: want.key(), error: infra },
                });
            }
            let why = Some(head_error_shown(r.names, &e).into_boxed_str());
            Err(ConstFail::FnFact { callee, shown: shown(r, callee), fact, made: Some(want), why })
        }
    }
}

/// `callee` as a refusal names it: its whole path and key (item_shown.rs).
pub(super) fn shown<'n, S: NamesSource<'n>>(r: &Records<'_, 'n, S>, callee: ItemKey) -> Box<str> {
    ItemShown::of(r.names, &*r.keys, callee).boxed()
}

/// Shared `#[rustc_const_unstable]` stability check for both check-time (`BodyWorld::const_call`)
/// and eval-time (`ConstsWorld::const_unstable_denied`) — one home for the rule (rule 30).
///
/// Returns `Some(feature)` when calling `callee` (whose head `callee_head` carries
/// `#[rustc_const_unstable(feature = ..)]`) from `owner` in module `caller_module` is refused.
pub fn const_unstable_denied<'n, S: NamesSource<'n>>(
    names: S,
    store: &Store<'n>,
    owner: ItemKey,
    caller_module: LibKey,
    callee_head: &super::heads::FnHead<'n>,
) -> Option<Name> {
    let u = callee_head.const_unstable.as_ref()?;
    let feat_name = Name::of(&u.feature);
    let implied_name = u.implied_by.as_deref().map(Name::of);

    // 1. Enclosing `const fn` allows this unstable const feature via `#[rustc_allow_const_fn_unstable]`,
    //    or is itself exempt via `#[rustc_do_not_const_check]`.
    if let Some(owner_head) = store.fns.get(&owner) {
        if owner_head.qualifiers.do_not_const_check() {
            return None;
        }
        if owner_head.allow_const_fn_unstable.contains(&feat_name)
            || implied_name.is_some_and(|g| owner_head.allow_const_fn_unstable.contains(&g))
        {
            return None;
        }
    }

    // 2. Caller crate enables `#![feature(F)]` (or `implied_by`), or is a `staged_api` stdlib
    //    crate (`core`, `alloc`, `std`) calling within its own crate or with matching stability.
    if let Some(body_crate) = names.crate_of(caller_module) {
        if names.has_feature(body_crate, &u.feature) == Some(true) {
            return None;
        }
        if u.implied_by
            .as_deref()
            .is_some_and(|by| names.has_feature(body_crate, by) == Some(true))
        {
            return None;
        }
        if names.has_feature(body_crate, "staged_api") == Some(true) {
            let callee_crate = names.crate_of(callee_head.module);
            if callee_crate == Some(body_crate) {
                return None;
            }
            if let Some(owner_head) = store.fns.get(&owner) {
                if owner_head.const_unstable.as_ref().is_some_and(|ou| ou.feature == u.feature) {
                    return None;
                }
            }
        }
    }

    Some(feat_name)
}

/// Checks whether `callee` may be called from a `const` context in `owner` (module `caller_module`).
/// Returns `None` when `callee`'s head is not yet present in `store` (so `BodyWorld` should load it
/// via `want`), or `Some(ConstCallStatus)` once known.
pub fn const_call_status<'n, S: NamesSource<'n>>(
    names: S,
    keys: &Keys,
    index: &Index<'n>,
    store: &Store<'n>,
    owner: ItemKey,
    caller_module: LibKey,
    callee: ItemKey,
) -> Option<ConstCallStatus> {
    // Tuple struct and tuple enum variant constructors are always const.
    if store.ctors.contains_key(&callee) {
        return Some(ConstCallStatus::Allowed);
    }
    if let Some(Origin::Member { kind: MemberKind::Ctor, .. }) = keys.origin(callee) {
        return Some(ConstCallStatus::Allowed);
    }
    if keys.library_in(names, callee).and_then(|lib| names.variant_of(lib)).is_some() {
        return Some(ConstCallStatus::Allowed);
    }

    let callee_head = store.fns.get(&callee)?;
    match callee_head.const_call(names, index) {
        FnKind::Panic | FnKind::Ctor { .. } | FnKind::Missing(_) => Some(ConstCallStatus::Allowed),
        FnKind::Const | FnKind::Intrinsic(_) => match const_unstable_denied(names, store, owner, caller_module, callee_head) {
            Some(feat) => Some(ConstCallStatus::Unstable(feat)),
            None => Some(ConstCallStatus::Allowed),
        },
        FnKind::UnknownIntrinsic
            if callee_head.qualifiers.is_const()
                || callee_head.qualifiers.is_const_stable()
                || callee_head.const_unstable.is_some() =>
        {
            match const_unstable_denied(names, store, owner, caller_module, callee_head) {
                Some(feat) => Some(ConstCallStatus::Unstable(feat)),
                None => Some(ConstCallStatus::Allowed),
            }
        }
        FnKind::NotConst | FnKind::UnknownIntrinsic => Some(ConstCallStatus::NotConst),
    }
}

#[cfg(test)]
mod tests {
    use crate::front2::project::{BodyRef, ProjectWorld};
    use crate::front2::source::NamesSource;
    use crate::front2::tables::head_tests::{a, world_of};
    use blaze_id::ItemKey as LibKey;

    fn find_item(names: crate::front2::tables::head_tests::Src, name: &str) -> LibKey {
        let mut found = None;
        NamesSource::each_item(names, 0, &mut |key, _| {
            if NamesSource::name_of(names, key) == Some(name) {
                found = Some(key);
            }
        });
        found.unwrap_or_else(|| panic!("item `{name}` not found"))
    }

    #[test]
    fn call_decision_names_the_missing_head_on_either_side() {
        use crate::front2::heads::{Store, Want};
        use crate::front2::keys::{Keys, checker_of};
        let (names, sized, frame) = world_of("const fn caller() {} const fn callee() {}");
        let caller = find_item(names, "caller");
        let callee = find_item(names, "callee");
        for (present, missing) in [(callee, caller), (caller, callee)] {
            let mut keys = Keys::new_in(a());
            let mut store = Store::new(sized, frame, a());
            crate::must_ok(store.ensure(names, &mut keys, Want::Fn(present)), "present head");
            assert_eq!(super::call_decision(names, &store, checker_of(caller), checker_of(callee)), Err(checker_of(missing)));
        }
    }

    #[test]
    fn missing_signature_is_retryable_until_its_head_is_filed() {
        use crate::front2::check::{BuildOrder, Records};
        use crate::front2::heads::{HeadError, Store, Want};
        use crate::front2::index::Index;
        use crate::front2::keys::{Keys, checker_of};
        use blaze_consteval::{Fact, FnKind};
        let (names, sized, frame) = world_of("const C: u32 = f(); const fn f() -> u32 { 1 }");
        let caller = find_item(names, "C");
        let callee = find_item(names, "f");
        let index = crate::must_ok(Index::from_source(names, &[1]), "index");
        let mut keys = Keys::new_in(a());
        let mut store = Store::new(sized, frame, a());
        crate::must_ok(store.ensure(names, &mut keys, Want::Fn(caller)), "const head");
        let key = crate::must_ok(keys.item(callee), "callee key");
        assert_eq!(super::fn_fact(names, &keys, &index, &store, key), FnKind::Missing(Fact::Signature));
        assert_eq!(super::call_decision(names, &store, checker_of(caller), key), Err(key));
        let mut buckets = None;
        let mut records = Records {
            names, keys: &mut keys, index: &index, store: &mut store, buckets: &mut buckets,
            order: BuildOrder::AsAsked, consts: None,
        };
        let mut made = std::vec::Vec::new_in(a());
        let failure = crate::must_err(super::answer(&mut records, &mut made, key, Fact::Signature), "unfiled signature");
        assert!(matches!(failure.infra_head_error(), Some(HeadError::Filed { .. })));
        crate::must_ok(store.ensure(names, &mut keys, Want::Fn(callee)), "callee head");
        assert_eq!(super::fn_fact(names, &keys, &index, &store, key), FnKind::Const);
        assert!(super::call_decision(names, &store, checker_of(caller), key).is_ok_and(|d| !d.const_purity_denied()));
    }

    #[test]
    fn front2_enforces_e0015_and_const_unstable_end_to_end() {
        const SRC: &str = r#"#![no_std]
pub struct Pair(pub u32, pub u32);
impl Pair {
    pub const fn make(x: u32) -> Self { Pair(x, x) }
    pub fn runtime_only(&self) -> u32 { self.0 }
}
pub fn non_const() -> u32 { 1 }
pub const fn ok_helper() -> u32 { 2 }

#[rustc_const_unstable(feature = "my_const_feat", issue = "none")]
pub const fn unstable_helper() -> u32 { 3 }

pub const fn bad_call() -> u32 { non_const() }
pub const fn bad_method() -> u32 {
    let p = Pair(1, 2);
    p.runtime_only()
}
pub const BAD_CONST: u32 = non_const();
pub static BAD_STATIC: u32 = non_const();
pub fn bad_const_block() -> u32 { const { non_const() } }

pub const fn good_calls() -> Pair {
    let _f = || non_const();
    let x = ok_helper();
    Pair::make(x)
}
pub const GOOD_CONST: u32 = ok_helper();
pub static GOOD_STATIC: u32 = ok_helper();

pub const fn bad_unstable_call() -> u32 { unstable_helper() }

#[rustc_allow_const_fn_unstable(my_const_feat)]
pub const fn allowed_unstable_call() -> u32 { unstable_helper() }

#[rustc_do_not_const_check]
pub const fn unchecked_const_fn() -> u32 { non_const() }
"#;
        let (names, _, frame) = world_of(SRC);
        let mut world = crate::must_ok(ProjectWorld::from_records(names, frame, &[1], a()), "project world");

        for bad in ["bad_call", "bad_method", "BAD_CONST", "BAD_STATIC", "bad_const_block"] {
            let v = world.check(BodyRef::Free(find_item(names, bad)), a());
            assert!(v.refused.is_none(), "`{bad}` refused: {:?}", v.refused);
            assert!(
                v.diagnostics.iter().any(|d| d.code == "E0015"),
                "`{bad}` expected E0015, got {:?}",
                v.diagnostics
            );
        }

        for good in ["good_calls", "GOOD_CONST", "GOOD_STATIC", "allowed_unstable_call", "unchecked_const_fn"] {
            let v = world.check(BodyRef::Free(find_item(names, good)), a());
            assert!(
                v.refused.is_none() && v.gaps.is_empty() && v.diagnostics.is_empty(),
                "`{good}` expected clean, got {:?}",
                (&v.refused, &v.gaps, &v.diagnostics)
            );
        }

        let u = world.check(BodyRef::Free(find_item(names, "bad_unstable_call")), a());
        assert!(u.refused.is_none(), "`bad_unstable_call` refused: {:?}", u.refused);
        assert!(
            u.diagnostics.iter().any(|d| d.text.contains("not yet stable as a const fn")),
            "`bad_unstable_call` expected unstable-const-fn diagnostic, got {:?}",
            u.diagnostics
        );
    }

    #[test]
    fn front2_allows_const_unstable_with_crate_feature() {
        const SRC: &str = r#"#![no_std]
#![feature(my_const_feat)]

#[rustc_const_unstable(feature = "my_const_feat", issue = "none")]
pub const fn unstable_helper() -> u32 { 3 }

pub const fn caller_with_feature() -> u32 { unstable_helper() }
"#;
        let (names, _, frame) = world_of(SRC);
        let mut world = crate::must_ok(ProjectWorld::from_records(names, frame, &[1], a()), "project world");
        let v = world.check(BodyRef::Free(find_item(names, "caller_with_feature")), a());
        assert!(
            v.refused.is_none() && v.gaps.is_empty() && v.diagnostics.is_empty(),
            "`caller_with_feature` expected clean, got {:?}",
            (&v.refused, &v.gaps, &v.diagnostics)
        );
    }

    #[test]
    fn front2_allows_comptime_unknown_intrinsic_call() {
        const SRC: &str = r#"#![no_std]
#![feature(intrinsics, rustc_attrs)]

#[rustc_intrinsic]
#[rustc_comptime]
pub fn type_id_generics_stub() -> u32;

#[rustc_comptime]
pub fn caller() -> u32 { type_id_generics_stub() }
"#;
        let (names, _, frame) = world_of(SRC);
        let mut world = crate::must_ok(ProjectWorld::from_records(names, frame, &[1], a()), "project world");
        let v = world.check(BodyRef::Free(find_item(names, "caller")), a());
        assert!(
            v.refused.is_none() && v.gaps.is_empty() && v.diagnostics.is_empty(),
            "`caller` expected clean for #[rustc_comptime] intrinsic, got {:?}",
            (&v.refused, &v.gaps, &v.diagnostics)
        );
    }
}
