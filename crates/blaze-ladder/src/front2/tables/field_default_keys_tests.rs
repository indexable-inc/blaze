//! An ADT's field defaults (RFC 3681) keep their key origins across a frozen head (CI run
//! 46051980331: `bgit::cli::BGIT_CLI`, a `const` of bstd's `CommandSpec` whose `FlagSpec { long:
//! .., .. }` literals read the field defaults of an ADT imported from bstd's frozen head, stopped
//! with "has a head but is filed as no member of a trait, an impl or a module").
//!
//! Where the head is made, `Store::adt` files each default's key as the member `Anon` of its
//! ADT; a store filed from the ADT's record had the defaults' fn heads but no origin for their
//! keys, so the default's lowering (body.rs `lower_member`) refused it. Now tables/head.rs
//! `file_field_defaults` files the same origin from the record (heads.rs `field_default_name`).
//!
//! Cause removed: drop the `file_field_defaults(..)` call in tables/head.rs `file_keys`, and
//! `a_frozen_adt_s_field_defaults_lower_in_the_store_it_is_filed_into` fails at its origin
//! assertion (and `lower_member` returns the CI's "filed as no member" record error).

use blaze_own::cap::Vec;
use crate::guarded::Covariant;

use super::head::{FrozenHead, Plant, export, file_frozen};
use super::head_tests::{a, world_of};
use crate::front2::body::lower_member;
use crate::front2::heads::{Store, Want};
use crate::front2::keys::{Keys, MemberKind, Origin, checker_of};
use crate::front2::source::NamesSource;

/// A struct with two defaults and one field without, and an enum whose SECOND variant's
/// second field has one (the default's variant and field index are in its key's name).
const APP: &str = "#![feature(default_field_values)]
pub struct Opts {
    pub limit: u32 = 42,
    pub name: u32,
    pub depth: u32 = 7,
}
pub enum Mode {
    Off,
    On { a: u32, b: u32 = 3 },
}
";

#[test]
fn a_frozen_adt_s_field_defaults_lower_in_the_store_it_is_filed_into() {
    let (names, sized, frame) = world_of(APP);
    for adt in ["Opts", "Mode"] {
        let mut lib = None;
        NamesSource::each_item(names, 0, &mut |key, _| {
            if NamesSource::name_of(names, key) == Some(adt) {
                lib = Some(key);
            }
        });
        let lib = lib.unwrap_or_else(|| panic!("`{adt}` in the fixture"));
        let mut maker = Store::new(sized, frame, a());
        let mut maker_keys = Keys::new_in(a());
        maker.ensure(names, &mut maker_keys, Want::Adt(lib)).unwrap_or_else(|e| panic!("`{adt}`'s head: {e}"));
        let bytes = export(names, &maker_keys, &mut maker, Want::Adt(lib), Plant::None, a()).unwrap_or_else(|e| panic!("export `{adt}`: {e}"));
        let frozen = FrozenHead::read(&bytes).unwrap_or_else(|e| panic!("read `{adt}`: {e}"));
        let mut seeded = Store::new(sized, frame, a());
        let mut seeded_keys = Keys::new_in(a());
        file_frozen(names, Want::Adt(lib), frozen, &seeded, &seeded_keys, a()).unwrap_or_else(|e| panic!("file `{adt}`: {e}"));
        let alloc = a();
        let (made, filed) = with alloc = alloc {
            let mut made = Covariant::new(Vec::new(), alloc);
            made.extend_from_iter(crate::must_some(maker.field_defaults.get(&checker_of(lib)), "the maker's defaults").iter().flatten().copied());
            let mut filed = Covariant::new(Vec::new(), alloc);
            filed.extend_from_iter(crate::must_some(seeded.field_defaults.get(&checker_of(lib)), "the filed defaults").iter().flatten().copied());
            (made, filed)
        };
        assert_eq!(made.as_slice(), filed.as_slice(), "`{adt}`: the record's default keys are the maker's");
        assert!(!filed.is_empty(), "`{adt}` has field defaults");
        for &dk in filed.iter() {
            let origin = seeded_keys.origin(dk).cloned();
            assert!(
                matches!(&origin, Some(Origin::Member { container, kind: MemberKind::Anon, .. }) if *container == checker_of(lib)),
                "`{adt}`: the default {dk:?} has no `Anon` origin in the store filed from its record: {origin:?}"
            );
            assert_eq!(origin.as_ref(), maker_keys.origin(dk), "`{adt}`: the default {dk:?}'s origin is the maker's");
            let prepared = blaze_scope::body_macros::Prepares::new_in(blaze_own::testing::bump());
            if let Err(e) = lower_member(names, &prepared, &mut seeded_keys, &mut seeded, dk) {
                panic!("`{adt}`: the default {dk:?} does not lower in the filed store: {e}");
            }
        }
    }
}
