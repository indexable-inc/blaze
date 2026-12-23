//! `blaze_runtime::own` (packages/runtime/ownership.md): the derived properties as this crate's own
//! types meet them, and the handles at run time. The walk itself, each refusal's path and the
//! property test against a reference model are the front end's
//! (`crates/hir-ty-mir/src/tests/consteval/reach.rs`), which evaluate the same text.

use crate::{
    own::{Acyclic, AnySecret, NoCapability, Released, Shared, none},
    sync::{LocalLock, LocalShared},
};

struct List {
    head: u32,
    tail: Option<Box<List>>,
}

#[expect(dead_code, reason = "a shape for the walk to decide, never built")]
struct Counted {
    hits: LocalLock<u32>,
    last: LocalShared<List>,
}

// Decided as the crate compiles: each is the walk's answer for one instance.
const _: () = assert!(none::<List, AnySecret>());

fn acyclic<T: ?Sized + Acyclic>() {}
fn no_capability<T: ?Sized + NoCapability>() {}

/// Types that own themselves only through sole pointers, or hold a counted pointer no cell
/// can reset, are `Acyclic`; plain data holds no capability.
#[test]
fn derived_properties_hold_of_plain_types() {
    acyclic::<List>();
    acyclic::<Counted>();
    acyclic::<Shared<Vec<u8>>>();
    no_capability::<List>();
}

/// An ordinary value in a handle is what it was in an `Arc`: cloned, compared, counted.
#[test]
fn a_handle_to_an_ordinary_value_is_cloned_and_dropped() {
    let first = Shared::new(vec![1u8, 2]);
    let second = first.clone();
    assert!(Shared::ptr_eq(&first, &second));
    assert_eq!(Shared::handles(&first), 2);
    assert_eq!(*second, [1, 2]);
    drop(first);
    assert_eq!(Shared::handles(&second), 1);
}

/// The value comes back from the last handle released, and from no other.
#[test]
fn the_last_release_gives_the_value_back() {
    let first = Shared::holding(List { head: 7, tail: None });
    let second = first.share();
    assert!(matches!(first.release(), Released::NotLast));
    match second.release() {
        Released::Last(list) => assert_eq!((list.head, list.tail.is_none()), (7, true)),
        Released::NotLast => panic!("the last handle gives the value back"),
    }
}
