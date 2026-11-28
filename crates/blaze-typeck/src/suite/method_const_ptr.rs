//! A `*mut T` receiver of a method whose `self` is `*const T` (rules/method.rs `autoref_ty`,
//! `Autoref::ConstPtr`; rustc's probe.rs `pick_const_ptr_method`): after by value, `&` and
//! `&mut`, a `*mut T` step is tried as `*const T`, the receiver adjusted by
//! `MutToConstPointer` (the Reference, "Type coercions": `*mut T` to `*const T`). Without it
//! the valid `p.get()` below is E0599. There is no adjustment the other way: a `*const T`
//! receiver never reaches a `*mut T` method.
//!
//! The world:
//! ```text
//! struct S {}
//! trait Get { fn get(self) -> u8; }      impl Get for *const S { .. }
//! trait Put { fn put(self) -> u8; }      impl Put for *mut S { .. }
//! trait Both { fn both(self) -> u8; }    impl Both for *const S { .. }  impl Both for *mut S { .. }
//! fn on_mut(p: *mut S) -> u8 { p.<m>() }
//! fn on_const(p: *const S) -> u8 { p.<m>() }
//! ```

use std::string::String;
use std::vec::Vec;

use super::{adjusts, check_body};
use crate::diag::DiagCode;
use crate::fixture::{Bb, Fx};
use crate::ids::{ItemKey, Mutbl};
use crate::infer::InferPlant;
use crate::machine::Plant;
use crate::portable::PNode;

fn world() -> (Fx, ItemKey, ItemKey) {
    let mut fx = Fx::new();
    let s = fx.strukt("S", 0, &[]);
    let s_ty = fx.adt(s, &[]);
    let const_s = fx.ty(PNode::Ptr(Mutbl::Not, s_ty));
    let mut_s = fx.ty(PNode::Ptr(Mutbl::Mut, s_ty));
    let u8_ = fx.u8();
    let p0 = fx.param(0);
    for (name, method, selves) in [("Get", "get", &[const_s][..]), ("Put", "put", &[mut_s][..]), ("Both", "both", &[const_s, mut_s][..])] {
        let tr = fx.tr(name, 1, Vec::new(), &[]);
        fx.trait_fn(tr, method, true, &[p0], u8_);
        fx.use_trait(tr);
        for &self_ty in selves {
            fx.imp(name, 0, self_ty, Some((tr, &[])), &[], Vec::new());
        }
    }
    let on_mut = fx.func("on_mut", 0, &[mut_s], u8_, Vec::new());
    let on_const = fx.func("on_const", 0, &[const_s], u8_, Vec::new());
    fx.finish();
    (fx, on_mut, on_const)
}

/// `fn <owner>(p: ..) -> u8 { p.<method>() }`: the findings' codes and the receiver's
/// adjustments as shown.
fn call(owner: fn(&(Fx, ItemKey, ItemKey)) -> ItemKey, method: &str) -> (Vec<DiagCode>, String) {
    let w = world();
    let mut b = Bb::new();
    let p = b.param("p");
    let recv = b.local(p);
    let m = b.method(recv, method, &[]);
    let root = b.block(&[], Some(m));
    let c = check_body(&w.0, &b, owner(&w), root, Plant::None, InferPlant::None);
    (c.diags.iter().map(|d| d.code).collect(), adjusts(&w.0, &c, recv))
}

/// `p.get()` with `p: *mut S` and `Get` only for `*const S`: accepted, the receiver adjusted
/// `*mut S` to `*const S`. Removing `Autoref::ConstPtr` from `Autoref::ORDER` in
/// rules/method.rs makes it E0599 and fails this test.
///
/// Prints: `test suite::method_const_ptr::a_mut_pointer_receiver_takes_a_const_pointer_method ... ok`
#[test]
fn a_mut_pointer_receiver_takes_a_const_pointer_method() {
    let (diags, adj) = call(|w| w.1, "get");
    assert!(diags.is_empty(), "{diags:?}");
    assert!(adj.starts_with("MutToConstPointer -> "), "the receiver's adjustments: `{adj}`");
}

/// The near misses: `p.put()` with `p: *const S` and `Put` only for `*mut S` is E0599 (no
/// adjustment makes a `*mut`); `p.both()` with `p: *mut S` picks `Both for *mut S` by value,
/// before the `*const` try, so the receiver is not adjusted.
///
/// Prints: `test suite::method_const_ptr::no_const_to_mut_and_by_value_first ... ok`
#[test]
fn no_const_to_mut_and_by_value_first() {
    let (diags, _) = call(|w| w.2, "put");
    assert_eq!(diags, std::vec![DiagCode::NoMethod]);
    let (diags, adj) = call(|w| w.1, "both");
    assert!(diags.is_empty(), "{diags:?}");
    assert_eq!(adj, "", "picked by value: no adjustment");
}
