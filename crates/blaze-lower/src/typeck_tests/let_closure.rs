// Test code (under typeck_tests.rs), said here so the file alone reads as such.
#![cfg(test)]
//! What `to_typeck` hands [`Types::let_closure_regions`] for each closure a `let`'s initializer
//! holds (typeck.rs `Conv::record_let_fn_ptr_regions`): the written type the closure meets and
//! the layers between them the written type does not spell ([`LetPeel`]). The regions and
//! their kinds are the implementor's (front2 body.rs `written_regions`, tested there:
//! `let_closure_regions_record_object_and_fn_ptr_kinds`); this pins the walk that picks the
//! type, for each written shape:
//!
//! - written out (`fn(&u8)`, `&dyn Fn(..)`, `&mut dyn FnMut(..)`, `&&dyn Fn`): every `&` matched
//!   syntactically, no layer, the closure meets the `fn`/`dyn` type itself;
//! - through a type alias (`Named<'_, 'a>` = `&'m mut dyn FnMut(&T<'a>)`): the alias path, one
//!   `Ref` layer per `&` above the closure (this stopped at the `&mut` before);
//! - `Box::new(..)` (and `std::boxed::Box::new`): the `Box<..>` path, one `Box` layer;
//! - left (nothing handed, so the closure's signature is laid by the stricter reading): a call
//!   of another path (`Wrap::new`, `wrap`), a tuple under a layer (its elements' written
//!   types not spelled), a method call.
//!
//! CONTROLS (the coordinator runs them), typeck.rs `record_let_fn_ptr_regions`:
//! - make the `Expr::Ref` arm's `_ => peel.then(LetLayer::Ref)..` `_ => None`: the alias rows
//!   (`alias_ref`, `alias_paren`, `alias_if`, `alias_ref_ref`) hand nothing and fail;
//! - delete the `Expr::Call { .. } if self.is_box_new(callee)?` arm: `boxed`, `boxed_std`,
//!   `ref_box` fail;
//! - delete the `Expr::Array { .. } | Expr::Tuple { .. } if !peel.is_empty() => {}` arm: the
//!   `alias_tuple` row hands a closure under a layer it did not pair with a written type, and
//!   fails.

use blaze_own::Alloc;
use blaze_typeck::{ClosureParamRegion, ItemKey, PNode, PortableTys, WrittenRegion};

use super::NoCfg;
use crate::columns::View;
use crate::form::{ExprId, TypeId, TypeRef};
use crate::typeck::{LetLayer, LetPeel, Refused, Types, to_typeck};
use crate::{Edition, lower_body};

/// A world whose every written type is `bool`, and whose `let_closure_regions` reports what it
/// was handed as records: one per layer (`own` its index, `Named` a `Ref`, `Static` a `Box`),
/// then one whose `own` is `100 +` the written type's kind ([`kind_of`]), all at `ROOT`.
struct Handed;

/// The written type's kind, as [`Handed`] reports it.
fn kind_of(t: TypeRef) -> u32 {
    match t {
        TypeRef::FnPtr { .. } => 0,
        TypeRef::Dyn(_) => 1,
        TypeRef::Path(_) => 2,
        TypeRef::Ref { .. } => 3,
        _ => 9,
    }
}

const FN_PTR: u32 = 100;
const DYN: u32 = 101;
const PATH: u32 = 102;

impl Types for Handed {
    fn ty(&mut self, _: &View<'_>, _: TypeId, tys: &mut PortableTys<'_>) -> Result<blaze_typeck::PTy, Refused> {
        Ok(tys.intern(PNode::Bool).expect("intern bool"))
    }

    fn repeat_len(&mut self, _: &View<'_>, _: ExprId) -> Result<u64, Refused> {
        Ok(0)
    }

    fn const_arg(&mut self, view: &View<'_>, c: crate::ConstIdx, _: &mut PortableTys<'_>) -> Result<blaze_typeck::PTy, Refused> {
        Err(crate::typeck::no_const_arg(view, c))
    }

    fn let_closure_regions(
        &mut self,
        view: &View<'_>,
        t: TypeId,
        peel: LetPeel,
        _: &mut PortableTys<'_>,
        closure: blaze_typeck::ExprId,
        out: &mut dyn FnMut(ClosureParamRegion),
    ) -> bool {
        let root = ClosureParamRegion::ROOT;
        for i in 0..peel.len() {
            let kind = match peel.layer(i) {
                Some(LetLayer::Ref) => WrittenRegion::Named,
                Some(LetLayer::Box) => WrittenRegion::Static,
                None => panic!("layer {i} of {} missing", peel.len()),
            };
            out(ClosureParamRegion { closure, param: u32::MAX, path: root, own: u32::from(i), kind });
        }
        let Ok(written) = view.ty(t) else { panic!("the handed type is the body's") };
        out(ClosureParamRegion { closure, param: u32::MAX, path: root, own: 100 + kind_of(written), kind: WrittenRegion::Inferred });
        true
    }
}

/// `(own, kind)` of every `(closure, u32::MAX)` record of the body `text`, in the order made.
fn handed(text: &str, alloc: Alloc<'_>) -> std::vec::Vec<(u32, WrittenRegion)> {
    let lowered = lower_body(text, Edition::E2024, &mut NoCfg, &mut crate::NoModule, alloc).unwrap_or_else(|need| panic!("{text}: needs {:?}", need.atoms));
    let view = lowered.view();
    let mut tys = PortableTys::new_in(alloc);
    let body = to_typeck(&view, ItemKey(0), &mut tys, &mut Handed, alloc).expect("to_typeck");
    body.closure_param_regions.iter().filter(|r| r.param == u32::MAX).map(|r| (r.own, r.kind)).collect()
}

#[test]
fn a_lets_closure_is_handed_its_written_type_and_layers() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let r = WrittenRegion::Named;
    let b = WrittenRegion::Static;
    let leaf = |k: u32| (k, WrittenRegion::Inferred);

    // Written out: no layer.
    assert_eq!(handed("fn fn_ptr() { let f: fn(&u8) -> &u8 = |x| x; }", alloc), [leaf(FN_PTR)]);
    assert_eq!(handed("fn shared<'a>() { let f: &dyn Fn(&T<'a>) = &|t| {}; }", alloc), [leaf(DYN)]);
    assert_eq!(handed("fn unique<'a>() { let f: &mut dyn FnMut(&T<'a>) = &mut |t| {}; }", alloc), [leaf(DYN)]);
    assert_eq!(handed("fn hrtb<'a>() { let f: &dyn for<'x> Fn(&'x T<'a>) -> X<'a> = &|t| t.x; }", alloc), [leaf(DYN)]);
    assert_eq!(handed("fn ref_ref<'a>() { let f: &&dyn Fn(&T<'a>) = &&|t| {}; }", alloc), [leaf(DYN)]);

    // Through a type alias: one `Ref` layer per `&` the alias hides.
    assert_eq!(handed("fn alias_ref<'a>() { let f: Named<'_, 'a> = &mut |t| {}; }", alloc), [(0, r), leaf(PATH)]);
    assert_eq!(handed("fn alias_paren<'a>() { let f: Named<'_, 'a> = &mut (|t| {}); }", alloc), [(0, r), leaf(PATH)]);
    assert_eq!(handed("fn alias_ref_ref<'a>() { let f: Twice<'a> = &&|t| {}; }", alloc), [(0, r), (1, r), leaf(PATH)]);
    assert_eq!(
        handed("fn alias_if<'a>(c: bool) { let f: Named<'_, 'a> = if c { &mut |t| {} } else { &mut |t| {} }; }", alloc),
        [(0, r), leaf(PATH), (0, r), leaf(PATH)]
    );
    // A written `&` over an alias: matched, then the alias's own `&` a layer.
    assert_eq!(handed("fn ref_alias<'a>() { let f: &Named<'_, 'a> = &&mut |t| {}; }", alloc), [(0, r), leaf(PATH)]);

    // `Box::new`: one `Box` layer.
    assert_eq!(handed("fn boxed<'a>() { let f: Box<dyn Fn(&T<'a>)> = Box::new(|t| {}); }", alloc), [(0, b), leaf(PATH)]);
    assert_eq!(handed("fn boxed_std<'a>() { let f: std::boxed::Box<dyn Fn(&T<'a>)> = std::boxed::Box::new(|t| {}); }", alloc), [(0, b), leaf(PATH)]);
    assert_eq!(handed("fn ref_box<'a>() { let f: &Boxed<'a> = &Box::new(|t| {}); }", alloc), [(0, b), leaf(PATH)]);

    // Left: nothing handed.
    let none: [(u32, WrittenRegion); 0] = [];
    assert_eq!(handed("fn other_call<'a>() { let f: Box<dyn Fn(&T<'a>)> = Wrap::new(|t| {}); }", alloc), none);
    assert_eq!(handed("fn free_call<'a>() { let f: Box<dyn Fn(&T<'a>)> = wrap(|t| {}); }", alloc), none);
    assert_eq!(handed("fn alias_tuple<'a>() { let f: PairRef<'a> = &(|t| {}, 1); }", alloc), none);
    assert_eq!(handed("fn method<'a>() { let f: Box<dyn Fn(&T<'a>)> = make().wrap(|t| {}); }", alloc), none);
}
