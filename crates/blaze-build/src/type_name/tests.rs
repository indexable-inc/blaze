//! The printer of `type_name` (type_name.rs), against the forms the pinned core's any.rs
//! documents ("Returns the name of a type as a string slice") and the module doc lists.

use blaze_typeck::{FnPtrHeader, IntTy, ItemKey, List, Mutbl, Name, PNode, PortableTys, UintTy};

use super::{TypeNameError, TypeNames, type_name_text};

const OPTION: ItemKey = ItemKey(0x11);
const DEBUG: ItemKey = ItemKey(0x22);
const SEND: ItemKey = ItemKey(0x33);
const MAIN: ItemKey = ItemKey(0x44);
const UNNAMED: ItemKey = ItemKey(0x55);
const ITERATOR: ItemKey = ItemKey(0x66);
const ITEM: Name = Name(0x77);
const FN: ItemKey = ItemKey(0x88);
const FN_ONCE: ItemKey = ItemKey(0x99);
const SYNC: ItemKey = ItemKey(0xaa);
const OUTPUT: Name = Name(0xbb);

struct Paths;

#[test]
fn malformed_edges_and_noncanonical_dyn_predicates_are_rejected() {
    use blaze_typeck::{PTy, PTys};
    let alloc = blaze_own::testing::heap().alloc();
    let cyclic = [PNode::Slice(PTy(0))];
    assert!(matches!(
        type_name_text(PTys::flat(&cyclic, &[]), PTy(0), &Paths, alloc),
        Err(TypeNameError::NotGround { .. })
    ));
    let mut g = PortableTys::new_in(alloc);
    let Ok(principal) = g.intern(PNode::ExTrait(ITERATOR, List::EMPTY)) else { panic!("intern principal") };
    let Ok(auto) = g.intern(PNode::ExAuto(SEND)) else { panic!("intern auto") };
    let Ok(term) = g.intern(PNode::Bool) else { panic!("intern term") };
    let Ok(binding) = g.intern(PNode::ExProj { trait_: ITERATOR, name: ITEM, args: List::EMPTY, term }) else {
        panic!("intern binding");
    };
    for pair in [[principal, principal], [auto, binding], [auto, principal]] {
        let Ok(args) = g.intern_list(&pair) else { panic!("intern args") };
        let Ok(ty) = g.intern(PNode::Dynamic(args)) else { panic!("intern ty") };
        assert!(matches!(type_name_text(g.view(), ty, &Paths, alloc), Err(TypeNameError::NotGround { .. })));
    }
}

impl TypeNames for Paths {
    fn item_path(&self, item: ItemKey, out: &mut dyn FnMut(&str)) -> bool {
        let p = match item {
            OPTION => "core::option::Option",
            DEBUG => "core::fmt::Debug",
            SEND => "core::marker::Send",
            SYNC => "core::marker::Sync",
            MAIN => "app::main",
            ITERATOR => "core::iter::traits::iterator::Iterator",
            FN => "core::ops::function::Fn",
            FN_ONCE => "core::ops::function::FnOnce",
            _ => return false,
        };
        out(p);
        true
    }

    fn assoc_type_name(&self, trait_: ItemKey, name: Name, out: &mut dyn FnMut(&str)) -> bool {
        let text = match (trait_, name) {
            (ITERATOR, ITEM) => "Item",
            (FN_ONCE, OUTPUT) => "Output",
            _ => return false,
        };
        out(text);
        true
    }
}

/// Each line: the ground type built, then the text it prints. Expected:
/// `(u8, [u16; 2])`, `core::option::Option<i32>`, `&str`, `&mut [u8]`, `*const ()`, `(u8,)`,
/// `fn(u8) -> u8`, `unsafe extern "C" fn()`, `dyn core::fmt::Debug + core::marker::Send`,
/// `dyn core::iter::traits::iterator::Iterator<Item = u8>`, `app::main::{{closure}}`, `!`,
/// `[i8; 3]`; an item with no path refused naming it.
#[test]
fn type_names_print_full_paths_and_arguments() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let mut g = PortableTys::new_in(alloc);
    let mut t = |n: PNode| match g.intern(n) {
        Ok(ty) => ty,
        Err(err) => panic!("intern primitive type: {err:?}"),
    };
    let u8_ = t(PNode::Uint(UintTy::U8));
    let u16_ = t(PNode::Uint(UintTy::U16));
    let i8_ = t(PNode::Int(IntTy::I8));
    let i32_ = t(PNode::Int(IntTy::I32));
    let str_ = t(PNode::Str);
    let never = t(PNode::Never);
    let _ = &mut t;
    let Ok(two) = g.usize_value(2) else { panic!("intern two") };
    let Ok(three) = g.usize_value(3) else { panic!("intern three") };
    let Ok(arr) = g.intern(PNode::Array(u16_, two)) else { panic!("intern arr") };
    let Ok(pair_l) = g.intern_list(&[u8_, arr]) else { panic!("intern pair_l") };
    let Ok(pair) = g.intern(PNode::Tuple(pair_l)) else { panic!("intern pair") };
    let Ok(i32_l) = g.intern_list(&[i32_]) else { panic!("intern i32_l") };
    let Ok(option) = g.intern(PNode::Adt(OPTION, i32_l)) else { panic!("intern option") };
    let Ok(ref_str) = g.intern(PNode::Ref(Mutbl::Not, str_)) else { panic!("intern ref_str") };
    let Ok(slice) = g.intern(PNode::Slice(u8_)) else { panic!("intern slice") };
    let Ok(mut_slice) = g.intern(PNode::Ref(Mutbl::Mut, slice)) else { panic!("intern mut_slice") };
    let Ok(unit) = g.intern(PNode::Tuple(List::EMPTY)) else { panic!("intern unit") };
    let Ok(ptr_unit) = g.intern(PNode::Ptr(Mutbl::Not, unit)) else { panic!("intern ptr_unit") };
    let Ok(one_l) = g.intern_list(&[u8_]) else { panic!("intern one_l") };
    let Ok(one) = g.intern(PNode::Tuple(one_l)) else { panic!("intern one") };
    let Ok(f_l) = g.intern_list(&[u8_, u8_]) else { panic!("intern f_l") };
    let Ok(fn_ptr) = g.intern(PNode::FnPtr(f_l, FnPtrHeader::RUST)) else { panic!("intern fn_ptr") };
    let Ok(unit_l) = g.intern_list(&[unit]) else { panic!("intern unit_l") };
    let Some(c_unsafe) = FnPtrHeader::from_bits(0x81) else { panic!("invalid unsafe C header") };
    let Ok(c_fn) = g.intern(PNode::FnPtr(unit_l, c_unsafe)) else { panic!("intern c_fn") };
    let Ok(debug) = g.intern(PNode::ExTrait(DEBUG, List::EMPTY)) else { panic!("intern debug") };
    let Ok(send) = g.intern(PNode::ExAuto(SEND)) else { panic!("intern send") };
    let Ok(dyn_debug) = g.dynamic(&[debug, send]) else { panic!("intern dyn_debug") };
    let Ok(iter) = g.intern(PNode::ExTrait(ITERATOR, List::EMPTY)) else { panic!("intern iter") };
    let Ok(item) = g.intern(PNode::ExProj { trait_: ITERATOR, name: ITEM, args: List::EMPTY, term: u8_ }) else {
        panic!("intern item");
    };
    let Ok(dyn_iter) = g.dynamic(&[iter, item]) else { panic!("intern dyn_iter") };
    let Ok(closure) = g.intern(PNode::Closure { owner: MAIN, ordinal: 0, args: List::EMPTY }) else {
        panic!("intern closure");
    };
    let Ok(arr3) = g.intern(PNode::Array(i8_, three)) else { panic!("intern arr3") };
    let Ok(unnamed) = g.intern(PNode::Adt(UNNAMED, List::EMPTY)) else { panic!("intern unnamed") };
    let cases = [
        (pair, "(u8, [u16; 2])"),
        (option, "core::option::Option<i32>"),
        (ref_str, "&str"),
        (mut_slice, "&mut [u8]"),
        (ptr_unit, "*const ()"),
        (one, "(u8,)"),
        (fn_ptr, "fn(u8) -> u8"),
        (c_fn, "unsafe extern \"C\" fn()"),
        (dyn_debug, "dyn core::fmt::Debug + core::marker::Send"),
        (dyn_iter, "dyn core::iter::traits::iterator::Iterator<Item = u8>"),
        (closure, "app::main::{{closure}}"),
        (never, "!"),
        (arr3, "[i8; 3]"),
    ];
    let view = g.view();
    for (ty, want) in cases {
        let got = match type_name_text(view, ty, &Paths, alloc) {
            Ok(name) => name,
            Err(err) => panic!("print type name: {err:?}"),
        };
        assert_eq!(got.as_str(), want);
    }
    assert!(matches!(
        type_name_text(view, unnamed, &Paths, alloc),
        Err(TypeNameError::NoPath { item: UNNAMED })
    ));
    println!("type names: 13 printed, 1 refused");
}

#[test]
fn supertrait_projection_passes_declaring_trait_to_assoc_type_name() {
    let heap = blaze_own::testing::heap();
    let alloc = heap.alloc();
    let mut g = PortableTys::new_in(alloc);
    let Ok(u8_) = g.intern(PNode::Uint(UintTy::U8)) else { panic!("intern u8_") };
    let Ok(u16_) = g.intern(PNode::Uint(UintTy::U16)) else { panic!("intern u16_") };
    let Ok(one_u8_l) = g.intern_list(&[u8_]) else { panic!("intern one_u8_l") };
    let Ok(one_u8) = g.intern(PNode::Tuple(one_u8_l)) else { panic!("intern one_u8") };
    let Ok(fn_args) = g.intern_list(&[one_u8]) else { panic!("intern fn_args") };
    let Ok(fn_tr) = g.intern(PNode::ExTrait(FN, fn_args)) else { panic!("intern fn_tr") };
    let Ok(out_proj) = g.intern(PNode::ExProj { trait_: FN_ONCE, name: OUTPUT, args: List::EMPTY, term: u16_ }) else {
        panic!("intern out_proj");
    };
    let Ok(send) = g.intern(PNode::ExAuto(SEND)) else { panic!("intern send") };
    let Ok(sync) = g.intern(PNode::ExAuto(SYNC)) else { panic!("intern sync") };
    let Ok(dyn_fn) = g.dynamic(&[fn_tr, out_proj, send, sync]) else { panic!("intern dyn_fn") };

    // Missing assoc name on wrong declaring trait (FN instead of FN_ONCE) must refuse naming both.
    let Ok(bad_proj) = g.intern(PNode::ExProj { trait_: FN, name: OUTPUT, args: List::EMPTY, term: u16_ }) else {
        panic!("intern bad_proj");
    };
    let Ok(dyn_bad) = g.dynamic(&[fn_tr, bad_proj, send, sync]) else { panic!("intern dyn_bad") };

    let saw = core::cell::Cell::new(None);
    struct Recording<'a> {
        saw: &'a core::cell::Cell<Option<(ItemKey, Name)>>,
    }
    impl TypeNames for Recording<'_> {
        fn item_path(&self, item: ItemKey, out: &mut dyn FnMut(&str)) -> bool {
            Paths.item_path(item, out)
        }
        fn assoc_type_name(&self, trait_: ItemKey, name: Name, out: &mut dyn FnMut(&str)) -> bool {
            self.saw.set(Some((trait_, name)));
            Paths.assoc_type_name(trait_, name, out)
        }
    }

    let view = g.view();
    let got = match type_name_text(view, dyn_fn, &Recording { saw: &saw }, alloc) {
        Ok(name) => name,
        Err(err) => panic!("print type name: {err:?}"),
    };
    assert_eq!(saw.get(), Some((FN_ONCE, OUTPUT)));
    assert_eq!(got.as_str(), "dyn core::ops::function::Fn<(u8,), Output = u16> + core::marker::Send + core::marker::Sync");
    assert!(matches!(
        type_name_text(view, dyn_bad, &Paths, alloc),
        Err(TypeNameError::NoName { trait_: FN, name: OUTPUT })
    ));
}
