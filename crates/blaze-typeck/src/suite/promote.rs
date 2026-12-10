//! Constant promotion (rules/promote.rs, ASYNC.md D-A10): a shared borrow of a promotable
//! value of a `Freeze` type with no drop glue is listed in `Checked::promoted`, so the builder
//! makes it a `'static` slot instead of a frame temporary.
//!
//! The Reference, "Destructors", "Constant promotion": "Promotion of a value expression to a
//! `'static` slot occurs when the expression could be written in a constant and borrowed, and
//! that borrow could be dereferenced where the expression was originally written, without
//! changing the runtime behavior. That is, the promoted expression can be evaluated at
//! compile-time and the resulting value does not contain interior mutability or destructors".
//! The pinned core marks the waker vtable's constructor promotable (core/src/task/wake.rs):
//! `#[rustc_promotable] ... pub const fn new(clone: .., wake: .., wake_by_ref: .., drop: ..) ->
//! Self`, and marks interior mutability by the auto trait (core/src/marker.rs): `#[lang =
//! "freeze"] pub unsafe auto trait Freeze {}` with `impl<T: PointeeSized> !Freeze for
//! UnsafeCell<T> {}`.
//!
//! The world:
//! ```text
//! #[lang = "sized"] trait Sized {}
//! #[lang = "freeze"] unsafe auto trait Freeze {}
//! struct RawWakerVTable { clone: u64, wake: u64, wake_by_ref: u64, drop: u64 }
//! #[rustc_promotable] const fn new(a: u64, b: u64, c: u64, d: u64) -> RawWakerVTable;
//! struct UnsafeCell<T> { value: T }
//! impl<T> !Freeze for UnsafeCell<T> {}
//! struct Cell { value: UnsafeCell<u64> }
//! #[rustc_promotable] const fn cell(v: u64) -> Cell;
//! ```

use super::check_body;
use crate::fixture::{Bb, Fx};
use crate::ids::{ItemKey, LangItem, Mutbl, UintTy};
use crate::infer::InferPlant;
use crate::machine::Plant;
use crate::portable::PNode;
use crate::world::{ImplPolarity, TypeAttrs};

/// `fn f() -> &'static <made> { &<ctor>(1, 2, 3, 4) }` (or `&cell(1)` for `cell`), checked in
/// the module doc's world; `promotable` sets `#[rustc_promotable]` on the called fn. Returns
/// the record and the borrow's expression.
fn borrow_of_call(cell: bool, promotable: bool) -> (crate::Checked<'static>, crate::ids::ExprId) {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, [].into(), &[]);
    fx.lang(LangItem::Sized, sized);
    let freeze = fx.tr("Freeze", 1, [].into(), &[]);
    fx.auto(freeze);
    fx.lang(LangItem::Freeze, freeze);
    let u64_ = fx.ty(PNode::Uint(UintTy::U64));
    let vt = fx.strukt("RawWakerVTable", 0, &[("clone", u64_), ("wake", u64_), ("wake_by_ref", u64_), ("drop", u64_)]);
    let vt_ty = fx.adt(vt, &[]);
    let p0 = fx.param(0);
    let uc = fx.strukt("UnsafeCell", 1, &[("value", p0)]);
    let uc_p0 = fx.adt(uc, &[p0]);
    let neg = fx.imp("!Freeze for UnsafeCell<T>", 1, uc_p0, Some((freeze, &[])), &[], [].into());
    fx.set_polarity(neg, ImplPolarity::Negative);
    let uc_u64 = fx.adt(uc, &[u64_]);
    let cell_s = fx.strukt("Cell", 0, &[("value", uc_u64)]);
    let cell_ty = fx.adt(cell_s, &[]);
    let callee: ItemKey = if cell {
        fx.func("cell", 0, &[u64_], cell_ty, [].into())
    } else {
        fx.func("new", 0, &[u64_, u64_, u64_, u64_], vt_ty, [].into())
    };
    if promotable {
        fx.set_attrs(callee, TypeAttrs(TypeAttrs::PROMOTABLE));
    }
    let out = if cell { fx.r(Mutbl::Not, cell_ty) } else { fx.r(Mutbl::Not, vt_ty) };
    let owner = fx.func("f", 0, &[], out, [].into());
    fx.finish();
    let mut bb = Bb::new();
    let (path, n) = if cell { (bb.path(&["cell"]), 1) } else { (bb.path(&["new"]), 4) };
    let mut args = blaze_own::Vec::new_in(blaze_own::testing::heap().alloc());
    for _ in 0..n {
        args.push(bb.int(None));
    }
    let call = bb.call(path, &args);
    let r = bb.borrow(Mutbl::Not, call);
    let root = bb.block(&[], Some(r));
    let c = check_body(&fx, &bb, owner, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "the body checks clean: {:?}", c.diags);
    (c, r)
}

/// PROMOTED: `&new(1, 2, 3, 4)` of a `#[rustc_promotable]` fn returning a struct of four
/// words (core's `RawWakerVTable::new`) is listed; without the attribute it is not (a rule that
/// promoted every call of a `const fn` would list it: a call may have effects a `'static`
/// slot evaluated once cannot repeat). Before rules/promote.rs nothing was listed and the
/// builder borrowed a frame temporary, returned dangling. Prints nothing; passes as
/// `test blaze-typeck: exit 0; ..`.
#[test]
fn raw_waker_vtable_new_is_promoted() {
    let (c, r) = borrow_of_call(false, true);
    assert_eq!(&c.promoted[..], &[r][..], "`&RawWakerVTable::new(..)` is a promoted borrow");
    let (c, _) = borrow_of_call(false, false);
    assert!(c.promoted.is_empty(), "a call of a fn not marked `#[rustc_promotable]` is not promoted: {:?}", c.promoted);
}

/// NOT PROMOTED: `&cell(1)` of a `#[rustc_promotable]` fn whose value holds an `UnsafeCell`
/// (`!Freeze`) is not listed: "the resulting value does not contain interior mutability" fails.
/// A rule that skipped the `Freeze` check would list it.
#[test]
fn a_cell_is_not_promoted() {
    let (c, _) = borrow_of_call(true, true);
    assert!(c.promoted.is_empty(), "a value with interior mutability is never promoted: {:?}", c.promoted);
}

/// SHARED AUTOREF PROMOTION: `Fork::B.boxed()` autorefs `Fork::B` via
/// `AdjustKind::Borrow { mutbl: Not, raw: false }` (no `Expr::Ref` in the AST). Because `Fork`
/// is `Freeze` with no drop glue and `Fork::B` is a unit variant ctor, the receiver is listed
/// in `Checked::promoted` so the builder emits a `'static` constant row instead of a dangling
/// stack temporary (the tempo-chainspec `EthereumHardfork::Frontier.boxed()` SIGTRAP). A
/// `&mut self` autoref (`Fork::B.touch_mut()`) and a `!Freeze` receiver (`cell(1).peek()`) are
/// never promoted.
#[test]
fn shared_autoref_of_unit_variant_is_promoted() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Default::default(), &[]);
    fx.lang(LangItem::Sized, sized);
    let freeze = fx.tr("Freeze", 1, Default::default(), &[]);
    fx.auto(freeze);
    fx.lang(LangItem::Freeze, freeze);
    let u64_ = fx.ty(PNode::Uint(UintTy::U64));
    let (fork, _) = fx.enum_("Fork", 0, &[("A", &[]), ("B", &[])]);
    let fork_ty = fx.adt(fork, &[]);
    let fork_ref = fx.r(Mutbl::Not, fork_ty);
    let fork_mut = fx.r(Mutbl::Mut, fork_ty);
    let fork_imp = fx.imp("impl Fork", 0, fork_ty, None, &[], Default::default());
    fx.impl_fn(fork_imp, "boxed", true, &[fork_ref], fork_ref);
    fx.impl_fn(fork_imp, "touch_mut", true, &[fork_mut], u64_);

    let p0 = fx.param(0);
    let uc = fx.strukt("UnsafeCell", 1, &[("value", p0)]);
    let uc_p0 = fx.adt(uc, &[p0]);
    let neg = fx.imp("!Freeze for UnsafeCell<T>", 1, uc_p0, Some((freeze, &[])), &[], Default::default());
    fx.set_polarity(neg, ImplPolarity::Negative);
    let uc_u64 = fx.adt(uc, &[u64_]);
    let cell_s = fx.strukt("Cell", 0, &[("value", uc_u64)]);
    let cell_ty = fx.adt(cell_s, &[]);
    let cell_ref = fx.r(Mutbl::Not, cell_ty);
    let cell_imp = fx.imp("impl Cell", 0, cell_ty, None, &[], Default::default());
    fx.impl_fn(cell_imp, "peek", true, &[cell_ref], u64_);
    let mk_cell = fx.func("cell", 0, &[u64_], cell_ty, Default::default());
    fx.set_attrs(mk_cell, TypeAttrs(TypeAttrs::PROMOTABLE));

    let f_shared = fx.func("f_shared", 0, &[], fork_ref, Default::default());
    let f_mut = fx.func("f_mut", 0, &[], u64_, Default::default());
    let f_cell = fx.func("f_cell", 0, &[], u64_, Default::default());
    fx.finish();

    // `Fork::B.boxed()` -> receiver `Fork::B` is promoted.
    let mut bb = Bb::new();
    let b = bb.path(&["Fork", "B"]);
    let call = bb.method(b, "boxed", &[]);
    let root = bb.block(&[], Some(call));
    let c = check_body(&fx, &bb, f_shared, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "f_shared checks clean: {:?}", c.diags);
    assert_eq!(&c.promoted[..], &[b][..], "`Fork::B.boxed()` promotes its shared-autoref receiver");

    // `Fork::B.touch_mut()` -> `&mut` autoref is NOT promoted.
    let mut bb = Bb::new();
    let b = bb.path(&["Fork", "B"]);
    let call = bb.method(b, "touch_mut", &[]);
    let root = bb.block(&[], Some(call));
    let c = check_body(&fx, &bb, f_mut, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "f_mut checks clean: {:?}", c.diags);
    assert!(c.promoted.is_empty(), "a `&mut` autoref is never promoted: {:?}", c.promoted);

    // `cell(1).peek()` -> `!Freeze` receiver is NOT promoted.
    let mut bb = Bb::new();
    let path = bb.path(&["cell"]);
    let one = bb.int(None);
    let made = bb.call(path, &[one]);
    let call = bb.method(made, "peek", &[]);
    let root = bb.block(&[], Some(call));
    let c = check_body(&fx, &bb, f_cell, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "f_cell checks clean: {:?}", c.diags);
    assert!(c.promoted.is_empty(), "a `!Freeze` autoref is never promoted: {:?}", c.promoted);
}

/// CONST FIELD PROMOTION: `&ALIGNED_BYTES.bytes` (hashbrown's `Group::static_empty`) and `&PAIR.0`
/// are promoted when the base is a promotable `Freeze` rvalue without drop glue and without a
/// `Deref` adjustment. A field of a `!Freeze` base (`&CELL_PAIR.1`) or through a reference deref
/// (`&REF_CONST.bytes`) is never promoted.
#[test]
fn const_field_projection_is_promoted_when_base_is_promotable_freeze() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Default::default(), &[]);
    fx.lang(LangItem::Sized, sized);
    let freeze = fx.tr("Freeze", 1, Default::default(), &[]);
    fx.auto(freeze);
    fx.lang(LangItem::Freeze, freeze);
    let u8_ = fx.u8();
    let u64_ = fx.ty(PNode::Uint(UintTy::U64));
    let align_arr = fx.array(u64_, 0);
    let bytes_arr = fx.array(u8_, 8);
    let aligned = fx.strukt("AlignedBytes", 0, &[("_align", align_arr), ("bytes", bytes_arr)]);
    let aligned_ty = fx.adt(aligned, &[]);
    fx.konst("ALIGNED_BYTES", aligned_ty);

    let pair_ty = fx.tuple(&[u8_, u64_]);
    fx.konst("PAIR", pair_ty);

    let p0 = fx.param(0);
    let uc = fx.strukt("UnsafeCell", 1, &[("value", p0)]);
    let uc_p0 = fx.adt(uc, &[p0]);
    let neg = fx.imp("!Freeze for UnsafeCell<T>", 1, uc_p0, Some((freeze, &[])), &[], Default::default());
    fx.set_polarity(neg, ImplPolarity::Negative);
    let uc_u8 = fx.adt(uc, &[u8_]);
    let cell_pair_ty = fx.tuple(&[uc_u8, u8_]);
    fx.konst("CELL_PAIR", cell_pair_ty);

    let aligned_ref = fx.r(Mutbl::Not, aligned_ty);
    fx.konst("REF_CONST", aligned_ref);

    let bytes_ref = fx.r(Mutbl::Not, bytes_arr);
    let u8_ref = fx.r(Mutbl::Not, u8_);
    let f_bytes = fx.func("f_bytes", 0, &[], bytes_ref, Default::default());
    let f_pair = fx.func("f_pair", 0, &[], u8_ref, Default::default());
    let f_cell = fx.func("f_cell", 0, &[], u8_ref, Default::default());
    let f_deref = fx.func("f_deref", 0, &[], bytes_ref, Default::default());
    fx.finish();

    // Case 1: `&ALIGNED_BYTES.bytes` -> promoted.
    let mut bb = Bb::new();
    let base = bb.path(&["ALIGNED_BYTES"]);
    let field = bb.e(crate::body::Expr::Field { base, name: crate::ids::Name::of("bytes") });
    let r = bb.borrow(Mutbl::Not, field);
    let root = bb.block(&[], Some(r));
    let c = check_body(&fx, &bb, f_bytes, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "f_bytes checks clean: {:?}", c.diags);
    assert_eq!(&c.promoted[..], &[r][..], "`&ALIGNED_BYTES.bytes` must be promoted");

    // Case 2: `&PAIR.0` -> promoted.
    let mut bb = Bb::new();
    let base = bb.path(&["PAIR"]);
    let field = bb.e(crate::body::Expr::TupleField { base, index: 0 });
    let r = bb.borrow(Mutbl::Not, field);
    let root = bb.block(&[], Some(r));
    let c = check_body(&fx, &bb, f_pair, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "f_pair checks clean: {:?}", c.diags);
    assert_eq!(&c.promoted[..], &[r][..], "`&PAIR.0` must be promoted");

    // Case 3: `&CELL_PAIR.1` -> base is `!Freeze`, NOT promoted.
    let mut bb = Bb::new();
    let base = bb.path(&["CELL_PAIR"]);
    let field = bb.e(crate::body::Expr::TupleField { base, index: 1 });
    let r = bb.borrow(Mutbl::Not, field);
    let root = bb.block(&[], Some(r));
    let c = check_body(&fx, &bb, f_cell, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "f_cell checks clean: {:?}", c.diags);
    assert!(c.promoted.is_empty(), "field of `!Freeze` base must not be promoted: {:?}", c.promoted);

    // Case 4: `&REF_CONST.bytes` -> auto-derefs `&AlignedBytes`, NOT promoted.
    let mut bb = Bb::new();
    let base = bb.path(&["REF_CONST"]);
    let field = bb.e(crate::body::Expr::Field { base, name: crate::ids::Name::of("bytes") });
    let r = bb.borrow(Mutbl::Not, field);
    let root = bb.block(&[], Some(r));
    let c = check_body(&fx, &bb, f_deref, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "f_deref checks clean: {:?}", c.diags);
    assert!(c.promoted.is_empty(), "field through deref must not be promoted: {:?}", c.promoted);
}

/// VALUE-BASED ENUM / STRUCT PROMOTION: matches Rust Reference "Constant promotion" ("these
/// properties are determined based on the value where possible, e.g. `&None` always has the type
/// `&'static Option<_>`, as it contains nothing disallowed").
///
/// Positive (`blaze-manifest/src/targets.rs:272` `&[CrateType::Bin]`):
/// - `&[CrateType::Bin]` and `&CrateType::Bin` where `CrateType` also has `Other(DropStr)` -> PROMOTED.
/// - `&Mixed::Clean(1)` (tuple variant) and `&Mixed::StructClean { n: 1 }` (struct variant) when
///   sibling variants hold `DropStr` or `UnsafeCell<u64>` -> PROMOTED.
/// - `&OptCell::None` when `OptCell::Some(UnsafeCell<u64>)` is `!Freeze` -> PROMOTED.
/// - `&Wrapper { ct: CrateType::Bin }` when `Wrapper` has no explicit `Drop` -> PROMOTED.
///
/// Negative soundness controls:
/// - `&CrateType::Other(mk_drop())` (even when `mk_drop` is `#[rustc_promotable]`) -> NOT promoted.
/// - `&Mixed::StructDirty { s: mk_drop() }` -> NOT promoted.
/// - `&OptCell::Some(mk_uc(1))` -> NOT promoted.
/// - `&DropEnum::Unit` (`impl Drop for DropEnum`) -> NOT promoted.
/// - `&NotFreezeEnum::Unit` (`impl !Freeze for NotFreezeEnum`) -> NOT promoted.
/// - `&UnsafeCell { value: 1 }` (`impl<T> !Freeze for UnsafeCell<T>`) -> NOT promoted.
/// - `&DropWrapper { ct: CrateType::Bin }` (`impl Drop for DropWrapper`) -> NOT promoted.
#[test]
fn value_based_enum_variant_promotion_and_soundness_controls() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, [].into(), &[]);
    fx.lang(LangItem::Sized, sized);
    let freeze = fx.tr("Freeze", 1, [].into(), &[]);
    fx.auto(freeze);
    fx.lang(LangItem::Freeze, freeze);
    let drop_tr = fx.tr("Drop", 1, [].into(), &[]);
    fx.lang(LangItem::Drop, drop_tr);

    let p0 = fx.param(0);
    let u64_ = fx.ty(PNode::Uint(UintTy::U64));
    let uc = fx.strukt("UnsafeCell", 1, &[("value", p0)]);
    let uc_p0 = fx.adt(uc, &[p0]);
    let neg_uc = fx.imp("!Freeze for UnsafeCell<T>", 1, uc_p0, Some((freeze, &[])), &[], [].into());
    fx.set_polarity(neg_uc, ImplPolarity::Negative);
    let uc_u64 = fx.adt(uc, &[u64_]);

    let drop_str = fx.strukt("DropStr", 0, &[("ptr", u64_)]);
    let drop_str_ty = fx.adt(drop_str, &[]);
    fx.imp("impl Drop for DropStr", 0, drop_str_ty, Some((drop_tr, &[])), &[], [].into());

    let mk_drop = fx.func("mk_drop", 0, &[], drop_str_ty, [].into());
    fx.set_attrs(mk_drop, TypeAttrs(TypeAttrs::PROMOTABLE));
    let mk_uc = fx.func("mk_uc", 0, &[u64_], uc_u64, [].into());
    fx.set_attrs(mk_uc, TypeAttrs(TypeAttrs::PROMOTABLE));

    // enum CrateType { Bin, Other(DropStr) }
    let (crate_type, _) = fx.enum_("CrateType", 0, &[("Bin", &[]), ("Other", &[drop_str_ty])]);
    let ct_ty = fx.adt(crate_type, &[]);
    let ct_slice = fx.ty(PNode::Slice(ct_ty));
    let ref_ct_slice = fx.r(Mutbl::Not, ct_slice);
    let ref_ct = fx.r(Mutbl::Not, ct_ty);

    // enum OptCell { None, Some(UnsafeCell<u64>) }
    let (opt_cell, _) = fx.enum_("OptCell", 0, &[("None", &[]), ("Some", &[uc_u64])]);
    let opt_cell_ty = fx.adt(opt_cell, &[]);
    let ref_opt_cell = fx.r(Mutbl::Not, opt_cell_ty);

    // enum Mixed { Clean(u64), Dirty(DropStr), StructClean { n: u64 }, StructDirty { s: DropStr } }
    let (mixed, _) = fx.enum_full(
        "Mixed",
        0,
        &[
            ("Clean", crate::world::CtorKind::Tuple, &[("0", u64_)]),
            ("Dirty", crate::world::CtorKind::Tuple, &[("0", drop_str_ty)]),
            ("StructClean", crate::world::CtorKind::Braces, &[("n", u64_)]),
            ("StructDirty", crate::world::CtorKind::Braces, &[("s", drop_str_ty)]),
        ],
    );
    let mixed_ty = fx.adt(mixed, &[]);
    let ref_mixed = fx.r(Mutbl::Not, mixed_ty);

    // struct Wrapper { ct: CrateType } (no Drop)
    let wrapper = fx.strukt("Wrapper", 0, &[("ct", ct_ty)]);
    let wrapper_ty = fx.adt(wrapper, &[]);
    let ref_wrapper = fx.r(Mutbl::Not, wrapper_ty);

    // struct DropWrapper { ct: CrateType }; impl Drop for DropWrapper
    let drop_wrapper = fx.strukt("DropWrapper", 0, &[("ct", ct_ty)]);
    let drop_wrapper_ty = fx.adt(drop_wrapper, &[]);
    fx.imp("impl Drop for DropWrapper", 0, drop_wrapper_ty, Some((drop_tr, &[])), &[], [].into());
    let ref_drop_wrapper = fx.r(Mutbl::Not, drop_wrapper_ty);

    // enum DropEnum { Unit }; impl Drop for DropEnum
    let (drop_enum, _) = fx.enum_("DropEnum", 0, &[("Unit", &[])]);
    let drop_enum_ty = fx.adt(drop_enum, &[]);
    fx.imp("impl Drop for DropEnum", 0, drop_enum_ty, Some((drop_tr, &[])), &[], [].into());
    let ref_drop_enum = fx.r(Mutbl::Not, drop_enum_ty);

    // enum NotFreezeEnum { Unit }; impl !Freeze for NotFreezeEnum
    let (nf_enum, _) = fx.enum_("NotFreezeEnum", 0, &[("Unit", &[])]);
    let nf_enum_ty = fx.adt(nf_enum, &[]);
    let neg_nf = fx.imp("!Freeze for NotFreezeEnum", 0, nf_enum_ty, Some((freeze, &[])), &[], [].into());
    fx.set_polarity(neg_nf, ImplPolarity::Negative);
    let ref_nf_enum = fx.r(Mutbl::Not, nf_enum_ty);

    let ref_uc = fx.r(Mutbl::Not, uc_u64);

    let f_arr_bin = fx.func("f_arr_bin", 0, &[], ref_ct_slice, [].into());
    let f_bin = fx.func("f_bin", 0, &[], ref_ct, [].into());
    let f_other = fx.func("f_other", 0, &[], ref_ct, [].into());
    let f_opt_none = fx.func("f_opt_none", 0, &[], ref_opt_cell, [].into());
    let f_opt_some = fx.func("f_opt_some", 0, &[], ref_opt_cell, [].into());
    let f_mixed_clean = fx.func("f_mixed_clean", 0, &[], ref_mixed, [].into());
    let f_mixed_sclean = fx.func("f_mixed_sclean", 0, &[], ref_mixed, [].into());
    let f_mixed_sdirty = fx.func("f_mixed_sdirty", 0, &[], ref_mixed, [].into());
    let f_wrapper = fx.func("f_wrapper", 0, &[], ref_wrapper, [].into());
    let f_drop_wrapper = fx.func("f_drop_wrapper", 0, &[], ref_drop_wrapper, [].into());
    let f_drop_enum = fx.func("f_drop_enum", 0, &[], ref_drop_enum, [].into());
    let f_nf_enum = fx.func("f_nf_enum", 0, &[], ref_nf_enum, [].into());
    let f_uc_lit = fx.func("f_uc_lit", 0, &[], ref_uc, [].into());
    fx.finish();

    // Positive 1: `&[CrateType::Bin]` (unsized to `&[CrateType]`) -> PROMOTED.
    {
        let mut bb = Bb::new();
        let bin = bb.path(&["CrateType", "Bin"]);
        let arr = bb.array(&[bin]);
        let r = bb.borrow(Mutbl::Not, arr);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_arr_bin, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[r][..], "`&[CrateType::Bin]` must be promoted");
    }

    // Positive 2: `&CrateType::Bin` -> PROMOTED.
    {
        let mut bb = Bb::new();
        let bin = bb.path(&["CrateType", "Bin"]);
        let r = bb.borrow(Mutbl::Not, bin);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_bin, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[r][..], "`&CrateType::Bin` must be promoted");
    }

    // Positive 3: `&OptCell::None` (sibling variant is `!Freeze`) -> PROMOTED.
    {
        let mut bb = Bb::new();
        let none = bb.path(&["OptCell", "None"]);
        let r = bb.borrow(Mutbl::Not, none);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_opt_none, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[r][..], "`&OptCell::None` must be promoted");
    }

    // Positive 4: `&Mixed::Clean(1)` (tuple variant without Drop) -> PROMOTED.
    {
        let mut bb = Bb::new();
        let ctor = bb.path(&["Mixed", "Clean"]);
        let one = bb.int(None);
        let call = bb.call(ctor, &[one]);
        let r = bb.borrow(Mutbl::Not, call);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_mixed_clean, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[r][..], "`&Mixed::Clean(1)` must be promoted");
    }

    // Positive 5: `&Mixed::StructClean { n: 1 }` -> PROMOTED.
    {
        let mut bb = Bb::new();
        let one = bb.int(None);
        let s = bb.struct_lit(&["Mixed", "StructClean"], &[("n", one)], None);
        let r = bb.borrow(Mutbl::Not, s);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_mixed_sclean, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[r][..], "`&Mixed::StructClean {{ n: 1 }}` must be promoted");
    }

    // Positive 6: `&Wrapper { ct: CrateType::Bin }` -> PROMOTED.
    {
        let mut bb = Bb::new();
        let bin = bb.path(&["CrateType", "Bin"]);
        let s = bb.struct_lit(&["Wrapper"], &[("ct", bin)], None);
        let r = bb.borrow(Mutbl::Not, s);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_wrapper, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[r][..], "`&Wrapper {{ ct: CrateType::Bin }}` must be promoted");
    }

    // Negative 1: `&CrateType::Other(mk_drop())` -> NOT promoted (active variant holds `DropStr`).
    {
        let mut bb = Bb::new();
        let mk = bb.path(&["mk_drop"]);
        let d = bb.call(mk, &[]);
        let ctor = bb.path(&["CrateType", "Other"]);
        let call = bb.call(ctor, &[d]);
        let r = bb.borrow(Mutbl::Not, call);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_other, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "Drop variant `&CrateType::Other(mk_drop())` must NOT be promoted: {:?}", c.promoted);
    }

    // Negative 2: `&Mixed::StructDirty { s: mk_drop() }` -> NOT promoted.
    {
        let mut bb = Bb::new();
        let mk = bb.path(&["mk_drop"]);
        let d = bb.call(mk, &[]);
        let s = bb.struct_lit(&["Mixed", "StructDirty"], &[("s", d)], None);
        let r = bb.borrow(Mutbl::Not, s);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_mixed_sdirty, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "Drop struct variant must NOT be promoted: {:?}", c.promoted);
    }

    // Negative 3: `&OptCell::Some(mk_uc(1))` -> NOT promoted (`!Freeze` argument).
    {
        let mut bb = Bb::new();
        let mk = bb.path(&["mk_uc"]);
        let one = bb.int(None);
        let cell = bb.call(mk, &[one]);
        let ctor = bb.path(&["OptCell", "Some"]);
        let call = bb.call(ctor, &[cell]);
        let r = bb.borrow(Mutbl::Not, call);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_opt_some, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`!Freeze` variant `&OptCell::Some(..)` must NOT be promoted: {:?}", c.promoted);
    }

    // Negative 4: `&DropEnum::Unit` (`impl Drop for DropEnum`) -> NOT promoted.
    {
        let mut bb = Bb::new();
        let u = bb.path(&["DropEnum", "Unit"]);
        let r = bb.borrow(Mutbl::Not, u);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_drop_enum, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "enum with explicit `impl Drop` must NOT be promoted: {:?}", c.promoted);
    }

    // Negative 5: `&NotFreezeEnum::Unit` (`impl !Freeze for NotFreezeEnum`) -> NOT promoted.
    {
        let mut bb = Bb::new();
        let u = bb.path(&["NotFreezeEnum", "Unit"]);
        let r = bb.borrow(Mutbl::Not, u);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_nf_enum, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "enum with explicit `impl !Freeze` must NOT be promoted: {:?}", c.promoted);
    }

    // Negative 6: `&UnsafeCell { value: 1 }` (struct literal of `!Freeze` ADT) -> NOT promoted.
    {
        let mut bb = Bb::new();
        let one = bb.int(None);
        let s = bb.struct_lit(&["UnsafeCell"], &[("value", one)], None);
        let r = bb.borrow(Mutbl::Not, s);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_uc_lit, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "struct literal of `!Freeze` ADT must NOT be promoted: {:?}", c.promoted);
    }

    // Negative 7: `&DropWrapper { ct: CrateType::Bin }` (`impl Drop for DropWrapper`) -> NOT promoted.
    {
        let mut bb = Bb::new();
        let bin = bb.path(&["CrateType", "Bin"]);
        let s = bb.struct_lit(&["DropWrapper"], &[("ct", bin)], None);
        let r = bb.borrow(Mutbl::Not, s);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_drop_wrapper, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "struct with explicit `impl Drop` must NOT be promoted: {:?}", c.promoted);
    }
}

/// Nested shared reference to a `const` inside an array/tuple (`&[(3u8, &PARTS)]`)
/// is promoted to `'static`, while a nested shared
/// reference to a local binding (`&[(3u8, &local)]`) is NOT promoted.
#[test]
fn nested_shared_ref_to_const_is_promoted() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Default::default(), &[]);
    fx.lang(LangItem::Sized, sized);
    let freeze = fx.tr("Freeze", 1, Default::default(), &[]);
    fx.auto(freeze);
    fx.lang(LangItem::Freeze, freeze);
    let u8_ = fx.u8();
    let arr3 = fx.array(u8_, 3);
    fx.konst("PARTS", arr3);
    let ref_arr = fx.r(Mutbl::Not, arr3);
    let pair = fx.tuple(&[u8_, ref_arr]);
    let arr1 = fx.array(pair, 1);
    let ref_arr1 = fx.r(Mutbl::Not, arr1);
    let f_ok = fx.func("f_ok", 0, &[], ref_arr1, Default::default());
    let f_local = fx.func("f_local", 0, &[arr3], ref_arr1, Default::default());
    fx.finish();

    // Positive: `&[(3u8, &PARTS)]` -> both inner `&PARTS` and outer `&[..]` are promoted.
    {
        let mut bb = Bb::new();
        let three = bb.int(None);
        let parts = bb.path(&["PARTS"]);
        let r_parts = bb.borrow(Mutbl::Not, parts);
        let tup = bb.tuple(&[three, r_parts]);
        let arr = bb.array(&[tup]);
        let outer = bb.borrow(Mutbl::Not, arr);
        let root = bb.block(&[], Some(outer));
        let c = check_body(&fx, &bb, f_ok, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.scan_for(&outer).is_some(), "outer `&[(3, &PARTS)]` must be promoted: {:?}", c.promoted);
        assert!(c.promoted.scan_for(&r_parts).is_some(), "inner `&PARTS` must be promoted: {:?}", c.promoted);
    }

    // Negative: `&[(3u8, &local)]` -> NOT promoted.
    {
        let mut bb = Bb::new();
        let local = bb.param("local");
        let three = bb.int(None);
        let l = bb.local(local);
        let r_local = bb.borrow(Mutbl::Not, l);
        let tup = bb.tuple(&[three, r_local]);
        let arr = bb.array(&[tup]);
        let outer = bb.borrow(Mutbl::Not, arr);
        let root = bb.block(&[], Some(outer));
        let c = check_body(&fx, &bb, f_local, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`&[(3, &local)]` must NOT be promoted: {:?}", c.promoted);
    }
}

/// Constant promotion for shared index bases (`&[3u8][0]`) and non-capturing closures (`&|x| x`):
/// - `&[3u8][0]` promotes the `Expr::Index` base; `&mut [3u8][0]` and `&[local][0]` do NOT.
/// - `&|x: u8| x` (0 captures) promotes the `Expr::Ref`; `&|| local` (captures `local`) does NOT.
#[test]
fn shared_index_base_and_non_capturing_closure_are_promoted() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Default::default(), &[]);
    fx.lang(LangItem::Sized, sized);
    let copy = fx.tr("Copy", 1, Default::default(), &[]);
    fx.lang(LangItem::Copy, copy);
    let freeze = fx.tr("Freeze", 1, Default::default(), &[]);
    fx.auto(freeze);
    fx.lang(LangItem::Freeze, freeze);
    let u8_ = fx.u8();
    let usize_ = fx.usize();
    let r_u8 = fx.r(Mutbl::Not, u8_);
    let rm_u8 = fx.r(Mutbl::Mut, u8_);
    let unit = fx.unit();
    let f_idx_ok = fx.func("f_idx_ok", 0, &[usize_], r_u8, Default::default());
    let f_idx_mut = fx.func("f_idx_mut", 0, &[usize_], rm_u8, Default::default());
    let f_idx_local = fx.func("f_idx_local", 0, &[u8_, usize_], r_u8, Default::default());
    let f_cl_ok = fx.func("f_cl_ok", 0, &[], unit, Default::default());
    let f_cl_cap = fx.func("f_cl_cap", 0, &[u8_], unit, Default::default());
    fx.finish();

    // Positive 1: `&[3u8][i]` promotes the `Expr::Index` (even with runtime index `i`).
    {
        let mut bb = Bb::new();
        let pi = bb.param("i");
        let three = bb.int(None);
        let arr = bb.array(&[three]);
        let li = bb.local(pi);
        let idx = bb.e(crate::body::Expr::Index { base: arr, index: li });
        let r = bb.borrow(Mutbl::Not, idx);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_idx_ok, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[idx][..], "`&[3u8][i]` must promote the index base: {:?}", c.promoted);
    }

    // Negative 1: `&mut [3u8][i]` must NOT promote.
    {
        let mut bb = Bb::new();
        let pi = bb.param("i");
        let three = bb.int(None);
        let arr = bb.array(&[three]);
        let li = bb.local(pi);
        let idx = bb.e(crate::body::Expr::Index { base: arr, index: li });
        let r = bb.borrow(Mutbl::Mut, idx);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_idx_mut, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`&mut [3u8][i]` must NOT be promoted: {:?}", c.promoted);
    }

    // Negative 2: `&[local][i]` must NOT promote.
    {
        let mut bb = Bb::new();
        let pl = bb.param("local");
        let pi = bb.param("i");
        let ll = bb.local(pl);
        let arr = bb.array(&[ll]);
        let li = bb.local(pi);
        let idx = bb.e(crate::body::Expr::Index { base: arr, index: li });
        let r = bb.borrow(Mutbl::Not, idx);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_idx_local, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`&[local][i]` must NOT be promoted: {:?}", c.promoted);
    }

    // Positive 2: `&|| 1u8` (non-capturing closure) promotes the borrow.
    {
        let mut bb = Bb::new();
        let one = bb.int(None);
        let cl = bb.closure(&[], one);
        let r = bb.borrow(Mutbl::Not, cl);
        let st = bb.semi(r);
        let root = bb.block(&[st], None);
        let c = check_body(&fx, &bb, f_cl_ok, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[r][..], "`&|| 1u8` must be promoted: {:?}", c.promoted);
    }

    // Negative 3: `&|| local` (capturing closure) must NOT promote.
    {
        let mut bb = Bb::new();
        let pl = bb.param("local");
        let ll = bb.local(pl);
        let cl = bb.closure(&[], ll);
        let r = bb.borrow(Mutbl::Not, cl);
        let st = bb.semi(r);
        let root = bb.block(&[st], None);
        let c = check_body(&fx, &bb, f_cl_cap, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`&|| local` must NOT be promoted: {:?}", c.promoted);
    }
}

/// Mutable empty-array promotion (`&mut []`, `[].iter_mut()`, `&mut [0u8; 0]`):
/// - `&mut []`, `[].as_mut_slice()`, and `&mut [0u8; 0]` are promoted to `'static`.
/// - Non-empty mutable arrays (`&mut [1u8]`, `[1u8].as_mut_slice()`), side-effecting repeats
///   (`[side_effect(); 0]`), and local repeats (`[local; 0]`) are NOT promoted.
#[test]
fn mut_empty_array_is_promoted_and_non_empty_or_side_effect_is_not() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Default::default(), &[]);
    fx.lang(LangItem::Sized, sized);
    let copy = fx.tr("Copy", 1, Default::default(), &[]);
    fx.lang(LangItem::Copy, copy);
    let freeze = fx.tr("Freeze", 1, Default::default(), &[]);
    fx.auto(freeze);
    fx.lang(LangItem::Freeze, freeze);
    let u8_ = fx.u8();
    let slice_u8 = fx.ty(PNode::Slice(u8_));
    let mut_slice_u8 = fx.r(Mutbl::Mut, slice_u8);
    let arr0_u8 = fx.array(u8_, 0);
    let mut_arr0_u8 = fx.r(Mutbl::Mut, arr0_u8);
    let arr1_u8 = fx.array(u8_, 1);
    let mut_arr1_u8 = fx.r(Mutbl::Mut, arr1_u8);
    let slice_imp = fx.imp("impl [u8]", 0, slice_u8, None, &[], Default::default());
    fx.impl_fn(slice_imp, "as_mut_slice", true, &[mut_slice_u8], mut_slice_u8);
    fx.func("side_effect", 0, &[], u8_, Default::default());

    let f_ref_empty = fx.func("f_ref_empty", 0, &[], mut_arr0_u8, Default::default());
    let f_autoref_empty = fx.func("f_autoref_empty", 0, &[], mut_slice_u8, Default::default());
    let f_ref_repeat_zero = fx.func("f_ref_repeat_zero", 0, &[], mut_arr0_u8, Default::default());
    let f_ref_nonempty = fx.func("f_ref_nonempty", 0, &[], mut_arr1_u8, Default::default());
    let f_autoref_nonempty = fx.func("f_autoref_nonempty", 0, &[], mut_slice_u8, Default::default());
    let f_repeat_side_effect = fx.func("f_repeat_side_effect", 0, &[], mut_arr0_u8, Default::default());
    let f_repeat_local = fx.func("f_repeat_local", 0, &[u8_], mut_arr0_u8, Default::default());
    fx.finish();

    // Positive 1: `&mut []` promotes the `Expr::Ref`.
    {
        let mut bb = Bb::new();
        let arr = bb.array(&[]);
        let r = bb.borrow(Mutbl::Mut, arr);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_ref_empty, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[r][..], "`&mut []` must be promoted: {:?}", c.promoted);
    }

    // Positive 2: `[].as_mut_slice()` promotes the empty array receiver.
    {
        let mut bb = Bb::new();
        let arr = bb.array(&[]);
        let call = bb.method(arr, "as_mut_slice", &[]);
        let root = bb.block(&[], Some(call));
        let c = check_body(&fx, &bb, f_autoref_empty, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[arr][..], "`[].as_mut_slice()` must promote receiver: {:?}", c.promoted);
    }

    // Positive 3: `&mut [0u8; 0]` promotes when element is promotable.
    {
        let mut bb = Bb::new();
        let zero = bb.int(None);
        let bb_usize = bb.ty(PNode::Uint(UintTy::Usize));
        let len0 = bb.ty(PNode::ConstValue { ty: bb_usize, bits: 0 });
        let rep = bb.e(crate::body::Expr::Repeat { elem: zero, len: len0, count: None });
        let r = bb.borrow(Mutbl::Mut, rep);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_ref_repeat_zero, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[r][..], "`&mut [0u8; 0]` must be promoted: {:?}", c.promoted);
    }

    // Negative 1: `&mut [1u8]` must NOT promote.
    {
        let mut bb = Bb::new();
        let one = bb.int(None);
        let arr = bb.array(&[one]);
        let r = bb.borrow(Mutbl::Mut, arr);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_ref_nonempty, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`&mut [1u8]` must NOT be promoted: {:?}", c.promoted);
    }

    // Negative 2: `[1u8].as_mut_slice()` must NOT promote.
    {
        let mut bb = Bb::new();
        let one = bb.int(None);
        let arr = bb.array(&[one]);
        let call = bb.method(arr, "as_mut_slice", &[]);
        let root = bb.block(&[], Some(call));
        let c = check_body(&fx, &bb, f_autoref_nonempty, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`[1u8].as_mut_slice()` must NOT be promoted: {:?}", c.promoted);
    }

    // Negative 3: `&mut [side_effect(); 0]` must NOT promote.
    {
        let mut bb = Bb::new();
        let callee = bb.path(&["side_effect"]);
        let call = bb.call(callee, &[]);
        let bb_usize = bb.ty(PNode::Uint(UintTy::Usize));
        let len0 = bb.ty(PNode::ConstValue { ty: bb_usize, bits: 0 });
        let rep = bb.e(crate::body::Expr::Repeat { elem: call, len: len0, count: None });
        let r = bb.borrow(Mutbl::Mut, rep);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_repeat_side_effect, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`&mut [side_effect(); 0]` must NOT be promoted: {:?}", c.promoted);
    }

    // Negative 4: `&mut [local; 0]` must NOT promote.
    {
        let mut bb = Bb::new();
        let pl = bb.param("local");
        let ll = bb.local(pl);
        let bb_usize = bb.ty(PNode::Uint(UintTy::Usize));
        let len0 = bb.ty(PNode::ConstValue { ty: bb_usize, bits: 0 });
        let rep = bb.e(crate::body::Expr::Repeat { elem: ll, len: len0, count: None });
        let r = bb.borrow(Mutbl::Mut, rep);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_repeat_local, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`&mut [local; 0]` must NOT be promoted: {:?}", c.promoted);
    }
}

/// Shared overloaded `Deref` promotion (`&*TEST_DATA` and `TEST_DATA.len()`):
/// - `const TEST_DATA: AlignedData<[u8; 4]>` (`Freeze`, no drop) with `&*TEST_DATA` or auto-deref
///   promotes the `TEST_DATA` receiver (`AdjustKind::Deref { overloaded: Some(Not) }`).
/// - `!Freeze` (`UnsafeCell`), `Drop`, `DerefMut` (`&mut *TEST_DATA`), and local values are NOT promoted.
#[test]
fn overloaded_deref_on_freeze_const_is_promoted() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Default::default(), &[]);
    fx.lang(LangItem::Sized, sized);
    let copy = fx.tr("Copy", 1, Default::default(), &[]);
    fx.lang(LangItem::Copy, copy);
    let freeze = fx.tr("Freeze", 1, Default::default(), &[]);
    fx.auto(freeze);
    fx.lang(LangItem::Freeze, freeze);
    let drop_tr = fx.tr("Drop", 1, Default::default(), &[]);
    fx.lang(LangItem::Drop, drop_tr);
    let deref = fx.tr("Deref", 1, Default::default(), &["Target"]);
    fx.lang(LangItem::Deref, deref);
    let p0 = fx.param(0);
    let deref_sup = fx.bound(deref, &[p0]);
    let deref_mut = fx.tr("DerefMut", 1, [deref_sup].into(), &[]);
    fx.lang(LangItem::DerefMut, deref_mut);

    let u8_ = fx.u8();
    let arr4 = fx.array(u8_, 4);
    let r_arr4 = fx.r(Mutbl::Not, arr4);
    let rm_arr4 = fx.r(Mutbl::Mut, arr4);
    let slice_u8 = fx.ty(PNode::Slice(u8_));
    let r_slice_u8 = fx.r(Mutbl::Not, slice_u8);
    let slice_imp = fx.imp("impl [u8]", 0, slice_u8, None, &[], Default::default());
    fx.impl_fn(slice_imp, "as_slice", true, &[r_slice_u8], r_slice_u8);

    let aligned_k = fx.tuple_strukt("AlignedData", 1, &[p0]);
    let aligned_p0 = fx.adt(aligned_k, &[p0]);
    fx.imp("impl<T> Deref for AlignedData<T>", 1, aligned_p0, Some((deref, &[])), &[("Target", p0)], Default::default());
    fx.imp("impl<T> DerefMut for AlignedData<T>", 1, aligned_p0, Some((deref_mut, &[])), &[], Default::default());
    let aligned_arr4 = fx.adt(aligned_k, &[arr4]);
    fx.konst("TEST_DATA", aligned_arr4);

    let uc = fx.strukt("UnsafeCell", 1, &[("value", p0)]);
    let uc_p0 = fx.adt(uc, &[p0]);
    let neg = fx.imp("!Freeze for UnsafeCell<T>", 1, uc_p0, Some((freeze, &[])), &[], Default::default());
    fx.set_polarity(neg, ImplPolarity::Negative);
    let uc_u8 = fx.adt(uc, &[u8_]);
    let aligned_cell = fx.adt(aligned_k, &[uc_u8]);
    let r_uc_u8 = fx.r(Mutbl::Not, uc_u8);
    fx.konst("CELL_DATA", aligned_cell);

    let drop_wrap_k = fx.tuple_strukt("DropWrap", 0, &[arr4]);
    let drop_wrap = fx.adt(drop_wrap_k, &[]);
    fx.imp("impl Drop for DropWrap", 0, drop_wrap, Some((drop_tr, &[])), &[], Default::default());
    fx.imp("impl Deref for DropWrap", 0, drop_wrap, Some((deref, &[])), &[("Target", arr4)], Default::default());
    fx.konst("DROP_DATA", drop_wrap);

    let f_explicit = fx.func("f_explicit", 0, &[], r_arr4, Default::default());
    let f_autoderef = fx.func("f_autoderef", 0, &[], r_slice_u8, Default::default());
    let f_cell = fx.func("f_cell", 0, &[], r_uc_u8, Default::default());
    let f_drop = fx.func("f_drop", 0, &[], r_arr4, Default::default());
    let f_mut = fx.func("f_mut", 0, &[], rm_arr4, Default::default());
    let f_local = fx.func("f_local", 0, &[aligned_arr4], r_arr4, Default::default());
    fx.finish();

    // Positive 1: `&*TEST_DATA` promotes `TEST_DATA`.
    {
        let mut bb = Bb::new();
        let td = bb.path(&["TEST_DATA"]);
        let star = bb.e(crate::body::Expr::Unary { op: crate::body::UnOp::Deref, operand: td });
        let r = bb.borrow(Mutbl::Not, star);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_explicit, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[td][..], "`&*TEST_DATA` must promote `TEST_DATA`: {:?}", c.promoted);
    }

    // Positive 2: `TEST_DATA.as_slice()` (auto-deref) promotes `TEST_DATA`.
    {
        let mut bb = Bb::new();
        let td = bb.path(&["TEST_DATA"]);
        let call = bb.method(td, "as_slice", &[]);
        let root = bb.block(&[], Some(call));
        let c = check_body(&fx, &bb, f_autoderef, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[td][..], "`TEST_DATA.as_slice()` must promote `TEST_DATA`: {:?}", c.promoted);
    }

    // Negative 1: `&*CELL_DATA` (`!Freeze`) must NOT promote.
    {
        let mut bb = Bb::new();
        let cd = bb.path(&["CELL_DATA"]);
        let star = bb.e(crate::body::Expr::Unary { op: crate::body::UnOp::Deref, operand: cd });
        let r = bb.borrow(Mutbl::Not, star);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_cell, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`&*CELL_DATA` (`!Freeze`) must NOT be promoted: {:?}", c.promoted);
    }

    // Negative 2: `&*DROP_DATA` (`impl Drop`) must NOT promote.
    {
        let mut bb = Bb::new();
        let dd = bb.path(&["DROP_DATA"]);
        let star = bb.e(crate::body::Expr::Unary { op: crate::body::UnOp::Deref, operand: dd });
        let r = bb.borrow(Mutbl::Not, star);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_drop, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`&*DROP_DATA` (`Drop`) must NOT be promoted: {:?}", c.promoted);
    }

    // Negative 3: `&mut *TEST_DATA` (`DerefMut`) must NOT promote.
    {
        let mut bb = Bb::new();
        let td = bb.path(&["TEST_DATA"]);
        let star = bb.e(crate::body::Expr::Unary { op: crate::body::UnOp::Deref, operand: td });
        let r = bb.borrow(Mutbl::Mut, star);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_mut, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`&mut *TEST_DATA` (`DerefMut`) must NOT be promoted: {:?}", c.promoted);
    }

    // Negative 4: `&*local` must NOT promote.
    {
        let mut bb = Bb::new();
        let pl = bb.param("local");
        let ll = bb.local(pl);
        let star = bb.e(crate::body::Expr::Unary { op: crate::body::UnOp::Deref, operand: ll });
        let r = bb.borrow(Mutbl::Not, star);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_local, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`&*local` must NOT be promoted: {:?}", c.promoted);
    }
}

/// Memoization & `O(1)` `expr_def` regression: repeated shared DAG types in a promotion-heavy body
/// (both `Freeze` and `!Freeze` / `Drop` nested structs reused across many borrows) produce the
/// exact right promotion decisions.
#[test]
fn memoized_freeze_without_drop_handles_shared_dag_and_many_consts() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, [].into(), &[]);
    fx.lang(LangItem::Sized, sized);
    let freeze = fx.tr("Freeze", 1, [].into(), &[]);
    fx.auto(freeze);
    fx.lang(LangItem::Freeze, freeze);
    let drop_tr = fx.tr("Drop", 1, [].into(), &[]);
    fx.lang(LangItem::Drop, drop_tr);

    let u64_ = fx.ty(PNode::Uint(UintTy::U64));
    let p0 = fx.param(0);
    let uc = fx.strukt("UnsafeCell", 1, &[("value", p0)]);
    let uc_p0 = fx.adt(uc, &[p0]);
    let neg_uc = fx.imp("!Freeze for UnsafeCell<T>", 1, uc_p0, Some((freeze, &[])), &[], [].into());
    fx.set_polarity(neg_uc, ImplPolarity::Negative);
    let uc_u64 = fx.adt(uc, &[u64_]);

    // Deep shared diamond DAG of `Freeze` structs: L0 -> L1 (2x L0) -> L2 (2x L1) -> L3 (2x L2).
    let l0 = fx.strukt("L0", 0, &[("a", u64_), ("b", u64_)]);
    let l0_ty = fx.adt(l0, &[]);
    let l1 = fx.strukt("L1", 0, &[("x", l0_ty), ("y", l0_ty)]);
    let l1_ty = fx.adt(l1, &[]);
    let l2 = fx.strukt("L2", 0, &[("x", l1_ty), ("y", l1_ty)]);
    let l2_ty = fx.adt(l2, &[]);
    let l3 = fx.strukt("L3", 0, &[("x", l2_ty), ("y", l2_ty)]);
    let l3_ty = fx.adt(l3, &[]);
    fx.konst("CLEAN_DAG", l3_ty);

    // Dirty DAG sharing `L2` on one branch and `UnsafeCell<u64>` on the other.
    let dirty = fx.strukt("DirtyDag", 0, &[("clean", l2_ty), ("cell", uc_u64)]);
    let dirty_ty = fx.adt(dirty, &[]);
    fx.konst("DIRTY_DAG", dirty_ty);

    let unit = fx.unit();
    let f = fx.func("f", 0, &[], unit, [].into());
    fx.finish();

    let mut bb = Bb::new();
    let pairs = core::array::from_fn::<_, 32, _>(|_| {
        let c = bb.path(&["CLEAN_DAG"]);
        let r = bb.borrow(Mutbl::Not, c);
        let s1 = bb.semi(r);
        let d = bb.path(&["DIRTY_DAG"]);
        let rd = bb.borrow(Mutbl::Not, d);
        let s2 = bb.semi(rd);
        (r, [s1, s2])
    });
    let mut expected_promoted = pairs.map(|(r, _)| r);
    let stmts: [_; 64] = core::array::from_fn(|i| pairs[i / 2].1[i % 2]);
    let root = bb.block(&stmts, None);
    let c = check_body(&fx, &bb, f, root, Plant::None, InferPlant::None);
    assert!(c.diags.is_empty(), "{:?}", c.diags);
    expected_promoted.sort_unstable_by_key(|e| e.0);
    assert_eq!(
        &c.promoted[..],
        &expected_promoted[..],
        "all 32 CLEAN_DAG borrows promoted, all 32 DIRTY_DAG borrows rejected"
    );
}

/// Inline `const { .. }` blocks (RFC 2920) and `offset_of!(..)` promote just like `const` items:
/// - `&const { ScanOps::new(..) }` (a `Freeze` no-drop struct, even when `new` is NOT
///   `#[rustc_promotable]`, as in `memchr_n`'s `scan_ops` / issue #2986) is promoted;
/// - `(const { ScanOps::new(..) }).use_ref()` promotes its shared-autoref receiver;
/// - `&(const { 1u64 }, const { 2u64 })` is promoted;
/// - `&const { &1u64 }` promotes ONLY the outer borrow (inner borrows stay consteval's);
/// - `&mut const { [0u8; 0] }` promotes the empty-array mutable borrow;
/// - `&offset_of!(ScanOps, f1)` is promoted;
/// - `&const { Cell { .. } }` (`!Freeze`), `&const { HasDrop { .. } }` (`Drop`), and
///   `&const { .. }` of an unconstrained generic type parameter `T` are NOT promoted.
#[test]
fn inline_const_block_and_offset_of_promotion() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, [].into(), &[]);
    fx.lang(LangItem::Sized, sized);
    let freeze = fx.tr("Freeze", 1, [].into(), &[]);
    fx.auto(freeze);
    fx.lang(LangItem::Freeze, freeze);
    let drop_tr = fx.tr("Drop", 1, [].into(), &[]);
    fx.lang(LangItem::Drop, drop_tr);

    let u8_ = fx.ty(PNode::Uint(UintTy::U8));
    let u64_ = fx.ty(PNode::Uint(UintTy::U64));
    let usize_ = fx.ty(PNode::Uint(UintTy::Usize));
    let unit = fx.unit();
    let p0 = fx.param(0);

    let uc = fx.strukt("UnsafeCell", 1, &[("value", p0)]);
    let uc_p0 = fx.adt(uc, &[p0]);
    let neg_uc = fx.imp("!Freeze for UnsafeCell<T>", 1, uc_p0, Some((freeze, &[])), &[], [].into());
    fx.set_polarity(neg_uc, ImplPolarity::Negative);
    let uc_u64 = fx.adt(uc, &[u64_]);
    let cell = fx.strukt("Cell", 0, &[("value", uc_u64)]);
    let cell_ty = fx.adt(cell, &[]);

    let has_drop = fx.strukt("HasDrop", 0, &[("x", u64_)]);
    let has_drop_ty = fx.adt(has_drop, &[]);
    fx.imp("Drop for HasDrop", 0, has_drop_ty, Some((drop_tr, &[])), &[], [].into());

    let scan_ops = fx.strukt("ScanOps", 0, &[("f1", u64_), ("f2", u64_)]);
    let scan_ops_ty = fx.adt(scan_ops, &[]);
    // Deliberately NOT `#[rustc_promotable]`: promotion comes from `const { .. }`.
    let make_ops = fx.func("make_ops", 0, &[u64_, u64_], scan_ops_ty, [].into());
    let _ = make_ops;
    let ops_imp = fx.imp("impl ScanOps", 0, scan_ops_ty, None, &[], [].into());
    let ref_ops = fx.r(Mutbl::Not, scan_ops_ty);
    fx.impl_fn(ops_imp, "use_ref", true, &[ref_ops], unit);
    let make_cell = fx.func("make_cell", 0, &[], cell_ty, [].into());
    let _ = make_cell;
    let make_drop = fx.func("make_drop", 0, &[], has_drop_ty, [].into());
    let _ = make_drop;
    let make_param = fx.func("make_param", 1, &[], p0, [].into());
    let _ = make_param;

    let ref_u64 = fx.r(Mutbl::Not, u64_);
    let ref_ref_u64 = fx.r(Mutbl::Not, ref_u64);
    let pair_ty = fx.tuple(&[u64_, u64_]);
    let ref_pair = fx.r(Mutbl::Not, pair_ty);
    let zero = fx.ty(PNode::ConstValue { ty: usize_, bits: 0 });
    let empty_arr = fx.ty(PNode::Array(u8_, zero));
    let mut_ref_empty = fx.r(Mutbl::Mut, empty_arr);
    let ref_usize = fx.r(Mutbl::Not, usize_);

    let f_ops = fx.func("f_ops", 0, &[], ref_ops, [].into());
    let f_autoref = fx.func("f_autoref", 0, &[], unit, [].into());
    let f_pair = fx.func("f_pair", 0, &[], ref_pair, [].into());
    let f_nested_ref = fx.func("f_nested_ref", 0, &[], ref_ref_u64, [].into());
    let f_mut_empty = fx.func("f_mut_empty", 0, &[], mut_ref_empty, [].into());
    let f_offset = fx.func("f_offset", 0, &[], ref_usize, [].into());
    let f_cell = fx.func("f_cell", 0, &[], unit, [].into());
    let f_drop = fx.func("f_drop", 0, &[], unit, [].into());
    let f_param = fx.func("f_param", 1, &[], unit, [].into());
    fx.finish();

    // 1. `&const { make_ops(1, 2) }` -> promoted.
    {
        let mut bb = Bb::new();
        let p = bb.path(&["make_ops"]);
        let a = bb.int(Some(crate::body::IntSuffix::Uint(UintTy::U64)));
        let b = bb.int(Some(crate::body::IntSuffix::Uint(UintTy::U64)));
        let call = bb.call(p, &[a, b]);
        let cb = bb.e_const_block(&[], Some(call));
        let r = bb.borrow(Mutbl::Not, cb);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_ops, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[r][..], "`&const {{ make_ops(1, 2) }}` must be promoted");
    }

    // 2. `(const { make_ops(1, 2) }).use_ref()` -> shared autoref on const block promoted.
    {
        let mut bb = Bb::new();
        let p = bb.path(&["make_ops"]);
        let a = bb.int(Some(crate::body::IntSuffix::Uint(UintTy::U64)));
        let b = bb.int(Some(crate::body::IntSuffix::Uint(UintTy::U64)));
        let call = bb.call(p, &[a, b]);
        let cb = bb.e_const_block(&[], Some(call));
        let m = bb.method(cb, "use_ref", &[]);
        let root = bb.block(&[], Some(m));
        let c = check_body(&fx, &bb, f_autoref, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[cb][..], "`(const {{ make_ops(1, 2) }}).use_ref()` must promote its const-block receiver");
    }

    // 3. `&(const { 1u64 }, const { 2u64 })` -> promoted.
    {
        let mut bb = Bb::new();
        let i1 = bb.int(Some(crate::body::IntSuffix::Uint(UintTy::U64)));
        let c1 = bb.e_const_block(&[], Some(i1));
        let i2 = bb.int(Some(crate::body::IntSuffix::Uint(UintTy::U64)));
        let c2 = bb.e_const_block(&[], Some(i2));
        let tup = bb.tuple(&[c1, c2]);
        let r = bb.borrow(Mutbl::Not, tup);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_pair, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[r][..], "`&(const {{ 1u64 }}, const {{ 2u64 }})` must be promoted");
    }

    // 4. `&const { &1u64 }` -> ONLY outer borrow promoted; inner `&1u64` stays consteval's.
    {
        let mut bb = Bb::new();
        let i = bb.int(Some(crate::body::IntSuffix::Uint(UintTy::U64)));
        let inner = bb.borrow(Mutbl::Not, i);
        let cb = bb.e_const_block(&[], Some(inner));
        let outer = bb.borrow(Mutbl::Not, cb);
        let root = bb.block(&[], Some(outer));
        let c = check_body(&fx, &bb, f_nested_ref, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[outer][..], "only outer `&const {{ &1u64 }}` is promoted, not inner borrow");
    }

    // 5. `&mut const { [0u8; 0] }` -> promoted empty array.
    {
        let mut bb = Bb::new();
        let arr = bb.array(&[]);
        let cb = bb.e_const_block(&[], Some(arr));
        let r = bb.borrow(Mutbl::Mut, cb);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_mut_empty, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[r][..], "`&mut const {{ [] }}` must be promoted");
    }

    // 6. `&offset_of!(ScanOps, f1)` -> promoted.
    {
        let mut bb = Bb::new();
        let t = bb.ty(PNode::Adt(scan_ops, crate::ids::List::EMPTY));
        let off = bb.offset_of(t, &["f1"]);
        let r = bb.borrow(Mutbl::Not, off);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_offset, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[r][..], "`&offset_of!(ScanOps, f1)` must be promoted");
    }

    // Negative 1: `&const { make_cell() }` (`!Freeze`) must NOT promote.
    {
        let mut bb = Bb::new();
        let p = bb.path(&["make_cell"]);
        let call = bb.call(p, &[]);
        let cb = bb.e_const_block(&[], Some(call));
        let r = bb.borrow(Mutbl::Not, cb);
        let s = bb.semi(r);
        let root = bb.block(&[s], None);
        let c = check_body(&fx, &bb, f_cell, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`&const {{ make_cell() }}` (`!Freeze`) must NOT promote: {:?}", c.promoted);
    }

    // Negative 2: `&const { make_drop() }` (`Drop`) must NOT promote.
    {
        let mut bb = Bb::new();
        let p = bb.path(&["make_drop"]);
        let call = bb.call(p, &[]);
        let cb = bb.e_const_block(&[], Some(call));
        let r = bb.borrow(Mutbl::Not, cb);
        let s = bb.semi(r);
        let root = bb.block(&[s], None);
        let c = check_body(&fx, &bb, f_drop, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`&const {{ make_drop() }}` (`Drop`) must NOT promote: {:?}", c.promoted);
    }

    // Negative 3: `&const { make_param::<T>() }` (generic `T` not known `Freeze + !Drop`) must NOT promote.
    {
        let mut bb = Bb::new();
        let bp0 = bb.ty(PNode::Param(0));
        let p = bb.path_args("make_param", &[bp0]);
        let call = bb.call(p, &[]);
        let cb = bb.e_const_block(&[], Some(call));
        let r = bb.borrow(Mutbl::Not, cb);
        let s = bb.semi(r);
        let root = bb.block(&[s], None);
        let c = check_body(&fx, &bb, f_param, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`&const {{ make_param::<T>() }}` must NOT promote: {:?}", c.promoted);
    }
}

/// Mutable empty-slice indexing promotion (`regex-automata` `src/dfa/sparse.rs:1746` `(&mut [][..], state)`):
/// - Positive: `&mut [][..]`, `&mut [0u8; 0][..]`, and `[][..].as_mut_slice()` promote the `Expr::Index`.
/// - Negative: `&mut [1u8][..]`, `&mut [local; 0][..]`, and `&mut [side_effect(); 0][..]` MUST NOT promote.
#[test]
fn mut_empty_slice_index_is_promoted_and_non_empty_is_not() {
    let mut fx = Fx::new();
    let sized = fx.tr("Sized", 1, Default::default(), &[]);
    fx.lang(LangItem::Sized, sized);
    let copy = fx.tr("Copy", 1, Default::default(), &[]);
    fx.lang(LangItem::Copy, copy);
    let freeze = fx.tr("Freeze", 1, Default::default(), &[]);
    fx.auto(freeze);
    fx.lang(LangItem::Freeze, freeze);
    let range_full_adt = fx.strukt("RangeFull", 0, &[]);
    let range_full = fx.adt(range_full_adt, &[]);
    fx.lang(LangItem::RangeFull, range_full_adt);
    let index_tr = fx.tr("Index", 2, Default::default(), &["Output"]);
    fx.lang(LangItem::Index, index_tr);
    let p0 = fx.param(0);
    let p1 = fx.param(1);
    let index_sup = fx.bound(index_tr, &[p0, p1]);
    let index_mut = fx.tr("IndexMut", 2, [index_sup].into(), &[]);
    fx.lang(LangItem::IndexMut, index_mut);
    let u8_ = fx.u8();
    let slice_u8 = fx.ty(PNode::Slice(u8_));
    let mut_slice_u8 = fx.r(Mutbl::Mut, slice_u8);
    fx.imp("impl Index<RangeFull> for [u8]", 0, slice_u8, Some((index_tr, &[range_full])), &[("Output", slice_u8)], Default::default());
    fx.imp("impl IndexMut<RangeFull> for [u8]", 0, slice_u8, Some((index_mut, &[range_full])), &[], Default::default());
    let slice_imp = fx.imp("impl [u8]", 0, slice_u8, None, &[], Default::default());
    fx.impl_fn(slice_imp, "as_mut_slice", true, &[mut_slice_u8], mut_slice_u8);
    fx.func("side_effect", 0, &[], u8_, Default::default());

    let f_ok = fx.func("f_ok", 0, &[], mut_slice_u8, Default::default());
    let f_local = fx.func("f_local", 0, &[u8_], mut_slice_u8, Default::default());
    fx.finish();

    // Positive 1: `&mut [][..]` promotes `Expr::Index`.
    {
        let mut bb = Bb::new();
        let arr = bb.array(&[]);
        let rf = bb.struct_lit(&["RangeFull"], &[], None);
        let idx = bb.index(arr, rf);
        let r = bb.borrow(Mutbl::Mut, idx);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_ok, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[idx][..], "`&mut [][..]` must promote `Expr::Index`: {:?}", c.promoted);
        assert!(c.index_is_mut(idx), "`&mut [][..]` must select `IndexMut`");
    }

    // Positive 2: `&mut [0u8; 0][..]` promotes `Expr::Index`.
    {
        let mut bb = Bb::new();
        let zero = bb.int(None);
        let rep = bb.repeat(zero, 0);
        let rf = bb.struct_lit(&["RangeFull"], &[], None);
        let idx = bb.index(rep, rf);
        let r = bb.borrow(Mutbl::Mut, idx);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_ok, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[idx][..], "`&mut [0u8; 0][..]` must promote `Expr::Index`: {:?}", c.promoted);
    }

    // Positive 3: `[][..].as_mut_slice()` promotes `Expr::Index` via mutable autoref.
    {
        let mut bb = Bb::new();
        let arr = bb.array(&[]);
        let rf = bb.struct_lit(&["RangeFull"], &[], None);
        let idx = bb.index(arr, rf);
        let call = bb.method(idx, "as_mut_slice", &[]);
        let root = bb.block(&[], Some(call));
        let c = check_body(&fx, &bb, f_ok, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert_eq!(&c.promoted[..], &[idx][..], "`[][..].as_mut_slice()` must promote `Expr::Index`: {:?}", c.promoted);
    }

    // Negative 1: `&mut [1u8][..]` MUST NOT promote.
    {
        let mut bb = Bb::new();
        let one = bb.int(None);
        let arr = bb.array(&[one]);
        let rf = bb.struct_lit(&["RangeFull"], &[], None);
        let idx = bb.index(arr, rf);
        let r = bb.borrow(Mutbl::Mut, idx);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_ok, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`&mut [1u8][..]` must NOT be promoted: {:?}", c.promoted);
    }

    // Negative 2: `&mut [local; 0][..]` MUST NOT promote.
    {
        let mut bb = Bb::new();
        let pl = bb.param("local");
        let ll = bb.local(pl);
        let rep = bb.repeat(ll, 0);
        let rf = bb.struct_lit(&["RangeFull"], &[], None);
        let idx = bb.index(rep, rf);
        let r = bb.borrow(Mutbl::Mut, idx);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_local, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`&mut [local; 0][..]` must NOT be promoted: {:?}", c.promoted);
    }

    // Negative 3: `&mut [side_effect(); 0][..]` MUST NOT promote.
    {
        let mut bb = Bb::new();
        let callee = bb.path(&["side_effect"]);
        let call = bb.call(callee, &[]);
        let rep = bb.repeat(call, 0);
        let rf = bb.struct_lit(&["RangeFull"], &[], None);
        let idx = bb.index(rep, rf);
        let r = bb.borrow(Mutbl::Mut, idx);
        let root = bb.block(&[], Some(r));
        let c = check_body(&fx, &bb, f_ok, root, Plant::None, InferPlant::None);
        assert!(c.diags.is_empty(), "{:?}", c.diags);
        assert!(c.promoted.is_empty(), "`&mut [side_effect(); 0][..]` must NOT be promoted: {:?}", c.promoted);
    }
}
