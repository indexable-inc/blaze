//! Each test names the AAPCS64 rule (section 6.8, stage C; 6.9) or Apple arm64 rule it checks.

use alloc::alloc::Global;

use blaze_lir::{Ty, func::Conv};
use blaze_own::Alloc;
use blaze_typeck::{AdtKind, FloatTy, IntTy, PNode, PTy, UintTy};

use super::{ArgLoc, CAbiError, Class, Ext, Place, Platform, RetLoc, assign, class_of, pass_of, ret};
use crate::abi::Pass;
use crate::layout::tests::{F, G, World};
use crate::layout::{LayoutCx, Layouts, ReprAttrs};

const U8: PNode = PNode::Uint(UintTy::U8);
const U32: PNode = PNode::Uint(UintTy::U32);
const U64: PNode = PNode::Uint(UintTy::U64);
const F32: PNode = PNode::Float(FloatTy::F32);
const F64: PNode = PNode::Float(FloatTy::F64);

fn class(w: &World, g: &mut G, ty: PTy) -> Result<Class, CAbiError> {
    let mut ls = Layouts::new_in(Global);
    let mut cx = LayoutCx { ground: &mut g.t, facts: w, scratch: Alloc::global() };
    class_of(&mut ls, ty, &mut cx, Global)
}

fn locs(args: &[Class], variadic_from: Option<usize>, platform: Platform) -> Vec<ArgLoc> {
    let mut out = Vec::new_in(Global);
    if let Err(err) = assign(args, variadic_from, platform, &mut out) {
        panic!("assigns: {err:?}");
    }
    out
}

const fn gpr(first: u8, count: u8) -> ArgLoc {
    ArgLoc::Direct { at: Place::Gpr { first, count }, ext: Ext::None }
}

const fn fpr(first: u8, count: u8) -> ArgLoc {
    ArgLoc::Direct { at: Place::Fpr { first, count }, ext: Ext::None }
}

const fn stack(offset: u32, size: u32) -> ArgLoc {
    ArgLoc::Direct { at: Place::Stack { offset, size }, ext: Ext::None }
}

const I64: Class = Class::Int { size: 8, signed: true };
const D: Class = Class::Float { size: 8 };

#[test]
fn repeated_subtrees_count_through_four_and_still_check_late_fields() -> Result<(), CAbiError> {
    let mut w = World::default();
    let union = w.def(AdtKind::Union, 0, &[&[F::Leaf(F32)]], ReprAttrs::RUST);
    let mut g = G::new();
    let f = g.n(F32);
    let pair = g.array(f, 2);
    let mut t = g.tuple(&[pair, pair]);
    assert_eq!(class(&w, &mut g, t)?, Class::Hfa { count: 4, size: 4 });
    for _ in 0..24 {
        t = g.tuple(&[t, t]);
    }
    assert_eq!(class(&w, &mut g, t)?, Class::Composite { size: 16 << 24, align: 2 });
    let bad = g.adt(union, &[]);
    let outer = g.tuple(&[t, bad]);
    assert!(matches!(class(&w, &mut g, outer), Err(CAbiError::Refused { why: "a union", .. })));
    Ok(())
}

#[test]
fn explicit_aapcs_leaves_narrow_register_bits_unspecified() -> Result<(), crate::BuildError> {
    let world = World::default();
    let mut g = G::new();
    let mut layouts = Layouts::new_in(Global);
    for (node, ty) in [(U8, Ty::I8), (PNode::Int(IntTy::I16), Ty::I16)] {
        let scalar = g.n(node);
        let mut cx = LayoutCx { ground: &mut g.t, facts: &world, scratch: Alloc::global() };
        assert_eq!(
            pass_of(&mut layouts, scalar, &mut cx, Global, Conv::Aapcs, None)?,
            Pass::Scalar { ty, ext: blaze_lir::func::Ext::None, agg: false },
        );
    }
    Ok(())
}

#[test]
fn all_hfa_widths_reach_the_lir_signature() -> Result<(), crate::BuildError> {
    let world = World::default();
    let mut g = G::new();
    let mut layouts = Layouts::new_in(Global);
    for (float, ty) in [
        (FloatTy::F16, Ty::F16), (FloatTy::F32, Ty::F32),
        (FloatTy::F64, Ty::F64), (FloatTy::F128, Ty::F128),
    ] {
        let elem = g.n(PNode::Float(float));
        let array = g.array(elem, 4);
        let mut cx = LayoutCx { ground: &mut g.t, facts: &world, scratch: Alloc::global() };
        let pass = pass_of(&mut layouts, array, &mut cx, Global, Conv::Aapcs, None)?;
        assert_eq!(pass, Pass::Hfa { ty, count: 4 });
        let (params, returns) = crate::abi::sig_scratch(&[pass], &[], pass, cx.scratch);
        let expected = [blaze_lir::builder::Param::of(ty); 4];
        assert_eq!(params.0.as_slice(), &expected);
        assert_eq!(returns.0.as_slice(), &expected);
    }
    Ok(())
}

#[test]
fn assign_validates_hfas_before_register_or_stack_placement() {
    for (platform, variadic) in [(Platform::Aapcs, None), (Platform::Apple, Some(0))] {
        for (count, size) in [(0, 8), (5, 8), (255, 8), (1, 0), (2, 1), (3, 3), (4, 32)] {
            let mut out = Vec::new_in(Global);
            let args = [Class::Hfa { count, size }];
            assert!(matches!(
                assign(&args, variadic, platform, &mut out),
                Err(CAbiError::InvalidHfa { count: n, size: s }) if n == count && s == size
            ));
            assert!(out.is_empty());
        }
    }
    for size in [2, 4, 8, 16] {
        let args = [Class::Hfa { count: 1, size }, Class::Hfa { count: 4, size }];
        assert_eq!(locs(&args, None, Platform::Aapcs), [fpr(0, 1), fpr(1, 4)]);
    }
}

#[test]
fn stack_alignment_must_fit_the_address_width() {
    let mut args = vec![I64; 8];
    args.push(Class::Composite { size: 8, align: 64 });
    let mut out = Vec::new_in(Global);
    assert!(matches!(assign(&args, None, Platform::Aapcs, &mut out), Err(CAbiError::TooLarge)));
}

#[test]
fn classes_follow_the_fundamental_types_and_homogeneous_aggregates() -> Result<(), CAbiError> {
    let mut w = World::default();
    let three_f32 = w.strukt(0, &[F::Leaf(F32), F::Leaf(F32), F::Leaf(F32)], ReprAttrs { c: true, ..ReprAttrs::RUST });
    let mixed = w.strukt(0, &[F::Leaf(F32), F::Leaf(F64)], ReprAttrs { c: true, ..ReprAttrs::RUST });
    let twelve = w.strukt(0, &[F::Leaf(U32), F::Leaf(U32), F::Leaf(U32)], ReprAttrs { c: true, ..ReprAttrs::RUST });
    let newtype = w.strukt(0, &[F::Leaf(U8)], ReprAttrs { transparent: true, ..ReprAttrs::RUST });
    let unit = w.strukt(0, &[], ReprAttrs { c: true, ..ReprAttrs::RUST });
    let union = w.def(AdtKind::Union, 0, &[&[F::Leaf(U32), F::Leaf(F32)]], ReprAttrs { c: true, ..ReprAttrs::RUST });
    let data_enum = w.def(AdtKind::Enum, 0, &[&[F::Leaf(U32)], &[]], ReprAttrs { c: true, ..ReprAttrs::RUST });
    let mut g = G::new();
    let f32_ = g.n(F32);
    let f64_ = g.n(F64);
    let i16_ = g.n(PNode::Int(IntTy::I16));
    let u8_ = g.n(U8);
    let arr4 = g.array(f64_, 4);
    let arr5 = g.array(f64_, 5);
    let slice = g.n(PNode::Slice(u8_));
    let wide = g.r(slice);
    let cases: Vec<(PTy, Class)> = vec![
        (i16_, Class::Int { size: 2, signed: true }),
        (f32_, Class::Float { size: 4 }),
        (g.adt(three_f32, &[]), Class::Hfa { count: 3, size: 4 }),
        // 5.9.5.1: the members must be one float type.
        (g.adt(mixed, &[]), Class::Composite { size: 16, align: 3 }),
        (arr4, Class::Hfa { count: 4, size: 8 }),
        // More than four members is no HFA: a 40-byte composite.
        (arr5, Class::Composite { size: 40, align: 3 }),
        (g.adt(twelve, &[]), Class::Composite { size: 12, align: 2 }),
        // A `repr(transparent)` newtype is its field.
        (g.adt(newtype, &[]), Class::Int { size: 1, signed: false }),
        (g.adt(unit, &[]), Class::Ignore),
        (wide, Class::Composite { size: 16, align: 3 }),
    ];
    for (t, want) in cases {
        assert_eq!(class(&w, &mut g, t)?, want, "type {t:?}");
    }
    for (t, why) in [(g.adt(union, &[]), "a union"), (g.adt(data_enum, &[]), "an enum with fields"), (slice, "an unsized value")] {
        match class(&w, &mut g, t) {
            Err(CAbiError::Refused { why: w, .. }) => assert_eq!(w, why),
            other => panic!("{t:?}: {other:?}"),
        }
    }
    Ok(())
}

/// C.1 and C.9: floats and integers take their own register files, independently.
#[test]
fn integers_and_floats_count_separately() {
    let args = [Class::Int { size: 4, signed: true }, D, I64, Class::Float { size: 4 }];
    assert_eq!(locs(&args, None, Platform::Aapcs), [gpr(0, 1), fpr(0, 1), gpr(1, 1), fpr(1, 1)]);
}

/// C.11: the ninth integer goes on the stack. AAPCS64 rounds each stacked argument to 8 bytes;
/// Apple packs them at their natural size and alignment.
#[test]
fn the_ninth_integer_is_stacked_by_each_platform_rule() {
    let mut args = vec![I64; 8];
    args.extend([Class::Int { size: 1, signed: false }, Class::Int { size: 4, signed: false }]);
    let generic = locs(&args, None, Platform::Aapcs);
    assert_eq!(&generic[..8], &(0..8).map(|i| gpr(i, 1)).collect::<Vec<_>>()[..]);
    assert_eq!(&generic[8..], &[stack(0, 8), stack(8, 8)]);
    let apple = locs(&args, None, Platform::Apple);
    assert_eq!(&apple[8..], &[
        ArgLoc::Direct { at: Place::Stack { offset: 0, size: 1 }, ext: Ext::Zext32 },
        ArgLoc::Direct { at: Place::Stack { offset: 4, size: 4 }, ext: Ext::None },
    ]);
}

/// C.2/C.3: an HFA takes consecutive SIMD registers if all fit; otherwise NSRN becomes 8 and
/// the HFA and every float after it are stacked.
#[test]
fn an_hfa_that_does_not_fit_closes_the_simd_registers() {
    let hfa3 = Class::Hfa { count: 3, size: 4 };
    assert_eq!(locs(&[hfa3, D], None, Platform::Aapcs), [fpr(0, 3), fpr(3, 1)]);
    let mut args = vec![D; 6];
    args.extend([hfa3, D]);
    let l = locs(&args, None, Platform::Aapcs);
    assert_eq!(&l[6..], &[stack(0, 16), stack(16, 8)], "12 bytes rounded to 16, then the double");
}

/// C.8/C.9: a 16-byte-aligned argument starts at an even register; an 8-aligned 16-byte
/// composite does not. C.10: a composite of up to 16 bytes takes its words of registers.
#[test]
fn sixteen_byte_alignment_rounds_to_an_even_register() {
    let i128_ = Class::Int { size: 16, signed: true };
    let pair = Class::Composite { size: 16, align: 3 };
    let twelve = Class::Composite { size: 12, align: 2 };
    assert_eq!(locs(&[I64, i128_], None, Platform::Aapcs), [gpr(0, 1), gpr(2, 2)]);
    for wide in [i128_, Class::Composite { size: 16, align: 4 }] {
        assert_eq!(locs(&[I64, wide, I64], None, Platform::Apple), [gpr(0, 1), gpr(1, 2), gpr(3, 1)]);
        assert_eq!(locs(&[I64, wide, I64], None, Platform::Aapcs), [gpr(0, 1), gpr(2, 2), gpr(4, 1)]);
    }
    assert_eq!(locs(&[I64, pair, twelve], None, Platform::Aapcs), [gpr(0, 1), gpr(1, 2), gpr(3, 2)]);
    // C.11: seven registers taken, a two-word composite does not fit and closes them.
    let mut args = vec![I64; 7];
    args.extend([pair, I64]);
    assert_eq!(&locs(&args, None, Platform::Aapcs)[7..], &[stack(0, 16), stack(16, 8)]);
}

/// B.4: a composite over 16 bytes is passed as a pointer to a caller's copy; 6.9: returned
/// through `x8`.
#[test]
fn large_composites_go_through_memory() {
    let big = Class::Composite { size: 24, align: 3 };
    assert_eq!(locs(&[I64, big], None, Platform::Aapcs), [gpr(0, 1), ArgLoc::Indirect { at: Place::Gpr { first: 1, count: 1 } }]);
    assert_eq!(ret(big), RetLoc::Indirect);
    assert_eq!(ret(Class::Composite { size: 12, align: 2 }), RetLoc::Direct(Place::Gpr { first: 0, count: 2 }));
    assert_eq!(ret(Class::Hfa { count: 4, size: 8 }), RetLoc::Direct(Place::Fpr { first: 0, count: 4 }));
    assert_eq!(ret(Class::Ignore), RetLoc::Ignore);
}

/// Apple: an integer under 32 bits is extended by the caller; every variadic argument goes on
/// the stack in an 8-byte slot (so `printf("%d", 1)`'s 1 is at the stack pointer).
#[test]
fn apple_extends_small_integers_and_stacks_variadic_arguments() {
    let args = [Class::Int { size: 8, signed: false }, Class::Int { size: 2, signed: true }, Class::Int { size: 4, signed: true }, D];
    assert_eq!(locs(&args, None, Platform::Apple), [
        gpr(0, 1),
        ArgLoc::Direct { at: Place::Gpr { first: 1, count: 1 }, ext: Ext::Sext32 },
        gpr(2, 1),
        fpr(0, 1),
    ]);
    assert_eq!(locs(&args, Some(1), Platform::Apple), [
        gpr(0, 1),
        ArgLoc::Direct { at: Place::Stack { offset: 0, size: 8 }, ext: Ext::Sext32 },
        stack(8, 8),
        stack(16, 8),
    ]);
    // AAPCS64 passes variadic arguments as any other.
    assert_eq!(locs(&args, Some(1), Platform::Aapcs), [gpr(0, 1), gpr(1, 1), gpr(2, 1), fpr(0, 1)]);
}

/// AAPCS64 5.9.5.1: nested homogeneous structs (like `CGRect { origin: CGPoint, size: CGSize }`),
/// ZST fields inside an HFA, and rejection of padded/over-aligned or packed float structs.
#[test]
fn nested_hfa_and_padding_boundaries() -> Result<(), CAbiError> {
    let mut w = World::default();
    let cg_point = w.strukt(0, &[F::Leaf(F64), F::Leaf(F64)], ReprAttrs { c: true, ..ReprAttrs::RUST });
    let cg_size = w.strukt(0, &[F::Leaf(F64), F::Leaf(F64)], ReprAttrs { c: true, ..ReprAttrs::RUST });
    let cg_rect = w.strukt(0, &[F::Adt0(cg_point), F::Adt0(cg_size)], ReprAttrs { c: true, ..ReprAttrs::RUST });
    let unit = w.strukt(0, &[], ReprAttrs { c: true, ..ReprAttrs::RUST });
    let with_zst = w.strukt(0, &[F::Leaf(F64), F::Adt0(unit), F::Leaf(F64)], ReprAttrs { c: true, ..ReprAttrs::RUST });
    let over_aligned = w.strukt(0, &[F::Leaf(F32), F::Leaf(F32)], ReprAttrs { c: true, align: Some(4), ..ReprAttrs::RUST });
    let packed = w.strukt(0, &[F::Leaf(F64), F::Leaf(F64)], ReprAttrs { c: true, packed: Some(0), ..ReprAttrs::RUST });

    let mut g = G::new();
    let f64_ = g.n(F64);
    let arr1 = g.array(f64_, 1);
    let pt_ty = g.adt(cg_point, &[]);
    let rect_ty = g.adt(cg_rect, &[]);
    let zst_ty = g.adt(with_zst, &[]);
    let over_ty = g.adt(over_aligned, &[]);
    let packed_ty = g.adt(packed, &[]);

    assert_eq!(class(&w, &mut g, pt_ty)?, Class::Hfa { count: 2, size: 8 });
    assert_eq!(class(&w, &mut g, rect_ty)?, Class::Hfa { count: 4, size: 8 });
    assert_eq!(class(&w, &mut g, zst_ty)?, Class::Hfa { count: 2, size: 8 });
    assert_eq!(class(&w, &mut g, arr1)?, Class::Hfa { count: 1, size: 8 });
    // Over-aligned (`align(16)` on two `f32`s -> size 16 != 8) has trailing padding -> NOT HFA.
    assert_eq!(class(&w, &mut g, over_ty)?, Class::Composite { size: 16, align: 4 });
    // Packed (`packed(1)` on two `f64`s -> align 1 < 8) is not naturally aligned -> NOT HFA.
    assert_eq!(class(&w, &mut g, packed_ty)?, Class::Composite { size: 16, align: 0 });
    Ok(())
}
