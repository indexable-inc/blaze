//! The vector `simd_*` rows (intrinsics/simd_vec.rs): built as one LIR vector operation each,
//! legalized as the Reference and Fast tiers take them (blaze-lir `legalize`), then run by
//! blaze-lir's reference evaluator.
//!
//! The rules, from the pinned `library/core/src/intrinsics/simd/mod.rs`: `simd_saturating_sub`
//! "Subtracts two simd vectors elementwise, with saturation." (`vqsubq_u8`); `simd_reduce_max`
//! "Returns the maximum element of a vector." (`vmaxvq_u8`, which `is_ascii_neon` calls in
//! `library/core/src/slice/ascii.rs`), compared by the lanes' type: `u8` here.
//!
//! Expected: `test intrinsics::simd_vec::tests::reduce_and_saturate ... ok`. A build that
//! subtracts wrapping gives 252 (lane 0: 1 - 5); one that takes the signed maximum gives 10
//! (195 is -61 as an `i8`); one that is not one vector operation each fails the op counts.

use blaze_lir::builder::{MemAttrs, Param, Variadic};
use blaze_lir::eval::{Outcome, Val, run_in};
use blaze_lir::func::{BlockKind, Conv, Func, RefId, SlotKind};
use blaze_lir::legalize::{QuadRoutines, SoftFloat, legalize};
use blaze_lir::{Builder, Flags, Full, Op, Ty, Value};
use blaze_typeck::{PNode, PTy, UintTy};

use super::super::simd::SimdOp;
use super::super::{Arg, Call, GenericArg, IntrinsicCx, Out, VaListKind, Which, build};
use crate::layout::tests::{F, G, World};
use crate::layout::{LayoutCx, Layouts, ReprAttrs};

const SIMD: ReprAttrs = ReprAttrs { simd: true, ..ReprAttrs::RUST };
const U8: PNode = PNode::Uint(UintTy::U8);

/// No `f128` routine is bound: these functions have no `f128` operation.
struct NoRoutines;

impl QuadRoutines for NoRoutines {
    fn routine(&self, _: SoftFloat) -> Option<RefId> {
        None
    }
}

#[test]
fn reduce_and_saturate() {
    let heap = blaze_own::testing::heap();
    let mut w = World::default();
    let vector = w.strukt(1, &[F::P(0)], SIMD);
    let alloc = heap.alloc();
    let mut g = G::new();
    let mut ls = Layouts::new_in(alloc);
    let u8_ = g.n(U8);
    let lanes16 = g.array(u8_, 16);
    // `uint8x16_t`: `#[repr(simd)] struct Simd<[u8; 16]>`.
    let u8x16: PTy = g.adt(vector, &[lanes16]);

    let xs: [u8; 16] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 200];
    let ys: [u8; 16] = [5; 16];

    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let mut addrs = [Value(0); 2];
    for (k, lanes) in [xs, ys].iter().enumerate() {
        let slot = b.slot(16, 4, SlotKind::Temp);
        let addr = b.slot_addr(slot);
        for (i, &lane) in lanes.iter().enumerate() {
            let v = b.iconst(Ty::I8, u128::from(lane));
            let Ok(offset) = i32::try_from(i) else { panic!("byte offset") };
            b.store(Flags::NONE, v, addr, offset, MemAttrs::aligned(0));
        }
        addrs[k] = addr;
    }
    let max = {
        let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: heap.alloc() };
        let needs_drop = |_: PTy| false;
        let mut icx = IntrinsicCx { layouts: &mut ls, cx: &mut cx, needs_drop: &needs_drop, ub_checks: crate::UbChecks::Off, overflow_checks: crate::OverflowChecks::Off, va_list: VaListKind::Ptr };
        // `vqsubq_u8(x, y)`
        let generics = [GenericArg::Ty(u8x16)];
        let args = [Arg::Place(addrs[0]), Arg::Place(addrs[1])];
        let sub = Call { which: Which::Simd(SimdOp::SaturatingSub), generics: &generics, args: &args, ret: u8x16, site: None };
        let diff = match build(&mut b, &sub, &mut icx) {
            Ok(Out::At(v)) => v,
            Ok(other) => panic!("not a vector temporary: {other:?}"),
            Err(err) => panic!("simd_saturating_sub builds: {err:?}"),
        };
        // `vmaxvq_u8(diff)`
        let generics = [GenericArg::Ty(u8x16), GenericArg::Ty(u8_)];
        let args = [Arg::Place(diff)];
        let reduce = Call { which: Which::Simd(SimdOp::ReduceMax), generics: &generics, args: &args, ret: u8_, site: None };
        match build(&mut b, &reduce, &mut icx) {
            Ok(Out::Scalar(v)) => v,
            Ok(other) => panic!("not a scalar: {other:?}"),
            Err(err) => panic!("simd_reduce_max builds: {err:?}"),
        }
    };
    let wide = b.convert(Op::Zext, Flags::NONE, Ty::I64, max);
    b.ret(&[wide]);
    let f: Func<_> = match b.finish_checked() {
        Ok(f) => f,
        Err(err) => panic!("the built function verifies: {err:?}"),
    };

    // One vector operation each.
    let view = f.view();
    let count = |op: Op| (0..view.len()).filter(|&i| view.op(i) == op).count();
    assert_eq!(count(Op::UsubSat), 1, "simd_saturating_sub is one `usub_sat`");
    assert_eq!(count(Op::ReduceUmax), 1, "simd_reduce_max of `u8` lanes is one `reduce_umax`");
    assert_eq!(count(Op::ReduceSmax), 0, "`u8` lanes are compared unsigned");

    // As the Reference and Fast tiers take it: scalar lanes.
    let mut legal = f.view().to_func_in(alloc);
    let made = match legalize(&mut legal, &NoRoutines, alloc) {
        Ok(made) => made,
        Err(err) => panic!("the vector operations legalize: {err:?}"),
    };
    assert!(made.scalarized >= 2, "the vector operations were made scalar: {made:?}");
    let legal_view = legal.view();
    for i in 0..legal_view.len() {
        let Ok(index) = u32::try_from(i) else { panic!("value index") };
        assert!(!legal_view.ty(Value(index)).is_vector(), "no vector value is left");
    }

    let got = match run_in(legal.view(), &[], 100_000, alloc) {
        Ok(Outcome::Returned(v)) => match v.first() {
            Some(Val::Int(i)) => *i,
            other => panic!("a non-integer result {other:?}"),
        },
        Ok(other) => panic!("the run did not return: {other:?}"),
        Err(err) => panic!("the evaluator models it: {err:?}"),
    };
    // max(saturating x - 5) = 200 - 5.
    assert_eq!(got, 195);
}

/// Vectors wider than 512 bits (`Simd<u16, 32>` cast via `simd_as` to 1024-bit `Simd<u32, 32>`,
/// then summed via `simd_reduce_add_ordered`): lowers cleanly lane-by-lane and produces the exact
/// sum `start + sum(1..=32) = 100 + 528 = 628`.
#[test]
fn wide_cast_and_reduce_sum() {
    let heap = blaze_own::testing::heap();
    let mut w = World::default();
    let vector = w.strukt(1, &[F::P(0)], SIMD);
    let alloc = heap.alloc();
    let mut g = G::new();
    let mut ls = Layouts::new_in(alloc);
    let u16_ = g.n(PNode::Uint(UintTy::U16));
    let u32_ = g.n(PNode::Uint(UintTy::U32));
    let lanes_u16 = g.array(u16_, 32);
    let lanes_u32 = g.array(u32_, 32);
    let u16x32: PTy = g.adt(vector, &[lanes_u16]);
    let u32x32: PTy = g.adt(vector, &[lanes_u32]);

    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let slot = b.slot(64, 6, SlotKind::Temp);
    let addr = b.slot_addr(slot);
    for i in 0..32u32 {
        let v = b.iconst(Ty::I16, u128::from(i + 1));
        let Ok(offset) = i32::try_from(i * 2) else { panic!("lane offset") };
        b.store(Flags::NONE, v, addr, offset, MemAttrs::aligned(1));
    }
    let init = b.iconst(Ty::I32, 100);
    let sum = {
        let mut cx = LayoutCx { ground: &mut g.t, facts: &w, scratch: heap.alloc() };
        let needs_drop = |_: PTy| false;
        let mut icx = IntrinsicCx { layouts: &mut ls, cx: &mut cx, needs_drop: &needs_drop, ub_checks: crate::UbChecks::Off, overflow_checks: crate::OverflowChecks::Off, va_list: VaListKind::Ptr };
        let cast_generics = [GenericArg::Ty(u16x32), GenericArg::Ty(u32x32)];
        let cast_args = [Arg::Place(addr)];
        let cast_call = Call { which: Which::Simd(SimdOp::As), generics: &cast_generics, args: &cast_args, ret: u32x32, site: None };
        let widened = match build(&mut b, &cast_call, &mut icx) {
            Ok(Out::At(v)) => v,
            Ok(other) => panic!("not a vector temporary: {other:?}"),
            Err(err) => panic!("simd_as builds for 1024-bit vector: {err:?}"),
        };
        let red_generics = [GenericArg::Ty(u32x32), GenericArg::Ty(u32_)];
        let red_args = [Arg::Place(widened), Arg::Scalar(init)];
        let red_call = Call { which: Which::Simd(SimdOp::ReduceAddOrdered), generics: &red_generics, args: &red_args, ret: u32_, site: None };
        match build(&mut b, &red_call, &mut icx) {
            Ok(Out::Scalar(v)) => v,
            Ok(other) => panic!("not a scalar: {other:?}"),
            Err(err) => panic!("simd_reduce_add_ordered builds for 1024-bit vector: {err:?}"),
        }
    };
    let wide = b.convert(Op::Zext, Flags::NONE, Ty::I64, sum);
    b.ret(&[wide]);
    let f: Func<_> = match b.finish_checked() {
        Ok(f) => f,
        Err(err) => panic!("the built function verifies: {err:?}"),
    };
    let got = match run_in(f.view(), &[], 100_000, alloc) {
        Ok(Outcome::Returned(v)) => match v.first() {
            Some(Val::Int(i)) => *i,
            other => panic!("a non-integer result {other:?}"),
        },
        Ok(other) => panic!("the run did not return: {other:?}"),
        Err(err) => panic!("the evaluator models it: {err:?}"),
    };
    assert_eq!(got, 628);
}
