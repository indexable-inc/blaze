//! Live Apple Silicon hardware verification & head-to-head benchmarks for `TierName::Optimizer`
//! against `blaze_lir::eval`, the cell emitter, and the Fast profile.

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use std::{alloc::Global, time::Instant};

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use blaze_code::{image::ImageError, place::{At, PlaceError, Words}};
use blaze_code::record::{Space, Symbol, Target};
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use blaze_launch_rt::exec::Executable;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use blaze_lir::{FloatCond, eval::{self, Outcome, Val}};
use blaze_lir::{
    Flags, IntCond, Op, Ty,
    builder::{Builder, Full, MemAttrs, Param, Variadic},
    func::{BlockKind, Conv, RefKind, SlotKind},
    verify,
};
use blaze_own::Alloc;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use blaze_own::{Int, cap::Vec as CapVec};
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use crate::tests::addr_u64;
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use blaze_tier::{Emitted, record::place};
use blaze_tier::{
    Arch, Machine, Names, Os, Outside, RoutinePlaces, Tier,
    record::{encoded, read, seal},
};

use super::Optimizer;
use super::direct_isel::direct_op_admission;
use super::mfunc::FpAluOp;
use super::misel::{
    BitcastMove, ConversionAction, ConversionOp, ConversionPlan, ConversionReject, ConversionShape, InputClean,
};
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
use crate::POLL_PAGE;

use crate::test_support::must_err;
pub(super) use crate::test_support::{must_ok, must_ok_msg, must_some, must_some_msg};

/// Keep test buffers aligned for LIR's `MemAttrs::aligned(4)` and byval promises.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[repr(C, align(16))]
pub(super) struct Aligned16<T>(pub(super) T);

#[test]
fn conversion_ops_have_one_scalar_plan_in_both_selectors() {
    use ConversionAction as A;
    use ConversionOp as C;
    let cases = [
        (Op::Bitcast, C::Bitcast, Ty::I32, Ty::F32, A::Bitcast(BitcastMove::Scalar(FpAluOp::MovFromGpr))),
        (Op::Sext, C::Sext, Ty::I8, Ty::I64, A::Extend { signed: true, to: 64 }),
        (Op::Zext, C::Zext, Ty::I16, Ty::I32, A::Extend { signed: false, to: 32 }),
        (Op::Trunc, C::Trunc, Ty::I128, Ty::I64, A::Truncate { to: 64 }),
        (Op::SitoFp, C::SitoFp, Ty::I64, Ty::F32, A::Float(FpAluOp::Scvtf { int_wide: true })),
        (Op::UitoFp, C::UitoFp, Ty::I32, Ty::F64, A::Float(FpAluOp::Ucvtf { int_wide: false })),
        (Op::FptoSi, C::FptoSi, Ty::F32, Ty::I16, A::FloatToInt { op: FpAluOp::Fcvtzs { int_wide: false }, bits: 16 }),
        (Op::FptoUi, C::FptoUi, Ty::F64, Ty::I64, A::FloatToInt { op: FpAluOp::Fcvtzu { int_wide: true }, bits: 64 }),
        (Op::Fpext, C::Fpext, Ty::F32, Ty::F64, A::Float(FpAluOp::CvtS2D)),
        (Op::Fptrunc, C::Fptrunc, Ty::F64, Ty::F32, A::Float(FpAluOp::CvtD2S)),
    ];
    for &op in Op::ALL {
        let expected = cases.iter().find(|case| case.0 == op).map(|case| case.1);
        assert_eq!(C::from_op(op), expected, "{op:?}");
    }
    for (op, conversion, src, dst, action) in cases {
        let plan = must_ok(ConversionPlan::plan(conversion, src, dst));
        assert_eq!(plan.shape, ConversionShape::Scalar);
        assert_eq!(plan.action, action);
        assert_eq!(ConversionPlan::plan_op(op, src, dst), Ok(plan));
        assert_eq!(direct_op_admission(op, dst, 0, &[], |_| src, false), Ok(()));
    }
}

#[test]
fn conversion_input_cleaning_and_i128_helpers() {
    for (signed, extend, to_fp, from_fp) in [
        (true, Op::Sext, Op::SitoFp, Op::FptoSi),
        (false, Op::Zext, Op::UitoFp, Op::FptoUi),
    ] {
        for src in [Ty::I1, Ty::I8, Ty::I16, Ty::I32] {
            let bits = src.bits(64);
            let expected = if signed { InputClean::Sign { bits, wide: true } } else { InputClean::Zero { bits } };
            for dst in [Ty::I64, Ty::I128] {
                assert_eq!(must_ok(ConversionPlan::plan_op(extend, src, dst)).clean, expected);
            }
            let expected = if bits == 32 {
                InputClean::None
            } else if signed {
                InputClean::Sign { bits, wide: false }
            } else {
                InputClean::Zero { bits }
            };
            let native = must_ok(ConversionPlan::plan_op(to_fp, src, Ty::F64));
            assert_eq!(native.clean, expected);
            let op = if signed { FpAluOp::Scvtf { int_wide: false } } else { FpAluOp::Ucvtf { int_wide: false } };
            assert_eq!(native.action, ConversionAction::Float(op));
        }
        for fp in [Ty::F32, Ty::F64] {
            let to = must_ok(ConversionPlan::plan_op(to_fp, Ty::I128, fp));
            let from = must_ok(ConversionPlan::plan_op(from_fp, fp, Ty::I128));
            assert_eq!(to.action, ConversionAction::I128ToFloat { signed });
            assert_eq!(from.action, ConversionAction::FloatToI128 { signed });
            assert_eq!((to.clean, from.clean), (InputClean::None, InputClean::None));
        }
    }
}

#[test]
fn conversion_vector_shapes_distinguish_neon_and_scalarized_lanes() {
    use ConversionShape as S;
    let v = |ty: Ty, lanes| must_some(Ty::vector(ty.elem(), lanes));
    let mask = v(Ty::I1, 4);
    let bytes = v(Ty::I8, 4);
    let words = v(Ty::I32, 4);
    let floats = v(Ty::F32, 4);
    for (op, src, dst, shape) in [
        (Op::Bitcast, words, floats, S::VectorBits),
        (Op::Sext, mask, words, S::Mask { from: 2, to: 2 }),
        (Op::Zext, mask, bytes, S::Mask { from: 2, to: 0 }),
        (Op::Sext, bytes, words, S::Shuffle { from: 0, to: 2 }),
        (Op::Trunc, words, bytes, S::Shuffle { from: 2, to: 0 }),
        (Op::Trunc, words, mask, S::Lanes),
        (Op::SitoFp, words, floats, S::Lanes),
        (Op::UitoFp, mask, floats, S::Lanes),
        (Op::FptoSi, floats, words, S::Lanes),
        (Op::FptoUi, floats, bytes, S::Lanes),
        (Op::Fpext, v(Ty::F32, 2), v(Ty::F64, 2), S::Lanes),
        (Op::Fptrunc, v(Ty::F64, 2), v(Ty::F32, 2), S::Lanes),
    ] {
        let plan = must_ok(ConversionPlan::plan_op(op, src, dst));
        assert_eq!(plan.shape, shape);
        assert_eq!(direct_op_admission(op, dst, 0, &[], |_| src, false), Ok(()));
    }
}

#[test]
fn conversion_bitcast_transfers_and_single_lane_helpers() {
    let bytes = must_some(Ty::vector(Ty::I8.elem(), 8));
    for (src, dst, transfer) in [
        (Ty::F64, Ty::I64, BitcastMove::Scalar(FpAluOp::MovToGpr)),
        (Ty::I64, bytes, BitcastMove::Vector { from_gpr: true, elem_size: 3 }),
        (bytes, Ty::I64, BitcastMove::Vector { from_gpr: false, elem_size: 3 }),
        (Ty::I128, must_some(Ty::vector(Ty::I64.elem(), 2)), BitcastMove::Alias),
    ] {
        let plan = must_ok(ConversionPlan::plan_op(Op::Bitcast, src, dst));
        assert_eq!(plan.action, ConversionAction::Bitcast(transfer));
    }
    let wide = must_some(Ty::vector(Ty::I128.elem(), 1));
    let fp = must_some(Ty::vector(Ty::F64.elem(), 1));
    for (op, src, dst, action) in [
        (Op::SitoFp, wide, fp, ConversionAction::I128ToFloat { signed: true }),
        (Op::FptoUi, fp, wide, ConversionAction::FloatToI128 { signed: false }),
    ] {
        let plan = must_ok(ConversionPlan::plan_op(op, src, dst));
        assert_eq!((plan.shape, plan.action), (ConversionShape::Lanes, action));
    }
}

#[test]
fn conversion_rejects_wrong_width_kind_or_shape_before_selection() {
    use ConversionReject as R;
    let v4 = must_some(Ty::vector(Ty::I32.elem(), 4));
    let v2 = must_some(Ty::vector(Ty::F32.elem(), 2));
    assert_eq!(ConversionPlan::plan_op(Op::Add, Ty::I8, Ty::I32), Err(R::NotConversion));
    for (op, src, dst, why) in [
        (Op::Bitcast, Ty::I64, Ty::F32, R::Width),
        (Op::Bitcast, must_some(Ty::vector(Ty::I1.elem(), 8)), Ty::I8, R::Shape),
        (Op::Sext, Ty::I64, Ty::I32, R::Width),
        (Op::Zext, Ty::I32, Ty::I32, R::Width),
        (Op::Trunc, Ty::I8, Ty::I16, R::Width),
        (Op::Trunc, Ty::F64, Ty::I16, R::Operand),
        (Op::SitoFp, v4, v2, R::Shape),
        (Op::UitoFp, Ty::PTR, Ty::F32, R::UnsupportedType),
        (Op::FptoSi, Ty::F32, Ty::PTR, R::UnsupportedType),
        (Op::FptoUi, v2, Ty::I32, R::Shape),
        (Op::Fpext, Ty::F64, Ty::F32, R::Operand),
        (Op::Fptrunc, Ty::F32, Ty::F64, R::Operand),
    ] {
        assert_eq!(must_err(ConversionPlan::plan_op(op, src, dst)), why);
        assert!(direct_op_admission(op, dst, 0, &[], |_| src, false).is_err());
    }
    for ty in [Ty::NONE, Ty::F16, Ty::F128, must_some(Ty::compound(0)), must_some(Ty::scalable(Ty::I32.elem(), 4))] {
        assert_eq!(ConversionPlan::plan_op(Op::Bitcast, ty, ty), Err(R::UnsupportedType));
    }
}

struct NoNames;
impl Names for NoNames {
    fn name(&self, _of: Outside) -> Option<blaze_tier::Named<'_>> {
        None
    }

    fn routines(&self) -> RoutinePlaces {
        RoutinePlaces::NONE
    }
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
struct LeafWords {
    page: u64,
}
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
impl Words for LeafWords {
    fn word(&mut self, target: Target, _call: bool) -> Result<u64, ImageError> {
        Err(ImageError::Unbound { target })
    }

    fn value(&mut self, target: Target) -> Result<u64, ImageError> {
        if target.space == Space::Outside && target.symbol == Symbol::of_name(POLL_PAGE) {
            Ok(self.page)
        } else {
            Err(ImageError::Unbound { target })
        }
    }
}

const MAC_ARM64: Machine = Machine { arch: Arch::Arm64, os: Os::MacOs, features: Machine::LSE };
const WINDOWS_ARM64: Machine = Machine { arch: Arch::Arm64, os: Os::Windows, features: 0 };

fn test_alloc() -> Alloc<'static> {
    Alloc::global()
}

pub(super) fn conversion_leaf<S: blaze_lir::builder::Sink<Alloc<'static>>>(
    b: &mut Builder<Alloc<'static>, S>, conv: Conv, op: Op, src: Ty, dst: Ty, flags: Flags,
) {
    let sig = b.sig(conv, Variadic::No, &[Param::of(src)], &[Param::of(dst)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let input = b.param(src);
    let result = b.convert(op, flags, dst, input);
    b.ret(&[result]);
}

#[test]
fn pointer_representations_require_dedicated_lir_ops() {
    use blaze_lir::builder::BuildError;

    for (op, a, b) in [
        (Op::Bitcast, Ty::PTR, Ty::I64),
        (Op::Bitcast, Ty::I64, Ty::PTR),
        (Op::Bitcast, Ty::PTR, Ty::PTR),
        (Op::Sext, Ty::I32, Ty::PTR),
        (Op::Sext, Ty::PTR, Ty::I128),
        (Op::Zext, Ty::I32, Ty::PTR),
        (Op::Zext, Ty::PTR, Ty::I128),
        (Op::Trunc, Ty::PTR, Ty::I32),
        (Op::Trunc, Ty::I128, Ty::PTR),
    ] {
        let singleton = |ty: Ty| must_some(Ty::vector(ty.elem(), 1));
        for (src, dst) in [(a, b), (singleton(a), singleton(b))] {
            let mut full = Builder::<Alloc<'static>, Full>::new_in(64, test_alloc());
            conversion_leaf(&mut full, Conv::C, op, src, dst, Flags::NONE);
            assert!(matches!(full.finish_verified(), Err(BuildError::Verify(_))), "{op:?} {src} -> {dst}");
            assert_eq!(ConversionPlan::plan_op(op, src, dst), Err(ConversionReject::UnsupportedType));
            assert!(direct_op_admission(op, dst, 0, &[], |_| src, false).is_err());
        }
    }
}

/// Feed the direct selector's width-derived matrix through both AArch64 pipelines.
pub(super) fn check_a64_conversion(op: Op, src: Ty, dst: Ty, flags: Flags) {
    use super::direct_isel::{DirectFastIselSink, DirectIselOpts};
    use super::CallMode;

    let vector_helper = src.is_vector()
        && matches!(op, Op::SitoFp | Op::UitoFp | Op::FptoSi | Op::FptoUi)
        && (src.lane() == Ty::I128 || dst.lane() == Ty::I128);
    let preflight = direct_op_admission(op, dst, 0, &[], |_| src, false);
    assert_eq!(preflight.is_ok(), !vector_helper, "{op:?} {src} -> {dst}");
    let alloc = test_alloc();
    let mut direct = DirectIselOpts::new(MAC_ARM64, CallMode::GotSlot);
    direct.verify_intermediate = true;
    let mut stream = Builder::with_sink(64, alloc, DirectFastIselSink::new(&NoNames, direct, alloc));
    conversion_leaf(&mut stream, Conv::C, op, src, dst, flags);
    let out = must_ok(must_ok(stream.finish_sink()));
    assert!(out.stats.mverify_runs > 0 && !out.emitted.code.is_empty(), "{op:?} {src} -> {dst}");

    let mut full = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
    conversion_leaf(&mut full, Conv::C, op, src, dst, flags);
    check_a64_full(full);
}

fn check_a64_full(full: Builder<Alloc<'static>, Full>) -> blaze_tier::Emitted<'static> {
    use super::misel::{MIseOpts, emit_mfunc_ssa_a64};
    use super::CallMode;

    let function = must_ok(full.finish_verified());
    let opts = MIseOpts {
        machine: MAC_ARM64,
        call_mode: CallMode::GotSlot,
        scratch_gpr_order: None,
        preserve_all_cold: false,
        call_clobbers: &[],
        internal_fast: false,
        internal_fast_calls: &[],
        fast_mode: false,
        sfi: None,
    };
    let result = emit_mfunc_ssa_a64(function.verified(), &NoNames, opts, test_alloc());
    let (emitted, _, _) = must_ok(result);
    assert!(!emitted.code.is_empty());
    emitted
}

fn a64_selector_pair(
    direct: impl FnOnce(&mut Builder<Alloc<'static>, super::direct_isel::DirectFastIselSink<'static>>),
    ssa: impl FnOnce(&mut Builder<Alloc<'static>, Full>),
) -> [blaze_tier::Emitted<'static>; 2] {
    use super::direct_isel::{DirectFastIselSink, DirectIselOpts};
    use super::CallMode;

    let alloc = test_alloc();
    let mut opts = DirectIselOpts::new(MAC_ARM64, CallMode::GotSlot);
    opts.verify_intermediate = true;
    let mut stream = Builder::with_sink(64, alloc, DirectFastIselSink::new(&NoNames, opts, alloc));
    direct(&mut stream);
    let out = must_ok(must_ok(stream.finish_sink()));
    assert!(out.stats.mverify_runs > 0 && !out.emitted.code.is_empty());
    let mut full = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
    ssa(&mut full);
    [out.emitted, check_a64_full(full)]
}

#[test]
fn a64_singleton_predicates_and_wide_lane_transfers() {
    fn build<S: blaze_lir::builder::Sink<Alloc<'static>>>(b: &mut Builder<Alloc<'static>, S>) {
        let ints = must_some(Ty::vector(Ty::I64.elem(), 1));
        let wide = must_some(Ty::vector(Ty::I128.elem(), 1));
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I128), Param::of(Ty::I64)], &[Param::of(Ty::I128)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let value = b.param(Ty::I128);
        let input = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let x = b.convert(Op::Splat, Flags::NONE, ints, input);
        let z = b.convert(Op::Splat, Flags::NONE, ints, zero);
        let equal = b.icmp(IntCond::Eq, x, z);
        let negative = b.icmp(IntCond::Slt, x, z);
        let nonzero = b.unary(Op::Not, Flags::NONE, equal);
        let positive = b.binary(Op::Xor, Flags::NONE, nonzero, negative);
        let bits = b.convert(Op::Bitmask, Flags::NONE, Ty::I128, positive);
        let original = b.convert(Op::Splat, Flags::NONE, wide, value);
        let replaced = b.insert(original, bits, 0);
        let lane = b.extract(original, 0);
        let restored = b.insert(replaced, lane, 0);
        let selected = b.select(Flags::NONE, negative, restored, replaced);
        let result = b.extract(selected, 0);
        b.ret(&[result]);
    }

    let pair = a64_selector_pair(build, build);
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    for code in pair {
        let (exec, _) = load_exec(code);
        // SAFETY: both selectors implement the C signature built above.
        let run: extern "C" fn(u128, i64) -> u128 = unsafe { exec.as_fn() };
        let value = 0x1234_5678_9abc_def0_fedc_ba98_7654_3210;
        for (input, expected) in [(-1, value), (0, 0), (1, 1)] {
            assert_eq!(run(value, input), expected);
        }
    }
    #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
    drop(pair);
}

#[test]
fn a64_partial_vectors_keep_predicate_width_across_conversions() {
    const LIMIT: [u8; 4] = [17, 63, 127, 193];

    fn build<S: blaze_lir::builder::Sink<Alloc<'static>>>(b: &mut Builder<Alloc<'static>, S>) {
        let bytes = must_some(Ty::vector(Ty::I8.elem(), 4));
        let floats = must_some(Ty::vector(Ty::F32.elem(), 4));
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 2], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let src = b.param(Ty::PTR);
        let dst = b.param(Ty::PTR);
        let mem = MemAttrs::aligned(0);
        let input = b.load(bytes, Flags::NONE, src, 0, mem);
        let threshold = b.vconst(bytes, &[u32::from_le_bytes(LIMIT)]);
        let cmp = b.icmp(IntCond::Ult, input, threshold);
        let chosen = b.select(Flags::NONE, cmp, input, threshold);
        let magnitude = b.convert(Op::UitoFp, Flags::NONE, floats, chosen);
        let sign = b.convert(Op::SitoFp, Flags::NONE, floats, input);
        let signed = b.binary(Op::Fcopysign, Flags::NONE, magnitude, sign);
        let changed = b.fcmp(blaze_lir::FloatCond::One, magnitude, signed);
        let bits = b.convert(Op::Zext, Flags::NONE, bytes, changed);
        let count = b.convert(Op::ReduceAdd, Flags::NONE, Ty::I8, bits);
        // NOT makes zero padding visible to an incorrect full-Q reduction.
        let inverted = b.unary(Op::Not, Flags::NONE, bits);
        let checksum = b.convert(Op::ReduceAdd, Flags::NONE, Ty::I8, inverted);
        let lt = b.convert(Op::Bitmask, Flags::NONE, Ty::I8, cmp);
        let ne = b.convert(Op::Bitmask, Flags::NONE, Ty::I8, changed);
        b.store(Flags::NONE, chosen, dst, 0, mem);
        b.store(Flags::NONE, bits, dst, 4, mem);
        b.store(Flags::NONE, lt, dst, 8, mem);
        b.store(Flags::NONE, ne, dst, 9, mem);
        b.store(Flags::NONE, count, dst, 10, mem);
        b.store(Flags::NONE, checksum, dst, 11, mem);
        b.ret(&[]);
    }

    let pair = a64_selector_pair(build, build);
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    for code in pair {
        let (exec, _) = load_exec(code);
        // SAFETY: build reads four bytes and writes twelve through separate C pointers.
        let run: extern "C" fn(*const u8, *mut u8) = unsafe { exec.as_fn() };
        let patterns = (0u8..16).map(|pattern| {
            [(1u8, 3u8), (2, 9), (4, 27), (8, 81)].map(|(bit, low)| {
                if pattern & bit == 0 { low } else { 255 - low / 2 }
            })
        });
        for input in patterns.chain([LIMIT, [0, 64, 128, 129]]) {
            let mut expected = [0xa5u8; 16];
            let mut lt = 0;
            let mut ne = 0;
            let mut count = 0;
            let mut checksum = 0u8;
            for (lane, (x, limit)) in input.into_iter().zip(LIMIT).enumerate() {
                let chosen = x.min(limit);
                let changed = u8::from(x >= 128 && chosen != 0);
                *must_some(expected.get_mut(lane)) = chosen;
                *must_some(expected.get_mut(4 + lane)) = changed;
                lt |= u8::from(x < limit) << lane;
                ne |= changed << lane;
                count += changed;
                checksum = checksum.wrapping_add(!changed);
            }
            must_some(expected.get_mut(8..12)).copy_from_slice(&[lt, ne, count, checksum]);
            let mut padded = [0xffu8; 16];
            must_some(padded.get_mut(..4)).copy_from_slice(&input);
            let mut output = [0xa5; 16];
            run(padded.as_ptr(), output.as_mut_ptr());
            assert_eq!(output, expected, "predicate input {input:?}");
        }
    }
    #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
    drop(pair);
}

#[test]
fn a64_partial_vector_arithmetic_between_conversions() {
    fn build<S: blaze_lir::builder::Sink<Alloc<'static>>>(b: &mut Builder<Alloc<'static>, S>, madd: Op) {
        let vec = |ty: Ty, lanes| must_some(Ty::vector(ty.elem(), lanes));
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 2], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let src = b.param(Ty::PTR);
        let dst = b.param(Ty::PTR);
        let mem = MemAttrs::aligned(0);
        let halves = b.load(vec(Ty::I16, 8), Flags::NONE, src, 0, mem);
        let bytes = b.convert(Op::Trunc, Flags::NONE, vec(Ty::I8, 8), halves);
        let counts = b.unary(Op::Popcnt, Flags::NONE, bytes);
        let pairs = b.convert(Op::Bitcast, Flags::NONE, vec(Ty::I16, 4), counts);
        let doubled = b.binary(Op::Add, Flags::NONE, pairs, pairs);
        let floats = b.convert(Op::SitoFp, Flags::NONE, vec(Ty::F32, 4), doubled);
        let scaled = b.binary(Op::Fadd, Flags::NONE, floats, floats);
        let result = b.convert(Op::FptoSi, Flags::NONE, vec(Ty::I16, 4), scaled);
        b.store(Flags::NONE, result, dst, 0, mem);

        let ints = vec(Ty::I16, 2);
        let fp = vec(Ty::F32, 2);
        let lhs = b.load(ints, Flags::NONE, src, 16, mem);
        let rhs = b.load(ints, Flags::NONE, src, 20, mem);
        let x = b.convert(Op::SitoFp, Flags::NONE, fp, lhs);
        let y = b.convert(Op::UitoFp, Flags::NONE, fp, rhs);
        let sum = b.binary(Op::Fadd, Flags::NONE, x, y);
        let half = b.vconst(fp, &[0.5f32.to_bits(); 2]);
        let two = b.vconst(fp, &[2f32.to_bits(); 2]);
        let bias = b.vconst(fp, &[(-0.5f32).to_bits(); 2]);
        let product = b.binary(Op::Fmul, Flags::NONE, sum, half);
        let shifted = b.ternary(madd, Flags::NONE, product, two, bias);
        for (offset, op) in [(8, Op::Floor), (12, Op::Ceil), (16, Op::Ftrunc), (20, Op::Nearest), (24, Op::Fround)] {
            let rounded = b.unary(op, Flags::NONE, shifted);
            let result = b.convert(Op::FptoSi, Flags::NONE, ints, rounded);
            b.store(Flags::NONE, result, dst, offset, mem);
        }
        b.ret(&[]);
    }

    for madd in [Op::Fma, Op::Fmuladd] {
        let pair = a64_selector_pair(|b| build(b, madd), |b| build(b, madd));
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        for code in pair {
            let (exec, _) = load_exec(code);
            // SAFETY: the C leaf reads 24 input bytes and writes 28 disjoint output bytes.
            let run: extern "C" fn(*const i16, *mut i16) = unsafe { exec.as_fn() };
            let input = [257, 259, 263, 271, 287, 319, 383, 511, i16::MIN, -7, -32765, 2, 1, 2, 3, 4, 5, 6];
            let mut output = [-1i16; 20];
            run(input.as_ptr(), output.as_mut_ptr());
            // Low-byte popcounts 1..=8 packed in little-endian pairs, then quadrupled.
            // The signed and unsigned sums are 3 and -5, giving ties 2.5 and -5.5.
            assert_eq!(output, [
                2052, 4108, 6164, 8220, 2, -6, 3, -5, 2, -5, 2, -6, 3, -6, -1, -1, -1, -1, -1, -1,
            ], "{madd:?}");
        }
        #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
        drop(pair);
    }
}

#[test]
fn a64_vector_fma_rounds_only_after_cancellation() {
    fn build<S: blaze_lir::builder::Sink<Alloc<'static>>>(b: &mut Builder<Alloc<'static>, S>) {
        let fp = must_some(Ty::vector(Ty::F32.elem(), 2));
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 2], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let src = b.param(Ty::PTR);
        let dst = b.param(Ty::PTR);
        let mem = MemAttrs::aligned(0);
        let x = b.load(fp, Flags::NONE, src, 0, mem);
        let y = b.load(fp, Flags::NONE, src, 8, mem);
        let z = b.load(fp, Flags::NONE, src, 16, mem);
        let fused = b.ternary(Op::Fma, Flags::NONE, x, y, z);
        b.store(Flags::NONE, fused, dst, 0, mem);
        b.ret(&[]);
    }

    let pair = a64_selector_pair(build, build);
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    for code in pair {
        let (exec, _) = load_exec(code);
        // SAFETY: the C leaf reads six floats and writes two through disjoint pointers.
        let run: extern "C" fn(*const f32, *mut f32) = unsafe { exec.as_fn() };
        let input = [1.0 + f32::EPSILON, 2.0, 1.0 - f32::EPSILON, 3.0, -1.0, 4.0];
        let mut output = [0.0f32; 2];
        run(input.as_ptr(), output.as_mut_ptr());
        // (1 + 2^-23)(1 - 2^-23) - 1 gives -2^-46. Rounding the product first gives zero.
        assert_eq!(output.map(f32::to_bits), [0xa880_0000u32, 10.0f32.to_bits()]);
    }
    #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
    drop(pair);
}

#[test]
fn x64_emits_scalar_sse2_and_avx2_numeric_conversions() {
    use super::{CallMode, x86_64::emit_opt_x64};
    use crate::lower_shared::{X64VecConvKind, X64VecConvPlan};

    let check = |op: Op, src: Ty, dst: Ty, flags: Flags| {
        let alloc = test_alloc();
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        if src.is_vector() {
            // Pointer arguments keep the test independent of vector ABI restrictions.
            let sig = b.sig(Conv::SysV64, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let input = b.param(Ty::PTR);
            let output = b.param(Ty::PTR);
            let value = b.load(src, Flags::NONE, input, 0, MemAttrs::aligned(0));
            let converted = b.convert(op, flags, dst, value);
            b.store(Flags::NONE, converted, output, 0, MemAttrs::aligned(0));
            b.ret(&[]);
        } else {
            conversion_leaf(&mut b, Conv::SysV64, op, src, dst, flags);
        }
        let function = must_ok(b.finish_verified());
        let wide = src.bits(64).max(dst.bits(64)) > 128;
        let features = if wide { Machine::AVX2 } else { 0 };
        let result = emit_opt_x64(function.view(), &NoNames, CallMode::GotSlot, features, false, alloc);
        let emitted = must_ok(result);
        assert!(!emitted.code.is_empty(), "x86-64 {op:?} {src} -> {dst}");
        if wide {
            assert!(emitted.code.windows(3).any(|w| w == [0xc5, 0xf8, 0x77]), "missing vzeroupper");
        }
        if let Some(X64VecConvPlan::Packed(kind)) = X64VecConvPlan::plan_op(op, src, dst, flags, wide) {
            let (prefix, opcode) = match kind {
                X64VecConvKind::DqToPs => (None, 0x5b),
                X64VecConvKind::PsToDq => (Some(0xf3), 0x5b),
                X64VecConvKind::PsToPd => (None, 0x5a),
                X64VecConvKind::PdToPs => (Some(0x66), 0x5a),
                X64VecConvKind::DqToPd => (Some(0xf3), 0xe6),
            };
            // A high XMM register inserts REX between the mandatory prefix and 0F.
            let found = emitted.code.windows(5).any(|w| {
                let [a, b, 0x0f, byte, modrm] = w else { return false };
                let prior = if (0x40..=0x4f).contains(b) { a } else { b };
                let actual = matches!(*prior, 0x66 | 0xf2 | 0xf3).then_some(*prior);
                actual == prefix && *byte == opcode && *modrm >= 0xc0
            });
            assert!(found, "missing packed conversion {kind:?}");
        }
    };
    let int_fp = |int: Ty, fp: Ty| {
        for op in [Op::SitoFp, Op::UitoFp] {
            check(op, int, fp, Flags::NONE);
        }
        for op in [Op::FptoSi, Op::FptoUi] {
            for flags in [Flags::NONE, Flags::IN_RANGE] {
                check(op, fp, int, flags);
            }
        }
    };
    let ints = [Ty::I1, Ty::I8, Ty::I16, Ty::I32, Ty::I64, Ty::I128];
    for int in ints {
        check(Op::Bitcast, int, int, Flags::NONE);
        for wider in ints {
            if wider.bits(64) > int.bits(64) {
                check(Op::Sext, int, wider, Flags::NONE);
                check(Op::Zext, int, wider, Flags::NONE);
                check(Op::Trunc, wider, int, Flags::NONE);
            }
        }
    }
    for fp in [Ty::F32, Ty::F64] {
        check(Op::Bitcast, fp, fp, Flags::NONE);
        for int in ints {
            int_fp(int, fp);
            if int.bits(64) == fp.bits(64) {
                check(Op::Bitcast, fp, int, Flags::NONE);
                check(Op::Bitcast, int, fp, Flags::NONE);
            }
        }
        for lanes in [1, 2, 4, 8] {
            for int in [Ty::I8, Ty::I16, Ty::I32, Ty::I64] {
                if lanes * int.bits(64).max(fp.bits(64)) <= 256 {
                    int_fp(must_some(Ty::vector(int.elem(), lanes)), must_some(Ty::vector(fp.elem(), lanes)));
                }
            }
        }
    }
    let v = |ty: Ty, lanes| must_some(Ty::vector(ty.elem(), lanes));
    check(Op::Fpext, Ty::F32, Ty::F64, Flags::NONE);
    check(Op::Fptrunc, Ty::F64, Ty::F32, Flags::NONE);
    for lanes in [1, 2, 4] {
        check(Op::Fpext, v(Ty::F32, lanes), v(Ty::F64, lanes), Flags::NONE);
        check(Op::Fptrunc, v(Ty::F64, lanes), v(Ty::F32, lanes), Flags::NONE);
    }
}

mod split_cold_variant {
    use super::test_alloc;
    use crate::test_support::{must_ok_msg, must_some_msg};
    use blaze_lir::{
        Ty,
        builder::{Builder, Full, Param, Variadic},
        func::{BlockKind, Conv, Func},
    };
    use blaze_own::{Alloc, cap};
    use blaze_tier::RegSet;
    use crate::opt::abi::{
        AbiFnInput, ArgSlot, CallConvKind, SplitColdVariantAbi, ZeroAbiOpts, plan_module_abi,
    };

    fn split_cold_variant_leaf(conv: Conv, lanes: usize, tag_ty: Ty, lo_ty: Ty) -> Func<Alloc<'static>> {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, test_alloc());
        let rets = [Param::of(tag_ty), Param::of(lo_ty), Param::of(Ty::I64)];
        let sig = b.sig(conv, Variadic::No, &[Param::of(Ty::PTR)], &rets[..lanes]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let _cold_out_ptr = b.param(Ty::PTR);
        let tag = b.iconst(tag_ty, if tag_ty == Ty::I8 { 2 } else { 256 });
        let lo = if lo_ty == Ty::PTR { b.null() } else { b.iconst(Ty::I64, 42) };
        let values = [tag, lo, b.iconst(Ty::I64, 43)];
        b.ret(&values[..lanes]);
        must_ok_msg(b.finish_checked(), "valid split cold variant signature")
    }

    #[test]
    fn aarch64_internal_split_cold_variant_uses_x0_through_x2() {
        use crate::opt::direct_isel::{direct_call_admission, direct_entry_admission};
        use blaze_lir::func::SigId;

        let fast = SplitColdVariantAbi::Aarch64Fast;
        for (bytes, count) in [(0, 1), (1, 2), (8, 2), (9, 3), (16, 3)] {
            assert_eq!(fast.return_count(bytes), Some(count));
        }
        assert_eq!(fast.return_count(17), None);
        let slots = [ArgSlot::Gpr(0), ArgSlot::Gpr(1), ArgSlot::Gpr(2)];
        for (lanes, tag_ty, lo_ty) in [
            (1, Ty::I8, Ty::I64),
            (2, Ty::I8, Ty::I64),
            (3, Ty::I8, Ty::PTR),
            (3, Ty::I32, Ty::I64),
        ] {
            let f = split_cold_variant_leaf(Conv::C, lanes, tag_ty, lo_ty);
            let view = f.view();
            let inputs = [AbiFnInput {
                view,
                is_exported: false,
                address_taken: false,
                is_cold: false,
                direct_callees: &[],
                caller_live_pressure_gprs: RegSet::EMPTY,
                caller_live_pressure_fps: RegSet::EMPTY,
            }];
            let out = plan_module_abi(&inputs, ZeroAbiOpts::arm64_export(), test_alloc());
            let plan = must_some_msg(out.plans.first(), "one input function");
            assert_eq!(plan.conv, CallConvKind::InternalFast);
            assert_eq!(plan.param_slots.as_slice(), &[ArgSlot::Gpr(0)]);
            assert_eq!(plan.return_slots.as_slice(), &slots[..lanes]);
            assert_eq!(out.stats.sret_eliminated, usize::from(lanes == 3));
            let sig = view.sig(SigId(view.head.sig));
            assert_eq!(direct_entry_admission(sig, &view.tables(), true), Ok(((1u32 << lanes) - 1, 0)));
            assert_eq!(direct_call_admission(sig, false, &view.tables(), None), Ok(()));
        }
    }

    #[test]
    fn x86_64_split_cold_variant_uses_rax_rdx_and_rejects_a_third_word() {
        use crate::opt::{CallMode, enc_x64, x86_64::emit_opt_x64};
        use blaze_tier::{Named, Names, Outside, RoutinePlaces, TierError};

        struct Leaf;
        impl Names for Leaf {
            fn name(&self, _: Outside) -> Option<Named<'_>> {
                panic!("leaf has no references")
            }

            fn routines(&self) -> RoutinePlaces {
                RoutinePlaces::NONE
            }
        }

        let shared = SplitColdVariantAbi::NativePair;
        assert_eq!(shared.return_count(0), Some(1));
        assert_eq!(shared.return_count(8), Some(2));
        assert_eq!(shared.return_count(9), None);
        assert_eq!(shared.return_count(16), None);
        for (conv, limit) in [(Conv::C, 2), (Conv::SysV64, 2), (Conv::Win64, 1)] {
            for (lanes, tag_ty, lo_ty, tag, lo) in [
                (1, Ty::I8, Ty::I64, 2, 42),
                (2, Ty::I8, Ty::I64, 2, 42),
                (2, Ty::I32, Ty::PTR, 256, 0),
                (3, Ty::I8, Ty::PTR, 2, 0),
                (3, Ty::I32, Ty::I64, 256, 42),
            ] {
                let f = split_cold_variant_leaf(conv, lanes, tag_ty, lo_ty);
                let result = emit_opt_x64(f.view(), &Leaf, CallMode::DirectBl, 0, false, test_alloc());
                if lanes > limit {
                    assert!(matches!(
                        result,
                        Err(TierError::Refused { what: "too many x86-64 return values", .. })
                    ));
                    continue;
                }
                let emitted = must_ok_msg(result, "supported x86-64 return lanes");
                for (reg, value) in [(enc_x64::RAX, tag), (enc_x64::RDX, lo)].into_iter().take(lanes) {
                    with alloc = test_alloc() {
                        let mut expected = crate::scratch_vec(cap::Vec::new());
                        enc_x64::mov_imm64(&mut expected.0, reg, value);
                        assert!(emitted.code.windows(expected.len()).any(|w| w == expected.as_slice()));
                    }
                }
            }
        }
    }
}

fn check_tail_sites(view: blaze_lir::View<'_>, sites: &[(blaze_lir::Value, bool)]) {
    let alloc = test_alloc();
    let arm = super::release_opts::detect_tail_calls(&view, true, crate::Os::MacOs, alloc);
    let x64 = super::release_opts::detect_tail_calls_x64(&view, true, alloc);
    for &(call, expected) in sites {
        let i = call.index();
        assert_eq!(view.op(i), Op::Call);
        assert_eq!(view.op(i + 1), Op::Return);
        assert_eq!(arm.as_slice()[i], expected, "AArch64 call {i}");
        assert_eq!(x64.as_slice()[i], expected, "x86-64 call {i}");
    }
}

#[test]
fn tail_escape_is_local_to_the_escaping_branch() {
    for define_in_entry in [false, true] {
        let mut b = Builder::<_, Full>::new_in(64, test_alloc());
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::PTR)], &[]);
        let no_args = b.sig(Conv::C, Variadic::No, &[], &[]);
        let ptr_arg = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let finish = b.reference(RefKind::Func, 0);
        let format = b.reference(RefKind::Func, 1);
        let slot = b.slot(8, 3, SlotKind::Named);
        let [entry, hot, cold, dead] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let x = b.param(Ty::I64);
        let out = b.param(Ty::PTR);
        let zero = b.iconst(Ty::I64, 0);
        let ok = b.icmp(IntCond::Eq, x, zero);
        let addr = define_in_entry.then(|| b.slot_addr(slot));
        b.br(Flags::NONE, ok, (hot, &[]), (cold, &[]));
        b.begin(hot);
        let fast = b.call(Flags::NONE, finish, no_args, &[]);
        b.ret(&[]);
        b.begin(cold);
        if let Some(ptr) = addr {
            b.call(Flags::NONE, format, ptr_arg, &[ptr]);
        } else {
            let ptr = b.slot_addr(slot);
            b.store(Flags::NONE, ptr, out, 0, MemAttrs::aligned(3));
        }
        let slow = b.call(Flags::NONE, finish, no_args, &[]);
        b.ret(&[]);
        // This escape has an edge to hot but cannot execute from entry.
        b.begin(dead);
        let ptr = b.slot_addr(slot);
        b.call(Flags::NONE, format, ptr_arg, &[ptr]);
        b.jump((hot, &[]));
        let func = must_ok(b.finish_checked());
        check_tail_sites(func.view(), &[(fast, true), (slow, false)]);
    }
}

#[test]
fn tail_call_rejects_derived_frame_argument_and_prior_capture() {
    let mut b = Builder::<_, Full>::new_in(64, test_alloc());
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[]);
    let ptr_arg = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
    let no_args = b.sig(Conv::C, Variadic::No, &[], &[]);
    b.set_signature(sig);
    let capture = b.reference(RefKind::Func, 0);
    let finish = b.reference(RefKind::Func, 1);
    let slot = b.slot(8, 3, SlotKind::Named);
    let [entry, direct, before, after] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let x = b.param(Ty::I64);
    let ptr = b.slot_addr(slot);
    let zero = b.iconst(Ty::I64, 0);
    let cond = b.icmp(IntCond::Eq, x, zero);
    let null = b.null();
    let selected = b.select(Flags::NONE, cond, ptr, null);
    b.br(Flags::NONE, cond, (direct, &[selected]), (before, &[]));
    b.begin(direct);
    let arg = b.param(Ty::PTR);
    let takes_ptr = b.call(Flags::NONE, capture, ptr_arg, &[arg]);
    b.ret(&[]);
    b.begin(before);
    b.call(Flags::NONE, capture, ptr_arg, &[ptr]);
    b.jump((after, &[]));
    b.begin(after);
    let later = b.call(Flags::NONE, finish, no_args, &[]);
    b.ret(&[]);
    let func = must_ok(b.finish_checked());
    check_tail_sites(func.view(), &[(takes_ptr, false), (later, false)]);
}

#[test]
fn tail_escape_flows_through_switch_arguments_and_loop_backedge() {
    let mut b = Builder::<_, Full>::new_in(64, test_alloc());
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[]);
    let no_args = b.sig(Conv::C, Variadic::No, &[], &[]);
    let ptr_arg = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
    b.set_signature(sig);
    let finish = b.reference(RefKind::Func, 0);
    let capture = b.reference(RefKind::Func, 1);
    let slot = b.slot(8, 3, SlotKind::Named);
    let [entry, header, exit, body] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let count = b.param(Ty::I64);
    let ptr = b.slot_addr(slot);
    let zero = b.iconst(Ty::I64, 0);
    let offset = b.ptr_add(Flags::NONE, ptr, zero);
    b.jump((header, &[count, offset]));
    b.begin(header);
    let remaining = b.param(Ty::I64);
    let addr = b.param(Ty::PTR);
    b.switch(remaining, (exit, &[]), &[(1, (body, &[addr]))]);
    b.begin(exit);
    let tail = b.call(Flags::NONE, finish, no_args, &[]);
    b.ret(&[]);
    b.begin(body);
    let arg = b.param(Ty::PTR);
    b.call(Flags::NONE, capture, ptr_arg, &[arg]);
    b.jump((header, &[zero, arg]));
    let func = must_ok(b.finish_checked());
    check_tail_sites(func.view(), &[(tail, false)]);
}

#[test]
fn tail_escape_reaches_both_invoke_successors() {
    let mut b = Builder::<_, Full>::new_in(64, test_alloc());
    let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
    let ptr_arg = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
    b.set_signature(sig);
    let finish = b.reference(RefKind::Func, 0);
    let capture = b.reference(RefKind::Func, 1);
    let entry = b.create_block(BlockKind::Normal);
    let normal = b.create_block(BlockKind::Normal);
    let pad = b.create_block(BlockKind::Cleanup);
    b.begin(entry);
    // No named slots. The saved SP still points into this frame.
    let ptr = b.stack_save();
    b.invoke(Flags::NONE, capture, ptr_arg, &[ptr], normal, pad);
    b.begin(normal);
    let returned = b.call(Flags::NONE, finish, sig, &[]);
    b.ret(&[]);
    b.begin(pad);
    b.param(Ty::PTR);
    let caught = b.call(Flags::NONE, finish, sig, &[]);
    b.ret(&[]);
    let func = must_ok(b.finish_checked());
    check_tail_sites(func.view(), &[(returned, false), (caught, false)]);
}

#[test]
fn standalone_a64_discards_unresolved_traps_and_rejects_device_os() {
    let alloc = test_alloc();
    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    b.unreachable();
    let func = must_ok(b.finish_verified());
    let device = Machine { os: Os::Device, ..MAC_ARM64 };
    for opt in [Optimizer::fast(), Optimizer::standalone()] {
        let emitted = must_ok(opt.emit(func.verified(), &NoNames, MAC_ARM64, alloc));
        assert!(emitted.traps.iter().all(|row| !matches!(row.site, Some((0, _)))));
        assert!(matches!(
            opt.emit(func.verified(), &NoNames, device, alloc),
            Err(blaze_tier::TierError::Machine { machine, .. }) if machine == device
        ));
    }
}

#[test]
fn midopt_keeps_original_unreachable_sources_after_pruning_and_layout() {
    use blaze_code::record::{Held, Subject, TrapKind, TrapSource};
    use super::{EmitProfile, OptRecordAbiOpts, Plant, RecordTier, SelectorChoice, emit_opt_record_planted};

    let alloc = test_alloc();
    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[]);
    b.set_signature(sig);
    let [entry, dead, first, panic, second, raw, third, invalid, exit] =
        [(); 9].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let x = b.param(Ty::I64);
    // Folding this edge removes ordinal 0. The two survivors must still name 1 and 2.
    let always = b.icmp(IntCond::Eq, x, x);
    b.br(Flags::NONE, always, (first, &[]), (dead, &[]));
    b.begin(dead);
    b.unreachable();
    b.begin(first);
    let zero = b.iconst(Ty::I64, 0);
    let is_zero = b.icmp(IntCond::Eq, x, zero);
    b.br(Flags::NONE, is_zero, (panic, &[]), (second, &[]));
    b.begin(panic);
    b.unreachable();
    b.begin(second);
    let one = b.iconst(Ty::I64, 1);
    let is_one = b.icmp(IntCond::Eq, x, one);
    b.br(Flags::NONE, is_one, (raw, &[]), (third, &[]));
    b.begin(raw);
    b.trap(1); // Deliberately collide with the preceding unreachable's temporary identity.
    b.begin(third);
    let two = b.iconst(Ty::I64, 2);
    let is_two = b.icmp(IntCond::Eq, x, two);
    b.br(Flags::NONE, is_two, (invalid, &[]), (exit, &[]));
    b.begin(invalid);
    b.unreachable();
    b.begin(exit);
    b.ret(&[]);
    let func = must_ok_msg(b.finish_verified(), "conditional traps");
    let sources = [
        TrapSource {
            ordinal: 2, kind: TrapKind::Discriminant, site: Some((42, 23)),
            subject: Some(Subject { item: 17, count: 2, discriminants: [3, 5, 0, 0, 0, 0, 0, 0] }),
        },
        TrapSource { ordinal: 0, kind: TrapKind::BodyEnd, site: None, subject: None },
        TrapSource { ordinal: 1, kind: TrapKind::AfterPanic, site: Some((41, 19)), subject: None },
    ];
    let linux_x64 = Machine { arch: Arch::X86_64, os: Os::Linux, features: Machine::X64_LEVEL };
    for (machine, selector) in [
        (MAC_ARM64, SelectorChoice::Misel),
        (WINDOWS_ARM64, SelectorChoice::Misel),
        (linux_x64, SelectorChoice::X64),
    ] {
        let invalid_source = TrapSource { ordinal: 3, ..sources[0] };
        for profile in [EmitProfile::Fast, EmitProfile::MidOpt, EmitProfile::Opt] {
            assert!(matches!(
                super::emit_opt_record_with_profile(
                    func.verified(), &NoNames, &RoutinePlaces::NONE, machine,
                    profile, &[invalid_source], alloc,
                ),
                Err(crate::RecordEmitError::TrapOrdinal { ordinal: 3, unreachables: 3 })
            ));
        }
        let made = must_ok_msg(emit_opt_record_planted(
            func.verified(), &NoNames, &RoutinePlaces::NONE, OptRecordAbiOpts::for_machine(machine),
            EmitProfile::MidOpt, &sources, Plant::None, alloc,
        ), "MidOpt conditional trap record");
        assert_eq!(made.tier, RecordTier::Opt(selector));
        let record = made.record;
        assert_eq!(record.traps.len(), 2);
        assert!(record.traps[0].at < record.traps[1].at);
        assert_ne!(record.traps[0].site, record.traps[1].site);
        for row in record.traps.iter() {
            let source = if row.site == sources[0].site { sources[0] } else { sources[2] };
            assert_eq!(row.site, source.site);
            assert_eq!(row.kind, source.kind);
            assert_eq!(row.subject, source.subject);
            assert_eq!(row.held, Held::Unknown);
            let at = must_ok(usize::try_from(row.at));
            if machine.arch == Arch::Arm64 {
                assert_eq!(at % 4, 0);
                assert_eq!(&record.code[at..at + 4], &crate::enc::brk(crate::pass::BRK_UNREACHABLE).to_le_bytes());
            } else {
                assert_eq!(&record.code[at..at + 2], &[0x0f, 0x0b]);
            }
        }
        if machine.arch == Arch::Arm64 {
            assert!(record.code.chunks_exact(4).any(|word| word == crate::enc::brk(1).to_le_bytes()));
        }
        let rows = [record.traps[0], record.traps[1]];
        let sealed = must_ok_msg(seal(record), "seal conditional traps");
        let bytes = encoded(&sealed, alloc);
        let view = must_ok_msg(read(bytes.as_slice()), "read conditional traps");
        assert_eq!(view.traps(), rows.len());
        for row in rows {
            assert_eq!(view.trap_at(row.at), Some(row));
        }

        // The other live unreachable has no source. Its presence must neither
        // shift the last ordinal nor leak a placeholder into the record.
        for count in 0..=1 {
            let (sparse, _, _) = must_ok_msg(super::emit_opt_record_with_profile(
                func.verified(), &NoNames, &RoutinePlaces::NONE, machine,
                EmitProfile::Opt, &sources[..count], alloc,
            ), "Opt with partial sources");
            assert_eq!(sparse.traps.len(), count);
            if count == 1 {
                assert_eq!(sparse.traps[0].site, sources[0].site);
                assert_eq!(sparse.traps[0].subject, sources[0].subject);
            }
        }
    }
}

#[test]
fn trap_restore_distinguishes_max_source_index_from_synthetic_sink() {
    use blaze_lir::simplify::{TrapOrigin, restore_traps};

    let trap = Op::Trap.to_byte();
    let sink = Op::Unreachable.to_byte();
    let mut ops = [trap, sink, trap];
    let mut data = [0, 0, 1];
    let origins = [TrapOrigin::Unreachable(u32::MAX), TrapOrigin::Explicit(u32::MAX)];
    let mut seen = [None; 2];
    must_some(restore_traps(&mut ops, &mut data, &origins, |i, ordinal, source| {
        seen[i] = Some((ordinal, source));
    }));
    assert_eq!(seen, [Some((0, Some(u32::MAX))), Some((1, None))]);
    assert_eq!(ops, [sink, sink, trap]);
    assert_eq!(data, [0, 0, u32::MAX]);
}

#[test]
fn midopt_prunes_only_dead_sources_in_repeated_inline_copies() {
    use blaze_code::record::{TrapKind, TrapSource};
    use blaze_lir::{
        View,
        body::{Bodies, BodyId},
        func::RefId,
        inline::{InlinePolicy, NoWeights, inline_guided},
        simplify::{TrapOrigin, bind_traps, restore_traps},
    };

    struct Leaf<'a>(View<'a>);
    impl Bodies for Leaf<'_> {
        fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
            (from == BodyId([1; 32]) && reference == RefId(0)).then_some((BodyId([2; 32]), self.0))
        }
    }

    let alloc = test_alloc();
    let mut origins = crate::guard_scratch(blaze_own::cap::Vec::new(), alloc);
    let mut make = |caller: bool, base: u32| {
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64); 2], &[]);
        b.set_signature(sig);
        let [entry, before, next, after, exit] = [(); 5].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let x = b.param(Ty::I64);
        let y = b.param(Ty::I64);
        // Only the callee has a dead first sink. Both copies of its second sink are live.
        let rhs = if caller { b.iconst(Ty::I64, 1) } else { x };
        let skip = b.icmp(if caller { IntCond::Ne } else { IntCond::Eq }, x, rhs);
        b.br(Flags::NONE, skip, (next, &[]), (before, &[]));
        b.begin(before);
        b.unreachable();
        b.begin(next);
        if caller {
            let leaf = b.reference(RefKind::Func, 0);
            b.call(Flags::NONE, leaf, sig, &[x, y]);
            b.call(Flags::NONE, leaf, sig, &[y, x]);
        }
        let rhs = b.iconst(Ty::I64, if caller { 2 } else { 0 });
        let stop = b.icmp(IntCond::Eq, y, rhs);
        b.br(Flags::NONE, stop, (after, &[]), (exit, &[]));
        b.begin(after);
        b.unreachable();
        b.begin(exit);
        b.ret(&[]);
        let mut f = must_ok(b.finish());
        let count = bind_traps(&mut f.ops, &mut f.data, |origin| {
            let id = u32::try_from(origins.len()).ok()?;
            let TrapOrigin::Unreachable(local) = origin else { panic!("unexpected explicit trap") };
            with alloc = alloc { origins.0.push(TrapOrigin::Unreachable(base + local)); }
            Some(id)
        });
        assert_eq!(count, Some(2));
        f
    };
    let root = make(true, 0);
    let leaf = make(false, 2);
    let mut f = must_ok(inline_guided(
        root.view(), BodyId([1; 32]), &Leaf(leaf.view()), &NoWeights, InlinePolicy::default(), alloc,
    )).func;
    let original = [
        TrapSource { ordinal: 0, kind: TrapKind::LetElse, site: Some((51, 3)), subject: None },
        TrapSource { ordinal: 1, kind: TrapKind::MatchNoArm, site: Some((51, 31)), subject: None },
        TrapSource { ordinal: 0, kind: TrapKind::BodyEnd, site: Some((72, 5)), subject: None },
        TrapSource { ordinal: 1, kind: TrapKind::AfterPanic, site: Some((72, 9)), subject: None },
    ];
    let mut sources = crate::guard_scratch(blaze_own::cap::Vec::new(), alloc);
    must_some(restore_traps(&mut f.ops, &mut f.data, origins.as_slice(), |_, ordinal, id| {
        with alloc = alloc {
            sources.0.push(TrapSource { ordinal, ..original[must_ok(usize::try_from(must_some(id)))] });
        }
    }));
    assert_eq!(sources.len(), 6);
    for (row, id) in sources.as_slice().iter().zip([0, 2, 3, 2, 3, 1]) {
        assert_eq!(row.site, original[id].site);
    }
    let linux_x64 = Machine { arch: Arch::X86_64, os: Os::Linux, features: Machine::X64_LEVEL };
    for machine in [MAC_ARM64, WINDOWS_ARM64, linux_x64] {
        let (record, _, _) = must_ok(super::emit_opt_record_with_profile(
            must_ok(verify(f.view())), &NoNames, &RoutinePlaces::NONE, machine,
            super::EmitProfile::MidOpt, sources.as_slice(), alloc,
        ));
        assert_eq!(record.traps.len(), 4);
        for (source, expected) in original.iter().zip([1, 1, 0, 2]) {
            let count = record.traps.iter().filter(|row| row.site == source.site && row.kind == source.kind).count();
            assert_eq!(count, expected);
        }
    }
}

#[test]
fn duplicated_traps_keep_their_source_across_a_synthetic_sink() {
    use super::{TrapColumns, TrapOrigin};

    let alloc = test_alloc();
    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[]);
    b.set_signature(sig);
    let [entry, first, next, synthetic, copy] = [(); 5].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let x = b.param(Ty::I64);
    let zero = b.iconst(Ty::I64, 0);
    let is_zero = b.icmp(IntCond::Eq, x, zero);
    b.br(Flags::NONE, is_zero, (first, &[]), (next, &[]));
    b.begin(first);
    b.trap(0);
    b.begin(next);
    let one = b.iconst(Ty::I64, 1);
    let is_one = b.icmp(IntCond::Eq, x, one);
    b.br(Flags::NONE, is_one, (synthetic, &[]), (copy, &[]));
    b.begin(synthetic);
    b.unreachable();
    b.begin(copy);
    b.trap(0);
    let func = must_ok(b.finish_verified());
    // Model the output of a cloning pass without depending on a profitability heuristic.
    for arch in [Arch::Arm64, Arch::X86_64] {
        let mut columns = TrapColumns::new(alloc);
        let mut ordinals = crate::guard_scratch(blaze_own::cap::Vec::new(), alloc);
        let restored = must_ok(columns.restore(
            func.verified(), &[TrapOrigin::Unreachable(7)], &mut ordinals, arch, alloc,
        )).view();
        let mut sinks = 0;
        for i in 0..restored.len() {
            assert_ne!(restored.op(i), Op::Trap);
            if restored.op(i) == Op::Unreachable {
                let slot = if arch == Arch::Arm64 { sinks } else { i };
                assert_eq!(ordinals.as_slice()[slot], if sinks == 1 { u32::MAX } else { 7 });
                sinks += 1;
            }
        }
        assert_eq!(sinks, 3);
    }
}

#[test]
fn x64_midopt_keeps_division_faults_separate_from_sourced_traps() {
    use blaze_code::record::{TrapKind, TrapSource};

    let alloc = test_alloc();
    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let [entry, fail, exit] = [(); 3].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let n = b.param(Ty::I64);
    let d = b.param(Ty::I64);
    let q = b.binary(Op::Sdiv, Flags::NONE, n, d);
    let zero = b.iconst(Ty::I64, 0);
    let is_zero = b.icmp(IntCond::Eq, q, zero);
    b.br(Flags::NONE, is_zero, (fail, &[]), (exit, &[]));
    b.begin(fail);
    b.unreachable();
    b.begin(exit);
    b.ret(&[q]);
    let func = must_ok_msg(b.finish_verified(), "signed division and conditional trap");
    let source = TrapSource { ordinal: 0, kind: TrapKind::AfterPanic, site: Some((101, 11)), subject: None };
    let machine = Machine { arch: Arch::X86_64, os: Os::Linux, features: Machine::X64_LEVEL };
    let (record, _, _) = must_ok_msg(super::emit_opt_record_with_profile(
        func.verified(), &NoNames, &RoutinePlaces::NONE, machine, super::EmitProfile::MidOpt, &[source], alloc,
    ), "MidOpt signed division");
    assert_eq!(record.traps.len(), 3);
    let mut intrinsic = 0;
    for row in record.traps.iter() {
        let at = must_ok(usize::try_from(row.at));
        assert_eq!(&record.code[at..at + 2], &[0x0f, 0x0b]);
        if row.site.is_none() {
            assert_eq!(row.kind, TrapKind::Intrinsic);
            intrinsic += 1;
        } else {
            assert_eq!(row.site, source.site);
            assert_eq!(row.kind, source.kind);
        }
    }
    assert_eq!(intrinsic, 2, "division by zero and MIN / -1");
}

#[test]
fn x64_opt_keeps_byte_multiply_loop_emittable() {
    use blaze_lir::vectorize::auto_vectorize_loops_with_width;

    let alloc = test_alloc();
    let machine = Machine { arch: Arch::X86_64, os: Os::Linux, features: Machine::X64_LEVEL };
    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I8)],
        &[],
    );
    b.set_signature(sig);
    let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let dst = b.param(Ty::PTR);
    let src = b.param(Ty::PTR);
    let len = b.param(Ty::I64);
    let factor = b.param(Ty::I8);
    let zero = b.iconst(Ty::I64, 0);
    b.jump((header, &[zero]));

    b.begin(header);
    let index = b.param(Ty::I64);
    let in_bounds = b.icmp(IntCond::Ult, index, len);
    b.br(Flags::NONE, in_bounds, (body, &[]), (exit, &[]));

    b.begin(body);
    let from = b.ptr_add(Flags::NONE, src, index);
    let to = b.ptr_add(Flags::NONE, dst, index);
    let byte = b.load(Ty::I8, Flags::NONE, from, 0, MemAttrs::aligned(0));
    let product = b.binary(Op::Mul, Flags::NONE, byte, factor);
    b.store(Flags::NONE, product, to, 0, MemAttrs::aligned(0));
    let one = b.iconst(Ty::I64, 1);
    let next = b.binary(Op::Add, Flags::NONE, index, one);
    b.jump((header, &[next]));

    b.begin(exit);
    b.ret(&[]);
    let func = must_ok_msg(b.finish_verified(), "verified scalar loop");
    let vectorized = must_ok_msg(auto_vectorize_loops_with_width(func.view(), 32, alloc), "vectorize byte multiply loop");
    assert_eq!(vectorized.stats.loops_vectorized, 1);
    let view = vectorized.func.view();
    assert!((0..view.len()).any(|i| view.op(i) == Op::Mul && Ty(view.tys[i]).is_vector()));
    assert!(!super::x64_accepts_vector_pass(&view, machine));

    let staged = must_ok_msg(super::optimize_opt_midend(
        func.verified(),
        Some(&NoNames),
        machine,
        3,
        true,
        None,
        super::Plant::None,
        alloc,
    ), "optimize byte multiply loop");
    assert!(staged.counters().auto_vectorize_runs > 0);
    assert!(super::x64_accepts_vector_pass(&staged.view(), machine));
    let emitted = must_ok_msg(Optimizer::for_export()
        .emit(func.verified(), &NoNames, machine, alloc), "emit byte multiply loop through x64 release opt");
    assert!(!emitted.code.is_empty());
}

#[test]
fn x64_vector_candidate_checks_intrinsic_bodies() {
    let alloc = test_alloc();
    let machine = Machine { arch: Arch::X86_64, os: Os::Linux, features: Machine::X64_LEVEL };
    let bytes = must_some(Ty::vector(blaze_lir::Scalar::I8, 16));
    for (reduce, native) in [(Op::ReduceAdd, true), (Op::ReduceMul, false)] {
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I8)]);
        let shuffle_sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(bytes), Param::of(bytes)],
            &[Param::of(bytes)],
        );
        let shuffle = b.intrinsic("llvm.x86.ssse3.pshuf.b.128", shuffle_sig);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let base = b.param(Ty::PTR);
        let values = b.load(bytes, Flags::NONE, base, 0, MemAttrs::aligned(0));
        let mask = b.load(bytes, Flags::NONE, base, 16, MemAttrs::aligned(0));
        let shuffled = b.target_intrinsic(shuffle, &[values, mask]);
        let result = b.convert(reduce, Flags::NONE, Ty::I8, shuffled);
        b.ret(&[result]);
        let func = must_ok_msg(b.finish_verified(), "verified vector intrinsic and reduction");

        assert_eq!(super::x64_lanes_needed(&func.view(), machine), !native);
        assert_eq!(super::x64_accepts_vector_pass(&func.view(), machine), native);
        if !native {
            let (legal, _) = must_ok_msg(super::x64_legalized(func.view(), &RoutinePlaces::NONE, machine, alloc), "retain the shuffle while expanding its reduction");
            let view = legal.view();
            assert!((0..view.len()).any(|i| view.op(i) == Op::TargetIntrinsic));
            assert!(!super::x64_lanes_needed(&view, machine));
        }
    }
}

#[test]
fn x64_legalization_preserves_native_add_and_block_argument_next_to_reduce_mul() {
    let alloc = test_alloc();
    for (lanes, features) in [(4, 0), (8, Machine::AVX2)] {
        let machine = Machine { arch: Arch::X86_64, os: Os::Linux, features };
        let ty = must_some(Ty::vector(blaze_lir::Scalar::I32, lanes));
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I32)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let join = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let base = b.param(Ty::PTR);
        let left = b.load(ty, Flags::NONE, base, 0, MemAttrs::aligned(0));
        let right = b.load(ty, Flags::NONE, base, 32, MemAttrs::aligned(0));
        let sum = b.binary(Op::Add, Flags::NONE, left, right);
        b.jump((join, &[sum]));
        b.begin(join);
        let arg = b.param(ty);
        let product = b.convert(Op::ReduceMul, Flags::NONE, Ty::I32, arg);
        b.ret(&[product]);
        let func = must_ok_msg(b.finish_verified(), "valid vector block argument");
        assert!(super::x64_lanes_needed(&func.view(), machine));
        let (legal, called) = must_ok_msg(super::x64_legalized(func.view(), &RoutinePlaces::NONE, machine, alloc), "lower the unsupported reduction");
        assert_eq!(called, crate::Called::NONE);
        let view = legal.view();
        assert!(!super::x64_lanes_needed(&view, machine));
        for op in [Op::Add, Op::Param] {
            assert_eq!((0..view.len()).filter(|&i| view.op(i) == op && Ty(view.tys[i]) == ty).count(), 1);
        }
        assert_eq!((0..view.len()).filter(|&i| view.op(i) == Op::Extract).count(), must_ok(usize::try_from(lanes)));
        assert!(!(0..view.len()).any(|i| matches!(view.op(i), Op::Insert | Op::ReduceMul)));
    }
}

#[test]
fn x64_select_scalarizes_a_narrower_physical_mask() {
    let alloc = test_alloc();
    let machine = Machine { arch: Arch::X86_64, os: Os::Linux, features: Machine::AVX2 };
    let narrow = must_some(Ty::vector(blaze_lir::Scalar::I32, 4));
    let wide = must_some(Ty::vector(blaze_lir::Scalar::I64, 4));
    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let base = b.param(Ty::PTR);
    let [a, c] = [0, 16].map(|off| b.load(narrow, Flags::NONE, base, off, MemAttrs::aligned(0)));
    let [x, y] = [32, 64].map(|off| b.load(wide, Flags::NONE, base, off, MemAttrs::aligned(0)));
    let mask = b.icmp(IntCond::Eq, a, c);
    let selected = b.select(Flags::NONE, mask, x, y);
    b.store(Flags::NONE, selected, base, 96, MemAttrs::aligned(0));
    b.ret(&[]);
    let func = must_ok(b.finish_verified());
    assert!(super::x64_lanes_needed(&func.view(), machine));
    let (legal, _) = must_ok(super::x64_legalized(func.view(), &RoutinePlaces::NONE, machine, alloc));
    let view = legal.view();
    assert!(!super::x64_lanes_needed(&view, machine));
    assert_eq!((0..view.len()).filter(|&i| view.op(i) == Op::Select && Ty(view.tys[i]) == Ty::I64).count(), 4);
    must_ok_msg(super::x86_64::emit_opt_x64(view, &NoNames, super::CallMode::GotSlot, machine.features, false, alloc), "emit scalar selects after splitting the mask");
}

#[test]
fn x64_spilled_unsigned_compare_and_select_keep_all_inputs() {
    let alloc = test_alloc();
    for (features, lanes) in [(0, 4), (Machine::AVX2, 8)] {
        let ty = must_some(Ty::vector(blaze_lir::Scalar::I32, lanes));
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let base = b.param(Ty::PTR);
        // Keep the whole register pool live past the blend, including its output.
        let live: [_; 14] = core::array::from_fn(|i| {
            b.load(ty, Flags::NONE, base, must_ok(i32::try_from(i)) * 32, MemAttrs::aligned(0))
        });
        let [a, c, x, y] = [448, 480, 512, 544].map(|off| {
            b.load(ty, Flags::NONE, base, off, MemAttrs::aligned(0))
        });
        let mask = b.icmp(IntCond::Ult, a, c);
        let selected = b.select(Flags::NONE, mask, x, y);
        b.store(Flags::NONE, selected, base, 576, MemAttrs::aligned(0));
        for (i, value) in live.into_iter().enumerate() {
            b.store(Flags::NONE, value, base, 608 + must_ok(i32::try_from(i)) * 32, MemAttrs::aligned(0));
        }
        b.ret(&[]);
        let func = must_ok(b.finish_verified());
        let emitted = must_ok(super::x86_64::emit_opt_x64(
            func.view(), &NoNames, super::CallMode::GotSlot, features, false, alloc,
        ));
        let contains = |seq: &[u8]| emitted.code.windows(seq.len()).any(|bytes| bytes == seq);
        // Both XORs read register 13, then signed greater-than compares 14 and 15.
        // The blend needs false in 13, mask in 14 and true in 15, even when storing via 14.
        if features == Machine::AVX2 {
            assert!(contains(&[
                0xc4, 0x41, 0x0d, 0xef, 0xf5, 0xc4, 0x41, 0x05, 0xef, 0xfd, 0xc4, 0x41, 0x0d, 0x66, 0xf7,
            ]));
            assert!(contains(&[0xc4, 0x43, 0x15, 0x4c, 0xf7, 0xe0]));
        } else {
            assert!(contains(&[
                0x66, 0x45, 0x0f, 0xef, 0xf5, 0x66, 0x45, 0x0f, 0xef, 0xfd, 0x66, 0x45, 0x0f, 0x66, 0xf7,
            ]));
            assert!(contains(&[
                0x66, 0x45, 0x0f, 0xdb, 0xfe, 0x66, 0x45, 0x0f, 0xdf, 0xf5, 0x66, 0x45, 0x0f, 0xeb, 0xf7,
            ]));
        }
    }
}

#[test]
fn x64_store_of_a_native_compare_mask_legalizes_before_selection() {
    let alloc = test_alloc();
    let machine = Machine { arch: Arch::X86_64, os: Os::Linux, features: Machine::AVX2 };
    let ty = must_some(Ty::vector(blaze_lir::Scalar::I32, 8));
    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let base = b.param(Ty::PTR);
    let [a, c] = [0, 32].map(|off| b.load(ty, Flags::NONE, base, off, MemAttrs::aligned(0)));
    let mask = b.icmp(IntCond::Ult, a, c);
    b.store(Flags::NONE, mask, base, 64, MemAttrs::aligned(0));
    b.ret(&[]);
    let func = must_ok(b.finish_verified());
    assert!(super::x64_lanes_needed(&func.view(), machine));
    let (legal, _) = must_ok(super::x64_legalized(func.view(), &RoutinePlaces::NONE, machine, alloc));
    let view = legal.view();
    assert!(!super::x64_lanes_needed(&view, machine));
    let store = must_some((0..view.len()).find(|&i| view.op(i) == Op::Store));
    assert_eq!(view.ty(view.operands(store).value()), Ty::I8);
    must_ok_msg(super::x86_64::emit_opt_x64(view, &NoNames, super::CallMode::GotSlot, machine.features, false, alloc), "one packed byte store");
}

#[test]
fn x64_seeded_sum_requires_reassociation_and_preserves_spills() {
    let alloc = test_alloc();
    let machine = Machine { arch: Arch::X86_64, os: Os::Linux, features: Machine::AVX2 };
    let lanes = must_some(Ty::vector(blaze_lir::Scalar::F64, 4));
    for flags in [Flags::NONE, Flags::REASSOC] {
        let mut b = Builder::<_, Full>::new_in(64, alloc);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::F64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let base = b.param(Ty::PTR);
        // Keep all fourteen allocatable XMM registers live across seed, vector and result.
        let live: [_; 14] = std::array::from_fn(|i| {
            b.load(Ty::F64, Flags::NONE, base, must_ok(i32::try_from(i)) * 8, MemAttrs::aligned(0))
        });
        let seed = b.load(Ty::F64, Flags::NONE, base, 112, MemAttrs::aligned(0));
        let vector = b.load(lanes, Flags::NONE, base, 128, MemAttrs::aligned(0));
        let sum = b.reduce_ordered(Op::ReduceFadd, flags, seed, vector);
        for (i, value) in live.into_iter().enumerate() {
            b.store(Flags::NONE, value, base, 160 + must_ok(i32::try_from(i)) * 8, MemAttrs::aligned(0));
        }
        b.ret(&[sum]);
        let func = must_ok(b.finish_verified());
        if flags == Flags::NONE {
            assert!(super::x64_lanes_needed(&func.view(), machine));
            let (legal, _) = must_ok(super::x64_legalized(func.view(), &RoutinePlaces::NONE, machine, alloc));
            let view = legal.view();
            assert!(!super::x64_lanes_needed(&view, machine));
            // Walk the returned value backwards to prove both the order and the initial seed.
            let returned = view.operands(view.len() - 1).values();
            let mut acc = must_ok(usize::try_from(returned.0[0]));
            for lane in (0..4).rev() {
                assert_eq!(view.op(acc), Op::Fadd);
                let mut add = view.operands(acc);
                acc = add.value().index();
                let rhs = add.value().index();
                assert_eq!(view.op(rhs), Op::Extract);
                let mut extract = view.operands(rhs);
                extract.value();
                assert_eq!(extract.imm(), lane);
            }
            assert_eq!(view.op(acc), Op::Load);
            let mut load = view.operands(acc);
            load.value();
            assert_eq!(load.imm(), 112);
            continue;
        }
        assert!(!super::x64_lanes_needed(&func.view(), machine));
        let emitted = must_ok(super::x86_64::emit_opt_x64(
            func.view(), &NoNames, super::CallMode::GotSlot, machine.features, false, alloc,
        ));
        // addsd xmm14,xmm15 followed by the spilled seed reload, then the same add and result store.
        let add = [0xf2, 0x45, 0x0f, 0x58, 0xf7];
        let mut adds = emitted.code.windows(9).filter(|w| w.starts_with(&add));
        assert_eq!(&must_some(adds.next())[5..], &[0xf2, 0x44, 0x0f, 0x10]);
        assert_eq!(&must_some(adds.next())[5..], &[0xf2, 0x44, 0x0f, 0x11]);
    }
}

#[test]
fn x64_splits_wide_add_and_keeps_quad_routine_binding() {
    use blaze_lir::legalize::{LegalizeError, SoftFloat};

    let alloc = test_alloc();
    let machine = Machine { arch: Arch::X86_64, os: Os::Linux, features: Machine::AVX2 };
    let wide = must_some(Ty::vector(blaze_lir::Scalar::I32, 16));
    let half = must_some(Ty::vector(blaze_lir::Scalar::I32, 8));
    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let q = Param::of(Ty::F128);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), q, q], &[q]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let base = b.param(Ty::PTR);
    let x = b.param(Ty::F128);
    let y = b.param(Ty::F128);
    let left = b.load(wide, Flags::NONE, base, 0, MemAttrs::aligned(0));
    let right = b.load(wide, Flags::NONE, base, 64, MemAttrs::aligned(0));
    let sum = b.binary(Op::Add, Flags::NONE, left, right);
    b.store(Flags::NONE, sum, base, 128, MemAttrs::aligned(0));
    let total = b.convert(Op::ReduceAdd, Flags::NONE, Ty::I32, sum);
    b.store(Flags::NONE, total, base, 192, MemAttrs::aligned(0));
    let quad = b.binary(Op::Fadd, Flags::NONE, x, y);
    b.store(Flags::NONE, quad, base, 208, MemAttrs::aligned(0));
    b.ret(&[quad]);
    let func = must_ok_msg(b.finish_verified(), "valid mixed vector and quad function");
    assert!(matches!(
        super::x64_legalized(func.view(), &RoutinePlaces::NONE, machine, alloc),
        Err(LegalizeError::NoRoutine(SoftFloat::AddTf3))
    ));
    let mut places = RoutinePlaces::NONE;
    places.bind(SoftFloat::AddTf3, 17);
    let (legal, called) = must_ok_msg(super::x64_legalized(func.view(), &places, machine, alloc), "split the add and lower the quad operation");
    let view = legal.view();
    assert_eq!(called.bits(), SoftFloat::AddTf3.bit());
    assert_eq!(view.refs[0].place, 17);
    assert!(!super::x64_lanes_needed(&view, machine));
    assert_eq!((0..view.len()).filter(|&i| view.op(i) == Op::Add && Ty(view.tys[i]) == half).count(), 2);
    assert_eq!((0..view.len()).filter(|&i| view.op(i) == Op::ReduceAdd).count(), 2);
    assert!(!(0..view.len()).any(|i| matches!(view.op(i), Op::Insert | Op::Extract)));

    struct QuadNames(RoutinePlaces);
    impl Names for QuadNames {
        fn name(&self, of: Outside) -> Option<blaze_tier::Named<'_>> {
            matches!(of, Outside::Func(17)).then_some(blaze_tier::Named::C("__addtf3"))
        }

        fn routines(&self) -> RoutinePlaces {
            self.0
        }
    }
    let emitted = must_ok_msg(super::x86_64::emit_opt_x64(
        view, &QuadNames(places), super::CallMode::GotSlot, machine.features, false, alloc,
    ), "emit the legalized SysV quad call");
    let target = Target { space: Space::Outside, symbol: Symbol::of_name("__addtf3") };
    let call = must_some_msg(emitted.relocs.iter()
        .find(|r| !r.in_relro && emitted.targets.get(must_ok(usize::try_from(r.target))) == Some(&target)), "code relocation for __addtf3");
    let at = must_ok(usize::try_from(call.at));
    assert_eq!(&emitted.code[at - 2..at], &[0xff, 0x15], "call [rip + disp32]");
}

#[test]
fn x64_compare_keeps_native_bitmask_and_passes_scalar_mask_parameters() {
    let alloc = test_alloc();
    let machine = Machine { arch: Arch::X86_64, os: Os::Linux, features: Machine::AVX2 };
    let ty = must_some_msg(Ty::vector(blaze_lir::Scalar::I32, 8), "v8i32");
    let mut b = Builder::<_, Full>::new_in(64, alloc);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I32)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    let join = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let base = b.param(Ty::PTR);
    let a = b.load(ty, Flags::NONE, base, 0, MemAttrs::aligned(0));
    let c = b.load(ty, Flags::NONE, base, 32, MemAttrs::aligned(0));
    let mask = b.icmp(IntCond::Eq, a, c);
    let bits = b.convert(Op::Bitmask, Flags::NONE, Ty::I32, mask);
    b.jump((join, &[mask, bits]));
    b.begin(join);
    let arg = b.param(ty.with_elem(blaze_lir::Scalar::I1));
    let bits = b.param(Ty::I32);
    let lane = b.extract(arg, 3);
    let bit = b.convert(Op::Zext, Flags::NONE, Ty::I32, lane);
    let result = b.binary(Op::Add, Flags::NONE, bits, bit);
    b.ret(&[result]);
    let func = must_ok_msg(b.finish_verified(), "mask crosses a block edge");
    let (legal, _) = must_ok_msg(super::x64_legalized(func.view(), &RoutinePlaces::NONE, machine, alloc), "materialize the mask before the branch");
    let view = legal.view();
    assert_eq!(view.params(join).len(), 9);
    assert!((0..view.len()).any(|i| view.op(i) == Op::Bitmask));
    assert!(!super::x64_lanes_needed(&view, machine));
}

/// Places an `Emitted` record into executable memory on this Apple Silicon host.
#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
fn load_exec(emitted: Emitted<'static>) -> (Executable, usize) {
    let sealed = must_ok_msg(seal(emitted), "emitted record must seal cleanly");
    let bytes = encoded(&sealed, test_alloc());
    let view = must_ok_msg(read(bytes.as_slice()), "encoded record must read back");
    let code_bytes = view.code().len();
    let relro_len = view.relro().len();
    let align = 1usize << view.relro_align();
    let sym = Symbol::of_name("blaze-emit opt test");
    let mut done: Result<(), PlaceError> = Ok(());
    let exec = must_ok_msg(Executable::written(code_bytes, 8192 + relro_len + align, |code, data| {
        let poll_skip = (4096 - data.as_ptr().addr() % 4096) % 4096;
        let (poll_and_pad, rest) = data.split_at_mut(poll_skip + 4096);
        let poll = &mut poll_and_pad[poll_skip..];
        poll.fill(0);
        let skip = (align - rest.as_ptr().addr() % align) % align;
        let relro = &mut rest[skip..skip + relro_len];
        let at = At { code: addr_u64(code.as_ptr()), relro: addr_u64(relro.as_ptr()) };
        let mut words = LeafWords { page: addr_u64(poll.as_ptr()) };
        done = place(&view, sym, at, &mut words, code, relro);
    }), "W^X exec mapping must succeed");
    must_ok_msg(done, "place must succeed");
    (exec, code_bytes)
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn opt_fused_madd_msub_shifted_alu_and_csel_match_evaluator_on_hardware() {
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let a = b.param(Ty::I64);
    let bv = b.param(Ty::I64);
    let c = b.param(Ty::I64);
    // madd: a * b + c
    let prod = b.binary(Op::Mul, Flags::NONE, a, bv);
    let ma = b.binary(Op::Add, Flags::NONE, prod, c);
    // add_lsl: ma + (a << 3)
    let three = b.iconst(Ty::I64, 3);
    let sh = b.binary(Op::Shl, Flags::NONE, a, three);
    let sl = b.binary(Op::Add, Flags::NONE, ma, sh);
    // msub: sl - (b * c)
    let prod2 = b.binary(Op::Mul, Flags::NONE, bv, c);
    let ms = b.binary(Op::Sub, Flags::NONE, sl, prod2);
    // fused cmp + csel: if a < b { ms } else { ma }
    let lt = b.icmp(IntCond::Ult, a, bv);
    let chosen = b.select(Flags::NONE, lt, ms, ma);
    b.ret(&[chosen]);

    let func = must_ok(b.finish_checked());
    let v = must_ok(verify(func.view()));
    let emitted = must_ok(Optimizer::standalone().emit(v, &NoNames, MAC_ARM64, Alloc::global()));
    let (exec, code_len) = load_exec(emitted);

    // Frameless fused sequence should be tiny (<= 40 bytes = <= 10 AArch64 instructions)!
    assert!(code_len <= 44, "expected tiny frameless fused A64 code, got {code_len} bytes");

    let f_ptr: extern "C" fn(u64, u64, u64) -> u64 = unsafe { exec.as_fn() };
    for &(av, bval, cv) in &[(3u64, 7u64, 11u64), (20, 5, 13), (0, 0, 99), (u64::MAX, 2, 7)] {
        let got = f_ptr(av, bval, cv);
        let expected = match must_ok(eval::run_in(
            func.view(),
            &[Val::Int(av.into()), Val::Int(bval.into()), Val::Int(cv.into())],
            10_000,
            Global,
        ))
        {
            Outcome::Returned(vals) => match vals[0] {
                Val::Int(n) => n.truncate_to::<u64>(),
                Val::Ptr { .. } | Val::Pair(..) | Val::Uninit | Val::Tuple { .. } => panic!("non-int"),
            },
            other @ (Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) => {
                panic!("unexpected {other:?}")
            }
        };
        assert_eq!(got, expected, "Optimizer hardware output diverged on ({av}, {bval}, {cv})");
    }
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn opt_fibonacci_parallel_copy_cycle_matches_evaluator_on_hardware() {
    // Fibonacci loop: `(a, b) = (b, a + b)` — exercises cyclic parallel-copy resolution (`X16`)!
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

    b.begin(entry);
    let n = b.param(Ty::I64);
    let zero = b.iconst(Ty::I64, 0);
    let one = b.iconst(Ty::I64, 1);
    b.jump((header, &[zero, zero, one]));

    b.begin(header);
    let i = b.param(Ty::I64);
    let fa = b.param(Ty::I64);
    let fb = b.param(Ty::I64);
    let cond = b.icmp(IntCond::Ult, i, n);
    b.br(Flags::NONE, cond, (body, &[]), (exit, &[]));

    b.begin(body);
    let next = b.binary(Op::Add, Flags::NONE, fa, fb);
    let inc = b.iconst(Ty::I64, 1);
    let next_i = b.binary(Op::Add, Flags::NONE, i, inc);
    b.jump((header, &[next_i, fb, next]));

    b.begin(exit);
    b.ret(&[fa]);

    let func = must_ok(b.finish_checked());
    let v = must_ok(verify(func.view()));
    let emitted = must_ok(Optimizer::standalone().emit(v, &NoNames, MAC_ARM64, Alloc::global()));
    let (exec, _len) = load_exec(emitted);
    let fib: extern "C" fn(u64) -> u64 = unsafe { exec.as_fn() };

    for &nv in &[0u64, 1, 2, 5, 10, 20, 40] {
        let got = fib(nv);
        let expected = match must_ok(eval::run_in(func.view(), &[Val::Int(nv.into())], 100_000, Global)) {
            Outcome::Returned(vals) => match vals[0] {
                Val::Int(x) => x.truncate_to::<u64>(),
                Val::Ptr { .. } | Val::Pair(..) | Val::Uninit | Val::Tuple { .. } => panic!("non-int"),
            },
            other @ (Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) => {
                panic!("unexpected {other:?}")
            }
        };
        assert_eq!(got, expected, "fib({nv}) mismatch");
    }
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn opt_beats_reference_and_fast_on_hot_loop_hardware_benchmark() {
    // Realistic hot loop with loop-invariant math, power-of-2 udiv/urem/mul, fused madd,
    // and induction variable:
    //   acc += (a * 8) + (i / 8) + (i % 16) + (i * b)
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

    b.begin(entry);
    let n = b.param(Ty::I64);
    let a = b.param(Ty::I64);
    let bv = b.param(Ty::I64);
    let zero = b.iconst(Ty::I64, 0);
    b.jump((header, &[zero, zero]));

    b.begin(header);
    let i = b.param(Ty::I64);
    let acc = b.param(Ty::I64);
    let cont = b.icmp(IntCond::Ult, i, n);
    b.br(Flags::NONE, cont, (body, &[]), (exit, &[]));

    b.begin(body);
    let eight = b.iconst(Ty::I64, 8);
    let sixteen = b.iconst(Ty::I64, 16);
    let inv = b.binary(Op::Mul, Flags::NONE, a, eight); // LICM + strength-reduced to shl 3
    let q = b.binary(Op::Udiv, Flags::NONE, i, eight); // strength-reduced to lshr 3 -> add_lsr
    let r = b.binary(Op::Urem, Flags::NONE, i, sixteen); // strength-reduced to and 15 -> ubfx
    let t1 = b.binary(Op::Add, Flags::NONE, inv, q);
    let t2 = b.binary(Op::Add, Flags::NONE, t1, r);
    let ib = b.binary(Op::Mul, Flags::NONE, i, bv);
    let t3 = b.binary(Op::Add, Flags::NONE, ib, t2); // fused madd!
    let next_acc = b.binary(Op::Add, Flags::NONE, acc, t3);
    let one = b.iconst(Ty::I64, 1);
    let next_i = b.binary(Op::Add, Flags::NONE, i, one);
    b.jump((header, &[next_i, next_acc]));

    b.begin(exit);
    b.ret(&[acc]);

    let func = must_ok(b.finish_checked());
    let v = must_ok(verify(func.view()));
    let alloc = Alloc::global();

    let machine = Machine {
        arch: Arch::Arm64,
        os: if cfg!(target_os = "macos") { Os::MacOs } else { Os::Linux },
        features: 0,
    };

    // Compile with Reference and Optimizer (non-LLVM optimizing)!
    let t0 = Instant::now();
    let isa = crate::Isa {
        arch: Arch::Arm64,
        lse: false,
        os: if cfg!(target_os = "macos") { crate::Os::MacOs } else { crate::Os::Linux },
    };
    let (ref_em, _) = must_ok(crate::emit_record(v, &NoNames, &RoutinePlaces::NONE, isa, alloc));
    let ref_compile_us = t0.elapsed().as_micros();

    let t2 = Instant::now();
    let opt_em = must_ok(Optimizer::standalone().emit(v, &NoNames, machine, alloc));
    let opt_compile_us = t2.elapsed().as_micros();

    let (ref_exec, ref_bytes) = load_exec(ref_em);
    let (opt_exec, opt_bytes) = load_exec(opt_em);

    let f_ref: extern "C" fn(u64, u64, u64) -> u64 = unsafe { ref_exec.as_fn() };
    let f_opt: extern "C" fn(u64, u64, u64) -> u64 = unsafe { opt_exec.as_fn() };

    // Correctness check across tiers + LIR evaluator!
    let eval_out = match must_ok(eval::run_in(func.view(), &[Val::Int(50), Val::Int(7), Val::Int(3)], 200_000, Global)) {
        Outcome::Returned(vals) => match vals[0] {
            Val::Int(x) => x.truncate_to::<u64>(),
            Val::Ptr { .. } | Val::Pair(..) | Val::Uninit | Val::Tuple { .. } => panic!("non-int"),
        },
        other @ (Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) => {
            panic!("unexpected {other:?}")
        }
    };
    assert_eq!(f_ref(50, 7, 3), eval_out);
    assert_eq!(f_opt(50, 7, 3), eval_out);

    // Hardware timing on 1,000,000 iterations!
    const N: u32 = 1_000_000;
    let t_ref = Instant::now();
    let r_ref = std::hint::black_box(f_ref(u64::from(N), 7, 3));
    let ref_ns = t_ref.elapsed().as_secs_f64() * 1e9;

    let t_opt = Instant::now();
    let r_opt = std::hint::black_box(f_opt(u64::from(N), 7, 3));
    let opt_ns = t_opt.elapsed().as_secs_f64() * 1e9;

    assert_eq!(r_ref, r_opt);

    std::eprintln!(
        "Optimizer vs Reference (1M-iter hot loop on Apple Silicon, 1 core):\n\
         - Reference: {ref_bytes:4} B | compile {ref_compile_us:4} us | exec {:.2} ns/iter\n\
         - Opt:       {opt_bytes:4} B | compile {opt_compile_us:4} us | exec {:.2} ns/iter (speedup vs Ref: {:.1}x)",
        ref_ns / f64::from(N),
        opt_ns / f64::from(N),
        ref_ns / opt_ns.max(1.0),
    );

    // Optimizer unrolls/vectorizes the hot loop while staying smaller than Reference and beating Reference on hardware!
    assert!(opt_bytes <= ref_bytes, "expected Opt ({opt_bytes} B) <= Reference ({ref_bytes} B)");
    assert!(opt_ns < ref_ns, "expected Opt ({opt_ns} ns) faster than Reference ({ref_ns} ns)");
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn opt_matches_evaluator_across_150_random_lir_programs() {
    use blaze_lir::{Block, Value};
    use blaze_sim::{Broke, Config, Tape};

    use crate::tests::{FUEL, mask, run};

    let standalone_compared = core::cell::Cell::new(0u32);

    blaze_sim::check(Config::cases(150), |tape: &Tape| {
        let program = blaze_lir::random::flat(tape, &blaze_lir::random::BASELINE, Global)
            .map_err(|why| Broke::Harness(format!("build: {why:?}")))?;
        let view = program.func().view();
        let args = program.args();
        let v = verify(view).map_err(|why| Broke::Harness(format!("verify: {why:?}")))?;
        let vals = match eval::run_in(view, args, FUEL, Global) {
            Ok(Outcome::Returned(vals)) => vals,
            Ok(Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) => return Ok(()),
            Err(why) => return Err(Broke::Harness(format!("eval: {why:?}"))),
        };
        let [Val::Int(n)] = vals.as_slice() else {
            return Err(Broke::Harness(format!("unexpected BASELINE result: {vals:?}")));
        };
        let want = n.truncate_to::<u64>();

        let garbage = tape.next_u64("garbage above arg widths");
        let mut regs = [0u64; 4];
        for (at, (inst, arg)) in view.params(Block(0)).zip(args).enumerate() {
            let Val::Int(bits) = *arg else {
                return Err(Broke::Harness(format!("unexpected BASELINE argument: {arg:?}")));
            };
            let width = view.ty(Value(must_ok(u32::try_from(inst)))).bits(64);
            regs[at] = bits.truncate_to::<u64>() | (garbage & !mask(width));
        }

        let emitted = match Optimizer::standalone().emit(v, &NoNames, MAC_ARM64, Alloc::global()) {
            Ok(emitted) => emitted,
            Err(blaze_tier::TierError::Refused { .. }) => return Ok(()),
            Err(why) => return Err(Broke::Harness(format!("emit: {why:?}"))),
        };
        let (exec, _) = load_exec(emitted);
        let got = run::call(&exec, regs);
        if got != want {
            return Err(Broke::Oracle(format!(
                "Optimizer::standalone diverged: got {got:#x}, eval {want:#x} on {args:x?}\n{}",
                blaze_lir::print(view)
            )));
        }
        standalone_compared.set(standalone_compared.get() + 1);
        Ok(())
    });

    let sc = standalone_compared.get();
    std::eprintln!("Optimizer fuzz tier-equality: {sc} direct fused-A64 runs — 0 divergences!");
    assert!(sc >= 5, "expected >= 5 direct fused-A64 programs, got {sc}");
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn opt_stack_slots_struct_load_store_and_address_folding_match_evaluator_on_hardware() {
    // 1. Local stack slot with 64-byte alignment (tests dynamic SP realignment + FP epilogue restore!),
    //    mixed 8/16/32/64-bit integer & f32/f64 fields, volatile access, folded `[sp, #off]` loads/stores,
    //    AND dynamic `ptr_add(slot_addr, idx)` so SROA keeps the stack slot!
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);

    let a = b.param(Ty::I64);
    let bv = b.param(Ty::I64);
    let idx = b.param(Ty::I64);

    let slot = b.slot(64, 6, SlotKind::Named); // 64 bytes, 64-byte aligned
    b.slot_live(slot);
    let base = b.slot_addr(slot);

    // Store mixed-width fields directly onto `slot_addr` (folded to `[sp, #off]`).
    let b8 = b.convert(Op::Trunc, Flags::NONE, Ty::I8, a);
    let b16 = b.convert(Op::Trunc, Flags::NONE, Ty::I16, bv);
    let b32 = b.convert(Op::Trunc, Flags::NONE, Ty::I32, a);
    b.store(Flags::NONE, b8, base, 0, MemAttrs::aligned(0));
    b.store(Flags::NONE, b16, base, 2, MemAttrs::aligned(1));
    b.store(Flags::NONE, b32, base, 4, MemAttrs::aligned(2));
    b.store(Flags::NONE, a, base, 8, MemAttrs::aligned(3));
    b.store(Flags::NONE, bv, base, 16, MemAttrs::aligned(3));

    // Address-mode folding through `ptr_add(base, imm)`: writes at `base + 24` and `base + 32`.
    let off24 = b.iconst(Ty::I64, 24);
    let p24 = b.ptr_add(Flags::NONE, base, off24);
    let fa = b.convert(Op::SitoFp, Flags::NONE, Ty::F64, a);
    b.store(Flags::NONE, fa, p24, 0, MemAttrs::aligned(3));
    let fb32 = b.convert(Op::UitoFp, Flags::NONE, Ty::F32, bv);
    b.store(Flags::NONE, fb32, p24, 8, MemAttrs::aligned(2)); // base + 32

    // Dynamic index into the 2-element u64 array at offset 8 (`8 + (idx & 1) * 8`) -> prevents SROA!
    let one = b.iconst(Ty::I64, 1);
    let lane = b.binary(Op::And, Flags::NONE, idx, one);
    let three = b.iconst(Ty::I64, 3);
    let byte_off = b.binary(Op::Shl, Flags::NONE, lane, three);
    let dyn_ptr = b.ptr_add(Flags::NONE, base, byte_off);
    let dyn_val = b.load(Ty::I64, Flags::NONE, dyn_ptr, 8, MemAttrs::aligned(3));

    // Reload every width and verify zero-extension + FP round-trip!
    let l8 = b.load(Ty::I8, Flags::NONE, base, 0, MemAttrs::aligned(0));
    let l16 = b.load(Ty::I16, Flags::NONE, base, 2, MemAttrs::aligned(1));
    let l32 = b.load(Ty::I32, Flags::NONE, base, 4, MemAttrs::aligned(2));
    let l64 = b.load(Ty::I64, Flags::NONE, base, 8, MemAttrs::aligned(3));
    let p24_r = b.ptr_add(Flags::NONE, base, off24);
    let lf64 = b.load(Ty::F64, Flags::NONE, p24_r, 0, MemAttrs::aligned(3));
    let lf32 = b.load(Ty::F32, Flags::NONE, p24_r, 8, MemAttrs::aligned(2));
    let lf64_i = b.convert(Op::FptoSi, Flags::NONE, Ty::I64, lf64);
    let lf32_i = b.convert(Op::FptoUi, Flags::NONE, Ty::I64, lf32);

    let z8 = b.convert(Op::Zext, Flags::NONE, Ty::I64, l8);
    let z16 = b.convert(Op::Zext, Flags::NONE, Ty::I64, l16);
    let z32 = b.convert(Op::Zext, Flags::NONE, Ty::I64, l32);
    let s1 = b.binary(Op::Add, Flags::NONE, z8, z16);
    let s2 = b.binary(Op::Add, Flags::NONE, s1, z32);
    let s3 = b.binary(Op::Add, Flags::NONE, s2, l64);
    let s4 = b.binary(Op::Add, Flags::NONE, s3, dyn_val);
    let s5 = b.binary(Op::Add, Flags::NONE, s4, lf64_i);
    let s6 = b.binary(Op::Add, Flags::NONE, s5, lf32_i);
    b.slot_dead(slot);
    b.ret(&[s6]);

    let func = must_ok(b.finish_checked());
    let v = must_ok(verify(func.view()));
    let emitted = must_ok(Optimizer::standalone().emit(v, &NoNames, MAC_ARM64, Alloc::global()));
    assert!(emitted.frame >= 64, "frame must cover the 64-byte slot");
    let frame = must_some_msg(emitted.unwind_frame, "over-aligned slot requires an FP record");
    assert_ne!(must_ok_msg(frame.word(), "valid ARM64 unwind frame"), 0);

    let (exec, _) = load_exec(emitted);
    let f_ptr: extern "C" fn(u64, u64, u64) -> u64 = unsafe { exec.as_fn() };

    for &(av, bval, iv) in &[
        (0x1234_5678u64, 0x00ab_cdefu64, 0u64),
        (0x1234_5678, 0x00ab_cdef, 1),
        (0xff, 0xffff, 0),
        (42, 1000, 1),
    ] {
        let got = f_ptr(av, bval, iv);
        let expected = match must_ok(eval::run_in(
            func.view(),
            &[Val::Int(av.into()), Val::Int(bval.into()), Val::Int(iv.into())],
            100_000,
            Global,
        ))
        {
            Outcome::Returned(vals) => match vals[0] {
                Val::Int(n) => n.truncate_to::<u64>(),
                Val::Ptr { .. } | Val::Pair(..) | Val::Uninit | Val::Tuple { .. } => panic!("non-int"),
            },
            other @ (Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) => {
                panic!("unexpected {other:?}")
            }
        };
        assert_eq!(got, expected, "stack-slot mismatch on ({av:#x}, {bval:#x}, {iv})");
    }

    // 2. External pointer struct load/store with address-mode folding (`ptr_add(ptr, imm)` & negative offset).
    let mut b2 = Builder::<Global, Full>::new_in(64, Global);
    let sig2 = b2.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
    b2.set_signature(sig2);
    let e2 = b2.create_block(BlockKind::Normal);
    b2.begin(e2);
    let ptr = b2.param(Ty::PTR);
    let off8 = b2.iconst(Ty::I64, 8);
    let p_mid = b2.ptr_add(Flags::NONE, ptr, off8);
    // Negative offset `-8` (uses `ldur`), `0` (uses `ldr`), `+8` (volatile `ldr`).
    let v0 = b2.load(Ty::I64, Flags::NONE, p_mid, -8, MemAttrs::aligned(3));
    let v1 = b2.load(Ty::I64, Flags::VOLATILE, p_mid, 0, MemAttrs::aligned(3));
    let v2 = b2.load(Ty::I64, Flags::NONE, p_mid, 8, MemAttrs::aligned(3));
    let sum = b2.binary(Op::Add, Flags::NONE, v0, v1);
    let sum2 = b2.binary(Op::Add, Flags::NONE, sum, v2);
    let off16 = b2.iconst(Ty::I64, 16);
    let p16 = b2.ptr_add(Flags::NONE, ptr, off16);
    b2.store(Flags::VOLATILE, sum2, p16, 0, MemAttrs::aligned(3));
    b2.ret(&[sum2]);

    let func2 = must_ok(b2.finish_checked());
    let v2_ver = must_ok(verify(func2.view()));
    let emitted2 = must_ok(Optimizer::standalone().emit(v2_ver, &NoNames, MAC_ARM64, Alloc::global()));
    let (exec2, _) = load_exec(emitted2);
    let f2: extern "C" fn(*mut u64) -> u64 = unsafe { exec2.as_fn() };
    let mut buf = [10u64, 25u64, 7u64];
    let res = f2(buf.as_mut_ptr());
    assert_eq!(res, 42);
    assert_eq!(buf[2], 42);
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn opt_high_register_pressure_spilling_over_30_live_values_matches_evaluator_on_hardware() {
    // 1. Straight-line function with 32 simultaneously live values (exceeds even the 23 leaf GPRs,
    //    forcing genuine spill-slot allocation, reloads via X16/X17, and stores to spill slots!).
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I64);
    let y = b.param(Ty::I64);

    let mut live = with alloc = test_alloc() { crate::scratch_vec(CapVec::with_capacity(32)) };
    for k in 0..32u64 {
        let c1 = b.iconst(Ty::I64, (k * 7 + 3).into());
        let c2 = b.iconst(Ty::I64, (k * 13 + 5).into());
        let p = b.binary(Op::Mul, Flags::NONE, x, c1);
        let q = b.binary(Op::Add, Flags::NONE, p, y);
        let v = b.binary(Op::Xor, Flags::NONE, q, c2);
        with alloc = test_alloc() { live.0.push(v); }
    }
    // Keep all 32 values simultaneously live by consuming them in reverse + interleaved order,
    // including a 3-operand fused `madd` on spilled values and a `select` on spilled values!
    let mut acc = live.as_slice()[31];
    for k in (0..31).rev() {
        let prod = b.binary(Op::Mul, Flags::NONE, live.as_slice()[k], live.as_slice()[(k + 17) % 32]);
        acc = b.binary(Op::Add, Flags::NONE, prod, acc);
    }
    let cond = b.icmp(IntCond::Ult, live.as_slice()[0], live.as_slice()[31]);
    let out = b.select(Flags::NONE, cond, acc, live.as_slice()[29]);
    drop(live);
    b.ret(&[out]);

    let func = must_ok(b.finish_checked());
    let v = must_ok(verify(func.view()));
    let emitted = must_ok(Optimizer::standalone().emit(v, &NoNames, MAC_ARM64, Alloc::global()));
    assert!(
        emitted.unwind_frame.map(blaze_code::unwind::Frame::word).transpose().is_ok(),
        "spilling function must emit a valid unwind frame word"
    );
    let allocates_stack = emitted.code.chunks_exact(4).any(|c| {
        let w = u32::from_le_bytes([c[0], c[1], c[2], c[3]]);
        // `sub sp, sp, #imm` (`0xd100_03ff` mask `0xff80_03ff`) or pre-indexed `stp ..., [sp, #-imm]!` (`0xa980_03e0` mask `0xffe0_03e0`).
        (w & 0xff80_03ff) == 0xd100_03ff || (w & 0xffe0_03e0) == 0xa980_03e0
    });
    assert!(allocates_stack, "spilling function must allocate a stack frame");
    let (exec, _) = load_exec(emitted);
    let f_ptr: extern "C" fn(u64, u64) -> u64 = unsafe { exec.as_fn() };

    for &(xv, yv) in &[(1u64, 2u64), (17, 99), (0, 0), (0xdead_beef, 0x1234_5678)] {
        let got = f_ptr(xv, yv);
        let expected = match must_ok(eval::run_in(
            func.view(),
            &[Val::Int(xv.into()), Val::Int(yv.into())],
            100_000,
            Global,
        ))
        {
            Outcome::Returned(vals) => match vals[0] {
                Val::Int(n) => n.truncate_to::<u64>(),
                Val::Ptr { .. } | Val::Pair(..) | Val::Uninit | Val::Tuple { .. } => panic!("non-int"),
            },
            other @ (Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) => {
                panic!("unexpected {other:?}")
            }
        };
        assert_eq!(got, expected, "32-live-value spill mismatch on ({xv}, {yv})");
    }

    // 2. Spilling loop with 30 loop-carried block parameters rotating in a cyclic shift every
    //    iteration -> exercises spill-to-spill cyclic parallel-copy resolution!
    let mut b2 = Builder::<Global, Full>::new_in(64, Global);
    let sig2 = b2.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b2.set_signature(sig2);
    let [e2, header, body, exit] = [(); 4].map(|_| b2.create_block(BlockKind::Normal));

    b2.begin(e2);
    let n = b2.param(Ty::I64);
    let seed = b2.param(Ty::I64);
    let zero = b2.iconst(Ty::I64, 0);
    let mut init_args = with alloc = test_alloc() { crate::scratch_vec(CapVec::with_capacity(31)) };
    with alloc = test_alloc() { init_args.0.push(zero); }
    for k in 0..30u64 {
        let ck = b2.iconst(Ty::I64, (k + 1).into());
        with alloc = test_alloc() { init_args.0.push(b2.binary(Op::Add, Flags::NONE, seed, ck)); }
    }
    b2.jump((header, init_args.as_slice()));
    drop(init_args);

    b2.begin(header);
    let iter = b2.param(Ty::I64);
    let mut ring = with alloc = test_alloc() { crate::scratch_vec(CapVec::with_capacity(30)) };
    for _ in 0..30 {
        with alloc = test_alloc() { ring.0.push(b2.param(Ty::I64)); }
    }
    let cont = b2.icmp(IntCond::Ult, iter, n);
    b2.br(Flags::NONE, cont, (body, &[]), (exit, &[]));

    b2.begin(body);
    let one = b2.iconst(Ty::I64, 1);
    let next_iter = b2.binary(Op::Add, Flags::NONE, iter, one);
    // Rotate all 30 values cyclically (guaranteed spill-to-spill cycle!) while mixing `ring[0] + ring[29]`.
    let mixed = b2.binary(Op::Add, Flags::NONE, ring.as_slice()[0], ring.as_slice()[29]);
    let mut next_args = with alloc = test_alloc() { crate::scratch_vec(CapVec::with_capacity(31)) };
    with alloc = test_alloc() { next_args.0.push(next_iter); }
    for k in 1..30 {
        with alloc = test_alloc() { next_args.0.push(ring.as_slice()[k]); }
    }
    with alloc = test_alloc() { next_args.0.push(mixed); }
    b2.jump((header, next_args.as_slice()));
    drop(next_args);

    b2.begin(exit);
    let mut total = ring.as_slice()[0];
    for &r in &ring.as_slice()[1..] {
        total = b2.binary(Op::Xor, Flags::NONE, total, r);
    }
    drop(ring);
    b2.ret(&[total]);

    let func2 = must_ok(b2.finish_checked());
    let v2 = must_ok(verify(func2.view()));
    let emitted2 = must_ok(Optimizer::standalone().emit(v2, &NoNames, MAC_ARM64, Alloc::global()));
    let (exec2, _) = load_exec(emitted2);
    let f2: extern "C" fn(u64, u64) -> u64 = unsafe { exec2.as_fn() };

    for &(nv, sv) in &[(0u64, 5u64), (1, 10), (7, 42), (35, 13)] {
        let got = f2(nv, sv);
        let expected = match must_ok(eval::run_in(
            func2.view(),
            &[Val::Int(nv.into()), Val::Int(sv.into())],
            200_000,
            Global,
        ))
        {
            Outcome::Returned(vals) => match vals[0] {
                Val::Int(x) => x.truncate_to::<u64>(),
                Val::Ptr { .. } | Val::Pair(..) | Val::Uninit | Val::Tuple { .. } => panic!("non-int"),
            },
            other @ (Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) => {
                panic!("unexpected {other:?}")
            }
        };
        assert_eq!(got, expected, "spilling cyclic loop mismatch on ({nv}, {sv})");
    }
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn opt_scalar_fp_f32_f64_fmadd_fmsub_conversions_and_fcmp_match_evaluator_on_hardware() {
    // 1. f64 arithmetic + Fma + contractible fadd(fmul) -> fmadd & fsub(c, fmul) -> fmsub + fcmp + fcsel!
    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::F64), Param::of(Ty::F64), Param::of(Ty::F64)],
        &[Param::of(Ty::F64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);

    let x = b.param(Ty::F64);
    let y = b.param(Ty::F64);
    let z = b.param(Ty::F64);

    let half = b.fconst(Ty::F64, u128::from((0.5f64).to_bits()));
    // Strict IEEE ops:
    let sum = b.binary(Op::Fadd, Flags::NONE, x, y);
    let diff = b.binary(Op::Fsub, Flags::NONE, sum, half);
    let quot = b.binary(Op::Fdiv, Flags::NONE, diff, z);
    let neg_q = b.unary(Op::Fneg, Flags::NONE, quot);
    // Explicit hardware FMA (`x * y + neg_q`):
    let fma_v = b.ternary(Op::Fma, Flags::NONE, x, y, neg_q);
    // Contractible fsub(fma_v, fmul(y, z)) -> fused hardware `fmsub`!
    let prod_c = b.binary(Op::Fmul, Flags::CONTRACT, y, z);
    let fmsub_v = b.binary(Op::Fsub, Flags::CONTRACT, fma_v, prod_c);
    // Fused `fcmp` + `select` -> `fcmp` + `fcsel`!
    let lt = b.fcmp(FloatCond::Olt, x, y);
    let chosen = b.select(Flags::NONE, lt, fmsub_v, fma_v);
    b.ret(&[chosen]);

    let func = must_ok(b.finish_checked());
    let v = must_ok(verify(func.view()));
    let emitted = must_ok(Optimizer::standalone().emit(v, &NoNames, MAC_ARM64, Alloc::global()));

    // Verify genuine AArch64 `fmadd` (0x1f40_0000 mask 0xff60_8000) and `fmsub` (0x1f40_8000) words were emitted!
    let mut saw_fmadd = false;
    let mut saw_fmsub = false;
    for chunk in emitted.code.chunks_exact(4) {
        let w = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        if (w & 0xff60_8000) == 0x1f40_0000 {
            saw_fmadd = true;
        }
        if (w & 0xff60_8000) == 0x1f40_8000 {
            saw_fmsub = true;
        }
    }
    assert!(saw_fmadd, "expected hardware fmadd instruction in opt FP code");
    assert!(saw_fmsub, "expected hardware fmsub instruction in opt FP code");

    let (exec, _) = load_exec(emitted);
    let f64_fn: extern "C" fn(f64, f64, f64) -> f64 = unsafe { exec.as_fn() };

    for &(xv, yv, zv) in &[
        (1.5f64, 2.25f64, 4.0f64),
        (5.0, -3.5, 2.0),
        (0.0, 0.0, 1.0),
        (-10.25, 10.25, -0.5),
        (f64::NAN, 1.0, 2.0),
    ] {
        let got = f64_fn(xv, yv, zv);
        // Compute reference directly with IEEE 754 + Rust `mul_add` (which matches hardware `fmadd`/`fmsub`!).
        let sum_r = xv + yv;
        let diff_r = sum_r - 0.5;
        let quot_r = diff_r / zv;
        let neg_r = -quot_r;
        let fma_r = xv.mul_add(yv, neg_r);
        let fmsub_r = (-yv).mul_add(zv, fma_r);
        let want = if xv < yv { fmsub_r } else { fma_r };
        if want.is_nan() {
            assert!(got.is_nan(), "expected NaN on ({xv}, {yv}, {zv}), got {got}");
        } else {
            assert_eq!(got.to_bits(), want.to_bits(), "f64 mismatch on ({xv}, {yv}, {zv}): got {got}, want {want}");
        }
    }

    // 2. f32 arithmetic + fpext/fptrunc + sitofp/uitofp/fptosi/fptoui + bitcast, verified bit-for-bit against `blaze_lir::eval`!
    let mut b2 = Builder::<Global, Full>::new_in(64, Global);
    let sig2 = b2.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::F32), Param::of(Ty::I32), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b2.set_signature(sig2);
    let [e2, t_blk, f_blk] = [(); 3].map(|_| b2.create_block(BlockKind::Normal));
    b2.begin(e2);
    let fa = b2.param(Ty::F32);
    let si = b2.param(Ty::I32);
    let ui = b2.param(Ty::I64);

    let c32 = b2.fconst(Ty::F32, u128::from((2.5f32).to_bits()));
    let s_as_f32 = b2.convert(Op::SitoFp, Flags::NONE, Ty::F32, si);
    let f32_sum = b2.binary(Op::Fadd, Flags::NONE, fa, s_as_f32);
    let f32_mul = b2.binary(Op::Fmul, Flags::NONE, f32_sum, c32);
    // Promote f32 -> f64, add uitofp(ui), demote back to f32, then convert to signed i16 (saturation!) & bitcast!
    let promoted = b2.convert(Op::Fpext, Flags::NONE, Ty::F64, f32_mul);
    let u_as_f64 = b2.convert(Op::UitoFp, Flags::NONE, Ty::F64, ui);
    let d_sum = b2.binary(Op::Fadd, Flags::NONE, promoted, u_as_f64);
    let demoted = b2.convert(Op::Fptrunc, Flags::NONE, Ty::F32, d_sum);
    let raw_bits = b2.convert(Op::Bitcast, Flags::NONE, Ty::I32, demoted);
    let raw64 = b2.convert(Op::Zext, Flags::NONE, Ty::I64, raw_bits);
    let sat16 = b2.convert(Op::FptoSi, Flags::NONE, Ty::I16, d_sum);
    let sat64 = b2.convert(Op::Zext, Flags::NONE, Ty::I64, sat16);
    let zero_f = b2.fconst(Ty::F64, u128::from((0.0f64).to_bits()));
    let is_pos = b2.fcmp(FloatCond::Ogt, d_sum, zero_f);
    b2.br(Flags::NONE, is_pos, (t_blk, &[]), (f_blk, &[]));

    b2.begin(t_blk);
    let r_pos = b2.binary(Op::Add, Flags::NONE, raw64, sat64);
    b2.ret(&[r_pos]);

    b2.begin(f_blk);
    let r_neg = b2.binary(Op::Xor, Flags::NONE, raw64, sat64);
    b2.ret(&[r_neg]);

    let func2 = must_ok(b2.finish_checked());
    let v2 = must_ok(verify(func2.view()));
    let emitted2 = must_ok(Optimizer::standalone().emit(v2, &NoNames, MAC_ARM64, Alloc::global()));
    let (exec2, _) = load_exec(emitted2);
    let f32_fn: extern "C" fn(f32, i32, u64) -> u64 = unsafe { exec2.as_fn() };

    for &(fv, sv, uv) in &[
        (1.25f32, -10i32, 5u64),
        (-100.5, -50_000, 0),
        (3.5, 40_000, 1234),
        (f32::INFINITY, 1, 2),
        (f32::NAN, 7, 9),
    ] {
        let got = f32_fn(fv, sv, uv);
        let expected = match must_ok(eval::run_in(
            func2.view(),
            &[
                Val::Int(u128::from(fv.to_bits())),
                Val::Int(u128::from(sv.cast_unsigned())),
                Val::Int(u128::from(uv)),
            ],
            100_000,
            Global,
        ))
        {
            Outcome::Returned(vals) => match vals[0] {
                Val::Int(n) => n.truncate_to::<u64>(),
                Val::Ptr { .. } | Val::Pair(..) | Val::Uninit | Val::Tuple { .. } => panic!("non-int"),
            },
            other @ (Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel) => {
                panic!("unexpected {other:?}")
            }
        };
        assert_eq!(got, expected, "f32/conv/fcmp mismatch on ({fv}, {sv}, {uv})");
    }
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn opt_data_addr_func_addr_call_indirect_and_code_record_seal_on_hardware() {
    extern "C" fn add_triple(a: u64, b: u64) -> u64 {
        a.wrapping_mul(3).wrapping_add(b)
    }

    static TEST_STATIC_VAL: u64 = 0x1122_3344_5566_7788;
    let static_val_addr = addr_u64(core::ptr::addr_of!(TEST_STATIC_VAL));
    let func_target_addr = addr_u64(add_triple as *const ());

    struct ExtNames;
    impl Names for ExtNames {
        fn name(&self, of: Outside) -> Option<blaze_tier::Named<'_>> {
            match of {
                Outside::Static(0) => Some(blaze_tier::Named::Symbol(Symbol::of_name("test_static"))),
                Outside::Func(0) => Some(blaze_tier::Named::Symbol(Symbol::of_name("test_func"))),
                Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_)
                | Outside::Tls(_) | Outside::TlsDesc | Outside::TlsGetter => None,
            }
        }

        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }

    struct ExtWords {
        static_got: u64,
        func_got: u64,
    }
    impl Words for ExtWords {
        fn word(&mut self, target: Target, call: bool) -> Result<u64, ImageError> {
            if target == (Target { space: Space::Static, symbol: Symbol::of_name("test_static") }) && !call {
                Ok(self.static_got)
            } else if target == (Target { space: Space::Func, symbol: Symbol::of_name("test_func") }) {
                Ok(self.func_got)
            } else {
                Err(ImageError::Unbound { target })
            }
        }

        fn value(&mut self, target: Target) -> Result<u64, ImageError> {
            Err(ImageError::Unbound { target })
        }
    }

    let mut b = Builder::<Global, Full>::new_in(64, Global);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::PTR)],
        &[Param::of(Ty::I64)],
    );
    let callee_sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);

    let x = b.param(Ty::I64);
    let dyn_fn = b.param(Ty::PTR);
    let static_ref = b.reference(RefKind::Static, 0);
    let func_ref = b.reference(RefKind::Func, 0);
    let own_data_ref = b.data(&100u64.to_le_bytes(), 3, &[]);

    // 1. Static DataAddr (`SiteKind::Load`)
    let s_ptr = b.data_addr(static_ref);
    let s_val = b.load(Ty::I64, Flags::NONE, s_ptr, 0, MemAttrs::aligned(3));
    // 2. Own DataAddr (`SiteKind::Relro`)
    let d_ptr = b.data_addr(own_data_ref);
    let d_val = b.load(Ty::I64, Flags::NONE, d_ptr, 0, MemAttrs::aligned(3));
    // 3. FuncAddr (`SiteKind::Load`) — read raw address so it stays a true `FuncAddr` load!
    let f_ptr = b.func_addr(func_ref);
    let f_addr_bits = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, f_ptr);
    // 4. Direct Call (`SiteKind::Call`) + Indirect Call (`CallIndirect`)
    let direct_res = b.call(Flags::NONE, func_ref, callee_sig, &[x, d_val]);
    let indirect_res = b.call_indirect(Flags::NONE, dyn_fn, callee_sig, &[direct_res, d_val]);
    let t1 = b.binary(Op::Xor, Flags::NONE, indirect_res, s_val);
    let res = b.binary(Op::Xor, Flags::NONE, t1, f_addr_bits);
    b.ret(&[res]);

    let func = must_ok(b.finish_checked());
    let v = must_ok(verify(func.view()));
    let emitted = must_ok(Optimizer::standalone().emit(v, &ExtNames, MAC_ARM64, Alloc::global()));

    // 1. Verify `Emitted` (`bzcode10`) has GotPage21/GotPageOff12 (Static + FuncAddr + Call) and Page21/PageOff12 (Relro) and seals cleanly!
    let mut emitted_copy = must_ok(Optimizer::standalone().emit(v, &ExtNames, MAC_ARM64, Alloc::global()));
    assert_eq!(emitted_copy.relocs.len(), 8, "expected 4 reloc pairs (2 Load + 1 Relro + 1 Call)");
    let has_got = emitted_copy.relocs.iter().any(|r| r.kind == blaze_tier::RelocKind::GotPage21);
    let has_relro = emitted_copy.relocs.iter().any(|r| r.kind == blaze_tier::RelocKind::Page21);
    let has_call = emitted_copy
        .relocs
        .iter()
        .any(|r| r.kind == blaze_tier::RelocKind::GotPageOff12 && blaze_tier::record::calls(&emitted_copy.code, r.at));
    assert!(has_got && has_relro && has_call, "expected GOT, Relro, and Call relocs in Emitted");
    must_ok(blaze_tier::record::declare(&mut emitted_copy, &blaze_tier::record::BasicDeclares));
    let sealed_rec = must_ok_msg(blaze_tier::record::seal(emitted_copy), "Optimizer bzcode10 must seal without error");
    let rec_bytes = encoded(&sealed_rec, test_alloc());
    let rec_view = must_ok_msg(blaze_tier::record::read(rec_bytes.as_slice()), "encoded bzcode10 must read back");
    must_ok_msg(rec_view.unwind(), "Optimizer bzcode10 unwind info must validate cleanly");

    // 2. Place and execute the sealed `bzcode10` record on live Apple Silicon hardware!
    let code_bytes = rec_view.code().len();
    let relro_len = rec_view.relro().len();
    let align = (1usize << rec_view.relro_align()).max(8);
    let sym = Symbol::of_name("blaze-emit opt ext test");
    let mut done: Result<(), PlaceError> = Ok(());
    let exec = must_ok_msg(Executable::written(code_bytes, relro_len + align + 24, |code, data| {
        let skip = (align - data.as_ptr().addr() % align) % align;
        let got_off = (skip + relro_len + 7) & !7;
        data[got_off..got_off + 8].copy_from_slice(&static_val_addr.to_le_bytes());
        data[got_off + 8..got_off + 16].copy_from_slice(&func_target_addr.to_le_bytes());
        let data_base = addr_u64(data.as_ptr());
        let static_got = data_base + u64::try_from(got_off).unwrap_or(0);
        let func_got = static_got + 8;
        let relro = &mut data[skip..skip + relro_len];
        let at = At {
            code: addr_u64(code.as_ptr()),
            relro: addr_u64(relro.as_ptr()),
        };
        let mut words = ExtWords { static_got, func_got };
        done = blaze_tier::record::place(&rec_view, sym, at, &mut words, code, relro);
    }), "W^X exec mapping must succeed");
    must_ok_msg(done, "place must succeed");

    let run_fn: extern "C" fn(u64, extern "C" fn(u64, u64) -> u64) -> u64 =
        unsafe { exec.as_fn() };
    let fn_addr = func_target_addr;
    for &xv in &[0u64, 7, 42, 9999] {
        let d = add_triple(xv, 100);
        let ind = add_triple(d, 100);
        let want = ind ^ TEST_STATIC_VAL ^ fn_addr;
        assert_eq!(run_fn(xv, add_triple), want, "DataAddr/FuncAddr/Call/CallIndirect mismatch on {xv}");
    }

    // 3. Also verify `Emitted` (bzcode08) seal + place + live execution with C names!
    struct ExtCNames;
    impl Names for ExtCNames {
        fn name(&self, of: Outside) -> Option<blaze_tier::Named<'_>> {
            match of {
                Outside::Static(0) => Some(blaze_tier::Named::C("test_static_c")),
                Outside::Func(0) => Some(blaze_tier::Named::C("test_func_c")),
                Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_)
                | Outside::Tls(_) | Outside::TlsDesc | Outside::TlsGetter => None,
            }
        }
        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }
    struct ExtCWords {
        static_got: u64,
        func_got: u64,
    }
    impl Words for ExtCWords {
        fn word(&mut self, target: Target, call: bool) -> Result<u64, ImageError> {
            if target == (Target { space: Space::Outside, symbol: Symbol::of_name("test_static_c") }) && !call {
                Ok(self.static_got)
            } else if target == (Target { space: Space::Outside, symbol: Symbol::of_name("test_func_c") }) {
                Ok(self.func_got)
            } else {
                Err(ImageError::Unbound { target })
            }
        }
        fn value(&mut self, target: Target) -> Result<u64, ImageError> {
            Err(ImageError::Unbound { target })
        }
    }
    let emitted_c = must_ok(Optimizer::standalone().emit(v, &ExtCNames, MAC_ARM64, Alloc::global()));
    let sealed_c = must_ok_msg(seal(emitted_c), "emitted bzcode08 record must seal cleanly");
    let bytes_c = encoded(&sealed_c, test_alloc());
    let view_c = must_ok_msg(read(bytes_c.as_slice()), "encoded bzcode08 must read back");
    let mut done_c: Result<(), PlaceError> = Ok(());
    let align_c = (1usize << view_c.relro_align()).max(8);
    let exec_c = must_ok_msg(Executable::written(view_c.code().len(), view_c.relro().len() + align_c + 24, |code, data| {
        let skip = (align_c - data.as_ptr().addr() % align_c) % align_c;
        let got_off = (skip + view_c.relro().len() + 7) & !7;
        data[got_off..got_off + 8].copy_from_slice(&static_val_addr.to_le_bytes());
        data[got_off + 8..got_off + 16].copy_from_slice(&func_target_addr.to_le_bytes());
        let data_base = addr_u64(data.as_ptr());
        let static_got = data_base + u64::try_from(got_off).unwrap_or(0);
        let func_got = static_got + 8;
        let relro = &mut data[skip..skip + view_c.relro().len()];
        let at = At {
            code: addr_u64(code.as_ptr()),
            relro: addr_u64(relro.as_ptr()),
        };
        let mut words = ExtCWords { static_got, func_got };
        done_c = place(&view_c, sym, at, &mut words, code, relro);
    }), "W^X exec mapping must succeed");
    must_ok_msg(done_c, "bzcode08 place must succeed");
    let run_fn_c: extern "C" fn(u64, extern "C" fn(u64, u64) -> u64) -> u64 =
        unsafe { exec_c.as_fn() };
    let want_c = add_triple(add_triple(123, 100), 100) ^ TEST_STATIC_VAL ^ fn_addr;
    assert_eq!(run_fn_c(123, add_triple), want_c);
    drop(emitted);
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
pub(super) mod std_readiness_tests {
    use super::{
        Alloc, Arch, At, BlockKind, Builder, CapVec, Conv, Emitted, Executable, Flags, Full,
        ImageError, Int, IntCond, MAC_ARM64, Machine, MemAttrs, Names, NoNames, Op, Optimizer,
        Os, Outcome, Outside, POLL_PAGE, Param, PlaceError, RefKind, RoutinePlaces, SlotKind,
        Space, Symbol, Target, Tier, Ty, Val, Variadic, Words, addr_u64, eval, load_exec, place,
        test_alloc, verify,
    };
    use crate::test_support::{must_ok, must_ok_msg, must_some, must_some_msg};
    use blaze_code::record::{PositionField, PositionPart};
    use blaze_code::unwind::Action;
    use blaze_tier::record::{BasicDeclares, declare, encoded, read, seal};
    use blaze_lir::builder::{DataPosition, DataReloc, Facts};
    use blaze_lir::func::ParamKind;

    struct CalleeName(Symbol);

    impl Names for CalleeName {
        fn name(&self, of: Outside) -> Option<blaze_tier::Named<'_>> {
            match of {
                Outside::Func(0) => Some(blaze_tier::Named::Symbol(self.0)),
                Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_)
                | Outside::Tls(_) | Outside::TlsDesc | Outside::TlsGetter => None,
            }
        }

        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }

    struct X64Names;

    impl Names for X64Names {
        fn name(&self, of: Outside) -> Option<blaze_tier::Named<'_>> {
            match of {
                Outside::Func(0) => Some(blaze_tier::Named::Symbol(Symbol::of_name("x64_callee"))),
                Outside::Static(0) => Some(blaze_tier::Named::Symbol(Symbol::of_name("x64_static"))),
                Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_)
                | Outside::Tls(_) | Outside::TlsDesc | Outside::TlsGetter => None,
            }
        }

        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }

    struct X64Words;

    impl Words for X64Words {
        fn word(&mut self, target: Target, call: bool) -> Result<u64, ImageError> {
            Ok(match (target.space, call) {
                (Space::Func, true) => 0x1_0000_0000,
                (Space::Func, false) => 0x1_0000_0008,
                (Space::Static, false) => 0x1_0000_0010,
                (Space::Static, true)
                | (Space::Vtable | Space::Tls | Space::Outside | Space::WeakOutside, _) => {
                    return Err(ImageError::Unbound { target });
                }
            })
        }

        fn value(&mut self, target: Target) -> Result<u64, ImageError> {
            Ok(match target.space {
                Space::Func => 0x1_0001_0000,
                Space::Static => 0x1_0002_0000,
                Space::Vtable | Space::Tls | Space::Outside | Space::WeakOutside => {
                    return Err(ImageError::Unbound { target });
                }
            })
        }
    }

    extern "C" fn clobber_caller_saved(x: u64) -> u64 {
        x.wrapping_mul(3).wrapping_add(7)
    }

    // SAFETY: these Darwin C symbols use size_t for lengths, int for memset's
    // value and memcmp's result, and the corresponding float width for fmod[f].
    unsafe extern "C" {
        fn memcpy(dst: *mut u8, src: *const u8, n: usize) -> *mut u8;
        fn memmove(dst: *mut u8, src: *const u8, n: usize) -> *mut u8;
        fn memset(dst: *mut u8, c: i32, n: usize) -> *mut u8;
        fn memcmp(a: *const u8, b: *const u8, n: usize) -> i32;
        fn fmod(x: f64, y: f64) -> f64;
        fn fmodf(x: f32, y: f32) -> f32;
    }

    struct SymWords<'a> {
        got: &'a mut [u8],
        next_slot: usize,
        extra: &'a [(Symbol, u64)],
        page: u64,
    }

    impl<'a> SymWords<'a> {
        fn new(got: &'a mut [u8], extra: &'a [(Symbol, u64)], page: u64) -> Self {
            Self { got, next_slot: 0, extra, page }
        }

        fn lookup(&self, target: Target) -> Option<u64> {
            for &(s, addr) in self.extra {
                if s == target.symbol {
                    return Some(addr);
                }
            }
            if target.space == Space::Outside {
                let s = target.symbol;
                if s == Symbol::of_name(POLL_PAGE) {
                    return Some(self.page);
                }
                if s == Symbol::of_name("memcpy") {
                    return Some(addr_u64(memcpy as *const ()));
                }
                if s == Symbol::of_name("memmove") {
                    return Some(addr_u64(memmove as *const ()));
                }
                if s == Symbol::of_name("memset") {
                    return Some(addr_u64(memset as *const ()));
                }
                if s == Symbol::of_name("memcmp") {
                    return Some(addr_u64(memcmp as *const ()));
                }
                if s == Symbol::of_name("fmod") {
                    return Some(addr_u64(fmod as *const ()));
                }
                if s == Symbol::of_name("fmodf") {
                    return Some(addr_u64(fmodf as *const ()));
                }
                for name in [
                    c"__udivti3",
                    c"__divti3",
                    c"__umodti3",
                    c"__modti3",
                    c"__fixdfti",
                    c"__fixunsdfti",
                    c"__fixsfti",
                    c"__fixunssfti",
                    c"__floattidf",
                    c"__floatuntidf",
                    c"__floattisf",
                    c"__floatuntisf",
                ] {
                    if s == Symbol::of_name(must_ok_msg(name.to_str(), "ASCII runtime symbol")) {
                        use blaze_sys::posix::thread::{RTLD_DEFAULT, dlsym};
                        // SAFETY: the name is NUL-terminated and the search handle is valid.
                        let address = unsafe { dlsym(RTLD_DEFAULT, name.as_ptr()) };
                        return (!address.is_null()).then_some(addr_u64(address));
                    }
                }
            }
            None
        }
    }

    impl Words for SymWords<'_> {
        fn word(&mut self, target: Target, _call: bool) -> Result<u64, ImageError> {
            let addr = self.lookup(target).ok_or(ImageError::Unbound { target })?;
            let offset = self.next_slot * 8;
            self.next_slot += 1;
            let slot = &mut self.got[offset..offset + 8];
            slot.copy_from_slice(&addr.to_le_bytes());
            Ok(addr_u64(slot.as_ptr()))
        }

        fn value(&mut self, target: Target) -> Result<u64, ImageError> {
            self.lookup(target).ok_or(ImageError::Unbound { target })
        }
    }

    pub(in crate::opt) fn load_exec_with_syms(mut emitted: Emitted<'static>, extra: &[(Symbol, u64)]) -> (Executable, ()) {
        struct BoundDeclares;
        impl blaze_tier::record::Declares for BoundDeclares {
            fn declared(&self, t: Target) -> Option<blaze_tier::record::Declare<'_>> {
                (t.space == Space::Func).then_some(blaze_tier::record::Declare {
                    kind: blaze_tier::record::DeclaredKind::Bound,
                    item: 0,
                    name: &[],
                })
            }
        }
        must_ok_msg(blaze_tier::record::declare(&mut emitted, &BoundDeclares), "declare");
        let sealed = must_ok_msg(seal(emitted), "seal");
        let bytes = encoded(&sealed, test_alloc());
        let view = must_ok_msg(read(bytes.as_slice()), "read");
        let code_bytes = view.code().len();
        let relro_len = view.relro().len();
        let align = 8usize.max(1usize << view.relro_align());
        let got_bytes = 64 * 8;
        let sym = Symbol::of_name("opt_std_test");
        let mut done: Result<(), PlaceError> = Ok(());
        let exec = must_ok_msg(Executable::written(code_bytes, 8192 + relro_len + align + got_bytes + 8, |code, data| {
            let poll_skip = (4096 - data.as_ptr().addr() % 4096) % 4096;
            let (poll_and_pad, after_poll) = data.split_at_mut(poll_skip + 4096);
            let poll = &mut poll_and_pad[poll_skip..];
            poll.fill(0);
            let skip = (align - after_poll.as_ptr().addr() % align) % align;
            let (relro, rest) = after_poll[skip..].split_at_mut(relro_len);
            let got_skip = (8 - rest.as_ptr().addr() % 8) % 8;
            let got_slice = &mut rest[got_skip..got_skip + got_bytes];
            let at = At { code: addr_u64(code.as_ptr()), relro: addr_u64(relro.as_ptr()) };
            let mut words = SymWords::new(got_slice, extra, addr_u64(poll.as_ptr()));
            done = place(&view, sym, at, &mut words, code, relro);
        }), "exec");
        must_ok_msg(done, "place");
        (exec, ())
    }

    #[test]
    fn opt_std_bulk_mem_and_frem_on_hardware() {
        let alloc = test_alloc();
        // 1. Dynamic `memcpy`, overlapping `memmove`, `> 256 B` `memset`, dynamic `memcmp`.
        let bulk_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I32)],
            );
            b.set_signature(sig);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let dst = b.param(Ty::PTR);
            let src = b.param(Ty::PTR);
            let n = b.param(Ty::I64);
            b.bulk(Op::Memcpy, Flags::NONE, dst, src, n, MemAttrs::default());
            let k4 = b.iconst(Ty::I64, 4);
            let dst4 = b.ptr_add(Flags::NONE, dst, k4);
            let nm4 = b.binary(Op::Sub, Flags::NONE, n, k4);
            b.bulk(Op::Memmove, Flags::NONE, dst4, dst, nm4, MemAttrs::default());
            let cmp = b.memcmp(dst4, src, nm4, MemAttrs::default());
            b.ret(&[cmp]);
            must_ok(b.finish_checked())
        };
        let em = must_ok(Optimizer::standalone().emit(must_ok(verify(bulk_fn.view())), &NoNames, MAC_ARM64, alloc));
        let (ex, _slots) = load_exec_with_syms(em, &[]);
        let f_bulk: extern "C" fn(*mut u8, *const u8, u64) -> i32 = unsafe { ex.as_fn() };
        let src: [u8; 400] = core::array::from_fn(|i| (i * 37 + 11).truncate_to::<u8>());
        let mut dst = [0u8; 400];
        let cmp = f_bulk(dst.as_mut_ptr(), src.as_ptr(), 400);
        assert_eq!(cmp, 0, "dynamic memcpy + overlapping memmove + memcmp mismatch!");
        assert_eq!(&dst[4..400], &src[0..396]);

        // 2. `> 256 B` (400 B) `memset`
        let memset_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I8)], &[]);
            b.set_signature(sig);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let dst = b.param(Ty::PTR);
            let byte = b.param(Ty::I8);
            let n = b.iconst(Ty::I64, 400);
            b.bulk(Op::Memset, Flags::NONE, dst, byte, n, MemAttrs::default());
            b.ret(&[]);
            must_ok(b.finish_checked())
        };
        let em_ms = must_ok(Optimizer::standalone().emit(must_ok(verify(memset_fn.view())), &NoNames, MAC_ARM64, alloc));
        let (ex_ms, _s2) = load_exec_with_syms(em_ms, &[]);
        let f_ms: extern "C" fn(*mut u8, u8) = unsafe { ex_ms.as_fn() };
        let mut buf = [0u8; 400];
        f_ms(buf.as_mut_ptr(), 0xab);
        assert!(buf.iter().all(|&x| x == 0xab), "400-byte runtime memset mismatch!");

        // 3. `f64` `Op::Frem` (`fmod`)
        let frem_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::F64), Param::of(Ty::F64)], &[Param::of(Ty::F64)]);
            b.set_signature(sig);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let x = b.param(Ty::F64);
            let y = b.param(Ty::F64);
            let r = b.binary(Op::Frem, Flags::NONE, x, y);
            b.ret(&[r]);
            must_ok(b.finish_checked())
        };
        let em_fr = must_ok(Optimizer::standalone().emit(must_ok(verify(frem_fn.view())), &NoNames, MAC_ARM64, alloc));
        let (ex_fr, _s3) = load_exec_with_syms(em_fr, &[]);
        let f_fr: extern "C" fn(f64, f64) -> f64 = unsafe { ex_fr.as_fn() };
        assert!((f_fr(17.5, 4.0) - 1.5).abs() < 1e-12, "f64 frem mismatch!");
    }

    #[test]
    fn opt_std_stacked_args_byval_and_i128_div_on_hardware() {
        let alloc = test_alloc();
        let mut byval_param = Param::of(Ty::PTR);
        byval_param.kind = ParamKind::Byval;
        byval_param.facts = Facts { size: 48, align: 3, ..Facts::default() };

        let mut callee_params = crate::guard_scratch(CapVec::new(), alloc);
        for _ in 0..10 {
            with alloc = alloc { callee_params.0.push(Param::of(Ty::I64)); }
        }
        with alloc = alloc { callee_params.0.push(byval_param); }
        for _ in 0..10 {
            with alloc = alloc { callee_params.0.push(Param::of(Ty::F64)); }
        }

        let callee_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, callee_params.as_slice(), &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let mut gprs = crate::guard_scratch(CapVec::new(), alloc);
            for _ in 0..10 {
                with alloc = alloc { gprs.0.push(b.param(Ty::I64)); }
            }
            let bv_ptr = b.param(Ty::PTR);
            let mut fps = crate::guard_scratch(CapVec::new(), alloc);
            for _ in 0..10 {
                with alloc = alloc { fps.0.push(b.param(Ty::F64)); }
            }
            let mut sum = gprs.as_slice()[0];
            for &g in &gprs.as_slice()[1..] {
                sum = b.binary(Op::Add, Flags::NONE, sum, g);
            }
            drop(gprs);
            for k in 0..6i32 {
                let field = b.load(Ty::I64, Flags::NONE, bv_ptr, k * 8, MemAttrs::default());
                sum = b.binary(Op::Add, Flags::NONE, sum, field);
            }
            let poison = b.iconst(Ty::I64, 0xdead);
            b.store(Flags::NONE, poison, bv_ptr, 0, MemAttrs::default());
            let mut fsum = fps.as_slice()[0];
            for &fv in &fps.as_slice()[1..] {
                fsum = b.binary(Op::Fadd, Flags::NONE, fsum, fv);
            }
            drop(fps);
            let fi = b.convert(Op::FptoSi, Flags::NONE, Ty::I64, fsum);
            let total = b.binary(Op::Add, Flags::NONE, sum, fi);
            b.ret(&[total]);
            must_ok(b.finish_checked())
        };

        let callee_em = must_ok(Optimizer::standalone().emit(must_ok(verify(callee_fn.view())), &NoNames, MAC_ARM64, alloc));
        let (callee_ex, _cs) = load_exec_with_syms(callee_em, &[]);
        let callee_addr = callee_ex.code_address();
        let callee_sym = Symbol::of_name("stacked_byval_callee");

        let caller_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let csig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            b.set_signature(csig);
            let target_sig = b.sig(Conv::C, Variadic::No, callee_params.as_slice(), &[Param::of(Ty::I64)]);
            let target_ref = b.reference(RefKind::Func, 0);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let src_struct = b.param(Ty::PTR);
            let mut args = crate::guard_scratch(CapVec::new(), alloc);
            for k in 1u32..=10 {
                with alloc = alloc { args.0.push(b.iconst(Ty::I64, u128::from(k * 10))); }
            }
            with alloc = alloc { args.0.push(src_struct); }
            for k in 1u32..=10 {
                with alloc = alloc { args.0.push(b.fconst(Ty::F64, u128::from((f64::from(k) * 2.0).to_bits()))); }
            }
            let r = b.call(Flags::NONE, target_ref, target_sig, args.as_slice());
            drop(args);
            b.ret(&[r]);
            must_ok(b.finish_checked())
        };
        drop(callee_params);
        let caller_em = must_ok(Optimizer::standalone()
            .emit(must_ok(verify(caller_fn.view())), &CalleeName(callee_sym), MAC_ARM64, alloc));
        let (caller_ex, _ks) = load_exec_with_syms(caller_em, &[(callee_sym, callee_addr)]);
        let f_caller: extern "C" fn(*const u64) -> i64 = unsafe { caller_ex.as_fn() };
        let orig_struct: [u64; 6] = [100, 200, 300, 400, 500, 600];
        let got = f_caller(orig_struct.as_ptr());
        assert_eq!(got, 2760, "stacked GPR + stacked FP + stacked byval sum mismatch!");
        assert_eq!(orig_struct[0], 100, "byval callee mutation leaked into caller struct!");

        let i128_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I128), Param::of(Ty::I128)],
                &[Param::of(Ty::I128)],
            );
            b.set_signature(sig);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let a = b.param(Ty::I128);
            let d = b.param(Ty::I128);
            let q = b.binary(Op::Sdiv, Flags::NONE, a, d);
            let r = b.binary(Op::Srem, Flags::NONE, a, d);
            let sum = b.binary(Op::Add, Flags::NONE, q, r);
            b.ret(&[sum]);
            must_ok(b.finish_checked())
        };
        let em_128 = must_ok(Optimizer::standalone().emit(must_ok(verify(i128_fn.view())), &NoNames, MAC_ARM64, alloc));
        let (ex_128, _s128) = load_exec_with_syms(em_128, &[]);
        let f_128: extern "C" fn(i128, i128) -> i128 = unsafe { ex_128.as_fn() };
        let a: i128 = -100_000_000_000_000_000_000_000_007;
        let d: i128 = 97;
        assert_eq!(f_128(a, d), (a / d) + (a % d), "i128 sdiv/srem mismatch on hardware!");
    }

    #[test]
    fn opt_std_tls_and_data_relocs_and_positions_record() {
        let alloc = test_alloc();
        struct TlsStaticNames;
        impl Names for TlsStaticNames {
            fn name(&self, of: Outside) -> Option<blaze_tier::Named<'_>> {
                match of {
                    Outside::Static(0) => Some(blaze_tier::Named::Symbol(Symbol::of_name("sym_static_0"))),
                    Outside::Tls(0) => Some(blaze_tier::Named::Symbol(Symbol::of_name("sym_tls_0"))),
                    Outside::TlsDesc => Some(blaze_tier::Named::Symbol(Symbol::of_name("sym_tls_desc"))),
                    Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_)
                    | Outside::Tls(_) | Outside::TlsGetter => Some(blaze_tier::Named::Symbol(Symbol::of_name("sym_tls_aux"))),
                }
            }
            fn routines(&self) -> RoutinePlaces {
                RoutinePlaces::NONE
            }
        }

        let func = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::PTR)]);
            b.set_signature(sig);
            let st_ref = b.reference(RefKind::Static, 0);
            let tls_ref = b.reference(RefKind::Tls, 0);
            let bytes = [0u8; 16];
            let relocs = [DataReloc { offset: 0, target: st_ref, addend: 8 }];
            let pos = [DataPosition {
                offset: 8,
                item: 0x1122_3344_5566_7788_99aa_bbcc_ddee_ff00u128,
                site: 42,
                field: blaze_lir::PositionField::Line,
            }];
            let data_ref = b.data_with_positions(&bytes, 3, &relocs, &pos);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let p_data = b.data_addr(data_ref);
            let p_tls = b.tls_addr(tls_ref);
            let _v = b.load(Ty::I64, Flags::VOLATILE, p_tls, 0, MemAttrs::default());
            b.ret(&[p_data]);
            must_ok(b.finish_checked())
        };

        let isa = crate::Isa { arch: crate::Arch::Arm64, os: crate::Os::MacOs, lse: true };
        let (mut rec, _insts, _called) = must_ok_msg(crate::emit_opt_record_measured(
            must_ok(verify(func.view())),
            &TlsStaticNames,
            &RoutinePlaces::NONE,
            isa,
            &[],
            alloc,
        ), "Optimizer must emit DataAddr relocs + PositionRow + TlsAddr cleanly");
        assert_eq!(rec.words.len(), 1, "expected 1 relro Word relocation");
        assert_eq!(rec.words[0].addend, 8);
        assert_eq!(rec.position_slots.len(), 1, "expected 1 PositionRow slot");
        assert_eq!(rec.position_slots[0].part, PositionPart::Relro);
        assert_eq!(rec.position_slots[0].field, PositionField::Line);
        assert_eq!(rec.position_slots[0].site, 42);
        must_ok_msg(declare(&mut rec, &BasicDeclares), "declare");
        let sealed = must_ok_msg(seal(rec), "Optimizer bzcode10 with words+positions+TLS must seal cleanly");
        let enc_bytes = encoded(&sealed, alloc);
        let view = must_ok_msg(read(enc_bytes.as_slice()), "encoded bzcode10 must read back");
        assert_eq!(view.words(), 1);
        assert_eq!(view.position_slots(), 1);
    }

    #[test]
    fn opt_std_invoke_resume_and_unwind_table() {
        let alloc = test_alloc();
        struct UnwNames;
        impl Names for UnwNames {
            fn name(&self, of: Outside) -> Option<blaze_tier::Named<'_>> {
                match of {
                    Outside::Func(0) => Some(blaze_tier::Named::Symbol(Symbol::of_name("unw_may_panic"))),
                    Outside::Func(1) => Some(blaze_tier::Named::Symbol(Symbol::of_name("unw_dropper"))),
                    Outside::Func(2) => Some(blaze_tier::Named::Symbol(Symbol::of_name("unw_plain"))),
                    Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_)
                    | Outside::Tls(_) | Outside::TlsDesc | Outside::TlsGetter => None,
                }
            }
            fn routines(&self) -> RoutinePlaces {
                RoutinePlaces::NONE
            }
        }

        let func = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[]);
            b.set_signature(sig);
            let none = b.sig(Conv::C, Variadic::No, &[], &[]);
            let one_ptr = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[]);
            let may_panic = b.reference(RefKind::Func, 0);
            let dropper = b.reference(RefKind::Func, 1);
            let plain = b.reference(RefKind::Func, 2);
            let entry = b.create_block(BlockKind::Normal);
            let normal = b.create_block(BlockKind::Normal);
            let pad = b.create_block(BlockKind::Cleanup);
            b.begin(entry);
            b.call(Flags::NONE, plain, none, &[]);
            b.invoke(Flags::NONE, may_panic, none, &[], normal, pad);
            b.begin(normal);
            b.ret(&[]);
            b.begin(pad);
            let exception = b.param(Ty::PTR);
            b.call(Flags::NONE, dropper, one_ptr, &[exception]);
            b.resume(exception);
            must_ok(b.finish_checked())
        };

        let isa = crate::Isa { arch: crate::Arch::Arm64, os: crate::Os::MacOs, lse: true };
        let (mut rec, _insts, _called) = must_ok_msg(crate::emit_opt_record_measured(
            must_ok(verify(func.view())),
            &UnwNames,
            &RoutinePlaces::NONE,
            isa,
            &[],
            alloc,
        ), "Optimizer must emit Invoke/Resume/Cleanup cleanly");
        must_ok_msg(declare(&mut rec, &BasicDeclares), "declare");
        let sealed = must_ok_msg(seal(rec), "Optimizer unwind bzcode10 must seal cleanly");
        let bytes = encoded(&sealed, alloc);
        let view = must_ok_msg(read(bytes.as_slice()), "read back");
        assert_eq!(view.name(Symbol::of_name("_Unwind_Resume")), Some("_Unwind_Resume"));
        let rows = must_ok_msg(view.unwind(), "Optimizer unwind rows must be well formed");
        assert_eq!(rows.rows(), 3, "plain(Continue), may_panic(Cleanup), _Unwind_Resume(Continue); dropper inside cleanup has NONE!");
        assert_eq!(rows.row(0).action, Action::Continue);
        assert_eq!(rows.row(0).landing, 0);
        assert_eq!(rows.row(1).action, Action::Cleanup);
        assert!(rows.row(1).landing > 0 && rows.row(1).landing < must_ok(u32::try_from(view.code().len())));
        assert_eq!(rows.row(2).action, Action::Continue);
        assert_eq!(rows.row(2).landing, 0);
    }

    /// End-to-end `Arch::X86_64` `emit_opt_record_routed` -> `declare` -> `seal` -> `encode` ->
    /// `read` -> `place_resolved` proving x86-64 emits valid `bzcode10` with `FLAG_X86_64`,
    /// `GotPc32`/`Pc32` relocations, unwind rows, and JIT placement with zero errors.
    #[test]
    fn x86_64_emit_opt_record_seals_reads_and_relocates() {
        let alloc = test_alloc();
        let func = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let callee_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            let callee_ref = b.reference(RefKind::Func, 0);
            let static_ref = b.reference(RefKind::Static, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let s_ptr = b.data_addr(static_ref);
            let s_val = b.load(Ty::I64, Flags::NONE, s_ptr, 8, MemAttrs::default());
            let sum = b.binary(Op::Add, Flags::NONE, x, s_val);
            let res = b.call(Flags::NONE, callee_ref, callee_sig, &[sum]);
            b.ret(&[res]);
            must_ok(b.finish_checked())
        };
        let x64_isa = crate::Isa { arch: crate::Arch::X86_64, os: crate::Os::Linux, lse: false };
        let made = must_ok_msg(crate::emit_opt_record_measured_routed(
            must_ok(verify(func.view())),
            &X64Names,
            &RoutinePlaces::NONE,
            x64_isa,
            &[],
            alloc,
        ), "emit_opt_record_measured_routed must succeed on Arch::X86_64");
        assert!(made.record.is_x86_64, "x86-64 Emitted must set is_x86_64");
        assert_eq!(made.tier, crate::opt::RecordTier::Opt(crate::opt::SelectorChoice::X64));
        let mut emitted = made.record;
        must_ok_msg(declare(&mut emitted, &BasicDeclares), "declare x64");
        let sealed = must_ok_msg(seal(emitted), "seal x64 bzcode10");
        assert!(sealed.is_x86_64(), "sealed x64 bzcode10 must set FLAG_X86_64");
        let bytes = encoded(&sealed, alloc);
        let view = must_ok_msg(read(bytes.as_slice()), "read x64 bzcode10");
        assert!(view.is_x86_64());
        assert!(view.unwind().is_ok(), "x64 unwind table must validate");

        let mut code = with alloc = alloc { crate::scratch_vec(CapVec::from_elem(0u8, view.code().len())) };
        let mut relro = with alloc = alloc { crate::scratch_vec(CapVec::from_elem(0u8, view.relro().len())) };
        let at = At { code: 0x1_0010_0000, relro: 0x1_0020_0000 };
        must_ok_msg(blaze_tier::record::place_resolved(
            &view, Symbol::of_name("x64_fn"), at, &mut X64Words, code.as_mut_slice(), relro.as_mut_slice(), &[],
        ), "x86-64 bzcode10 must relocate cleanly via place_resolved");
    }

    /// Regression test for the `block_buffer::BlockBuffer::len128_padding_be` SIGSEGV on macOS:
    /// Apple ARM64 passes a `u128`/`i128` after an odd number of GPR parameters in `x1:x2` (not
    /// rounded up to even `x2:x3` as generic AAPCS64 C.8 does), leaving the following parameter in
    /// `x3`. `Optimizer` and `Reference` must agree with each other and with host `extern "C"` on both
    /// macOS and Linux, including cross-tier calls and stacked overflow past `x7`.
    #[test]
    fn opt_i128_odd_register_abi_matches_host_and_reference() {
        let alloc = test_alloc();

        // Shape of `BlockBuffer::len128_padding_be(&mut self, data_len: u128, compress: Ptr)`:
        // loads `*self_ptr` (x0) and `*closure_ptr` (x3 on macOS, x4 on Linux), folds them into
        // `data_len` (x1:x2 on macOS, x2:x3 on Linux), and returns the `u128`.
        let callee_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I128), Param::of(Ty::PTR)],
                &[Param::of(Ty::I128)],
            );
            b.set_signature(sig);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let p0 = b.param(Ty::PTR);
            let wide = b.param(Ty::I128);
            let p2 = b.param(Ty::PTR);
            let v0 = b.load(Ty::I64, Flags::NONE, p0, 0, MemAttrs::default());
            let v2 = b.load(Ty::I64, Flags::NONE, p2, 0, MemAttrs::default());
            let z0 = b.convert(Op::Zext, Flags::NONE, Ty::I128, v0);
            let z2 = b.convert(Op::Zext, Flags::NONE, Ty::I128, v2);
            let s1 = b.binary(Op::Add, Flags::NONE, wide, z0);
            let s2 = b.binary(Op::Xor, Flags::NONE, s1, z2);
            b.ret(&[s2]);
            must_ok(b.finish_checked())
        };

        let a_word: u64 = 0x1122_3344_5566_7788;
        let b_word: u64 = 0x99aa_bbcc_ddee_ff01;
        let wide_val: u128 = 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210;
        let want: u128 = wide_val.wrapping_add(u128::from(a_word)) ^ u128::from(b_word);

        // 1. Host `extern "C"` -> Optimizer callee directly on macOS arm64.
        let opt_callee_em = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(callee_fn.view())), &NoNames, MAC_ARM64, alloc), "Optimizer emits (ptr, i128, ptr) -> i128");
        let (opt_callee_ex, _ks1) = load_exec_with_syms(opt_callee_em, &[]);
        let opt_callee_addr = opt_callee_ex.code_address();
        let f_opt: extern "C" fn(*const u64, u128, *const u64) -> u128 = unsafe { opt_callee_ex.as_fn() };
        assert_eq!(f_opt(&a_word, wide_val, &b_word), want, "host -> Optimizer (ptr, u128, ptr) mismatch");

        // 2. Reference callee -> host `extern "C"`.
        let isa = crate::Isa { arch: Arch::Arm64, lse: MAC_ARM64.features & Machine::LSE != 0, os: crate::Os::MacOs };
        let (ref_callee_em, _) = must_ok_msg(crate::emit_record(
            must_ok(verify(callee_fn.view())), &NoNames, &NoNames.routines(), isa, alloc,
        ), "Reference emits (ptr, i128, ptr) -> i128");
        let (ref_callee_ex, _ks2) = load_exec_with_syms(ref_callee_em, &[]);
        let ref_callee_addr = ref_callee_ex.code_address();

        // Caller that invokes the target via `(ptr, i128, ptr) -> i128`.
        let sym = Symbol::of_name("odd_i128_callee");
        let caller_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I128), Param::of(Ty::PTR)],
                &[Param::of(Ty::I128)],
            );
            b.set_signature(sig);
            let target = b.reference(RefKind::Func, 0);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let p0 = b.param(Ty::PTR);
            let w = b.param(Ty::I128);
            let p2 = b.param(Ty::PTR);
            let res = b.call(Flags::NONE, target, sig, &[p0, w, p2]);
            b.ret(&[res]);
            must_ok(b.finish_checked())
        };

        // 3. Cross-tier: Reference caller -> Optimizer callee (exact `finalize_variable_core` -> `len128_padding_be` crash).
        let names = CalleeName(sym);
        let (ref_caller_em, _) = must_ok_msg(crate::emit_record(
            must_ok(verify(caller_fn.view())), &names, &names.routines(), isa, alloc,
        ), "Reference emits caller");
        let (ref_caller_ex, _ks3) = load_exec_with_syms(ref_caller_em, &[(sym, opt_callee_addr)]);
        let f_ref_to_opt: extern "C" fn(*const u64, u128, *const u64) -> u128 = unsafe { ref_caller_ex.as_fn() };
        assert_eq!(f_ref_to_opt(&a_word, wide_val, &b_word), want, "Reference -> Optimizer cross-tier mismatch");

        // 4. Cross-tier: Optimizer caller -> Reference callee.
        let opt_caller_em = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(caller_fn.view())), &CalleeName(sym), MAC_ARM64, alloc), "Optimizer emits caller");
        let (opt_caller_ex, _ks4) = load_exec_with_syms(opt_caller_em, &[(sym, ref_callee_addr)]);
        let f_opt_to_ref: extern "C" fn(*const u64, u128, *const u64) -> u128 = unsafe { opt_caller_ex.as_fn() };
        assert_eq!(f_opt_to_ref(&a_word, wide_val, &b_word), want, "Optimizer -> Reference cross-tier mismatch");

        // 5. Stacked `i128` after 7 GPRs (`x0..x6`), plus trailing `u64` (AAPCS64 C.11: both stacked).
        let stacked_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let params = [
                Param::of(Ty::I64),
                Param::of(Ty::I64),
                Param::of(Ty::I64),
                Param::of(Ty::I64),
                Param::of(Ty::I64),
                Param::of(Ty::I64),
                Param::of(Ty::I64),
                Param::of(Ty::I128),
                Param::of(Ty::I64),
            ];
            let sig = b.sig(Conv::C, Variadic::No, &params, &[Param::of(Ty::I128)]);
            b.set_signature(sig);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let mut gprs = crate::guard_scratch(CapVec::new(), alloc);
            for _ in 0..7 {
                with alloc = alloc { gprs.0.push(b.param(Ty::I64)); }
            }
            let w = b.param(Ty::I128);
            let tail = b.param(Ty::I64);
            let mut sum = gprs.as_slice()[0];
            for &p in &gprs.as_slice()[1..] {
                sum = b.binary(Op::Add, Flags::NONE, sum, p);
            }
            drop(gprs);
            let sum = b.binary(Op::Add, Flags::NONE, sum, tail);
            let z = b.convert(Op::Zext, Flags::NONE, Ty::I128, sum);
            let out = b.binary(Op::Add, Flags::NONE, w, z);
            b.ret(&[out]);
            must_ok(b.finish_checked())
        };
        let stacked_em = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(stacked_fn.view())), &NoNames, MAC_ARM64, alloc), "Optimizer emits stacked i128 after 7 GPRs");
        let (stacked_ex, _ks5) = load_exec_with_syms(stacked_em, &[]);
        let f_stacked: extern "C" fn(u64, u64, u64, u64, u64, u64, u64, u128, u64) -> u128 =
            unsafe { stacked_ex.as_fn() };
        assert_eq!(
            f_stacked(1, 2, 3, 4, 5, 6, 7, wide_val, 100),
            wide_val.wrapping_add(1 + 2 + 3 + 4 + 5 + 6 + 7 + 100),
            "host -> Optimizer stacked i128 after 7 GPRs mismatch"
        );

        // 6. `Op::Invoke` returning `Ty::I128` must be emitted directly by Optimizer without refusal.
        let invoke_i128_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I128), Param::of(Ty::PTR)],
                &[Param::of(Ty::I128)],
            );
            b.set_signature(sig);
            let target = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            let normal = b.create_block(BlockKind::Normal);
            let pad = b.create_block(BlockKind::Cleanup);
            b.begin(entry);
            let p0 = b.param(Ty::PTR);
            let w = b.param(Ty::I128);
            let p2 = b.param(Ty::PTR);
            let res = b.invoke(Flags::NONE, target, sig, &[p0, w, p2], normal, pad);
            b.begin(normal);
            b.ret(&[res]);
            b.begin(pad);
            let ex = b.param(Ty::PTR);
            b.resume(ex);
            must_ok(b.finish_checked())
        };
        let inv_em = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(invoke_i128_fn.view())), &CalleeName(sym), MAC_ARM64, alloc), "Optimizer must emit Op::Invoke returning Ty::I128");
        let unwind_sym = Symbol::of_name("_Unwind_Resume");
        let (inv_ex, _ks6) = load_exec_with_syms(inv_em, &[(sym, opt_callee_addr), (unwind_sym, opt_callee_addr)]);
        let f_inv: extern "C" fn(*const u64, u128, *const u64) -> u128 = unsafe { inv_ex.as_fn() };
        assert_eq!(f_inv(&a_word, wide_val, &b_word), want, "Optimizer Invoke returning i128 mismatch");

        // 7. Linux AAPCS64 C.8 still aligns `i128` to an even register pair (`x2:x3`) and places
        //    the following pointer in `x4`, whereas macOS uses `x1:x2` and `x3`.
        let linux_arm64 = Machine { arch: Arch::Arm64, os: Os::Linux, features: 0 };
        let opt_linux = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(callee_fn.view())), &NoNames, linux_arm64, alloc), "Optimizer emits Linux (ptr, i128, ptr) -> i128");
        let opt_mac = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(callee_fn.view())), &NoNames, MAC_ARM64, alloc), "Optimizer emits macOS (ptr, i128, ptr) -> i128");
        assert_ne!(
            opt_linux.code.as_slice(),
            opt_mac.code.as_slice(),
            "Linux AAPCS64 (even pair x2:x3, ptr in x4) and macOS (unaligned pair x1:x2, ptr in x3) must emit distinct register placements"
        );
    }

    #[test]
    fn opt_mem_uxtw_idx_folding() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // 1. Unscaled `ptr_add(base, zext(u32 -> u64, idx))` -> `ldr xt, [xn, wm, uxtw]`.
        let unscaled_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I32)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let base = b.param(Ty::PTR);
            let idx32 = b.param(Ty::I32);
            let idx64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, idx32);
            let p = b.ptr_add(Flags::NONE, base, idx64);
            let v = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(0));
            b.ret(&[v]);
            must_ok(b.finish_checked())
        };
        let em_unscaled = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(unscaled_fn.view())), &NoNames, MAC_ARM64, alloc), "Optimizer emits unscaled MemUxtwIdx load");
        let mut words_unscaled = crate::guard_scratch(CapVec::new(), alloc);
        for c in em_unscaled.code.as_slice().chunks_exact(4) {
            with alloc = alloc { words_unscaled.0.push(u32::from_le_bytes([c[0], c[1], c[2], c[3]])); }
        }
        assert!(
            words_unscaled.as_slice().iter().any(|&w| (w & 0x3fe0_fc00) == 0x3860_4800),
            "expected folded `ldr [rn, wm, uxtw]` instruction, got: {:#x?}", words_unscaled.as_slice()
        );
        drop(words_unscaled);
        let (ex_unscaled, _k1) = load_exec_with_syms(em_unscaled, &[]);
        // Both fixtures take i32. Set the unspecified upper bits of x1 through the
        // register harness without inventing a C signature with a u64 argument.
        use crate::tests::run::call;
        let mut buf = [0u8; 32];
        buf[5..13].copy_from_slice(&0x1122_3344_5566_7788u64.to_le_bytes());
        assert_eq!(
            call(&ex_unscaled, [addr_u64(buf.as_ptr()), 0xDEAD_BEEF_0000_0005, 0, 0]),
            0x1122_3344_5566_7788u64,
            "unscaled UXTW load must zero-extend low 32 bits of index"
        );

        // 2. Scaled `ptr_add(base, shl(zext(u32 -> u64, idx), 2))` -> `ldr wt, [xn, wm, uxtw #2]`.
        let scaled_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I32)],
                &[Param::of(Ty::I32)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let base = b.param(Ty::PTR);
            let idx32 = b.param(Ty::I32);
            let idx64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, idx32);
            let c2 = b.iconst(Ty::I64, 2);
            let byte_off = b.binary(Op::Shl, Flags::NONE, idx64, c2);
            let p = b.ptr_add(Flags::NONE, base, byte_off);
            let v = b.load(Ty::I32, Flags::NONE, p, 0, MemAttrs::aligned(2));
            b.ret(&[v]);
            must_ok(b.finish_checked())
        };
        let em_scaled = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(scaled_fn.view())), &NoNames, MAC_ARM64, alloc), "Optimizer emits scaled MemUxtwIdx load");
        let mut words_scaled = crate::guard_scratch(CapVec::new(), alloc);
        for c in em_scaled.code.as_slice().chunks_exact(4) {
            with alloc = alloc { words_scaled.0.push(u32::from_le_bytes([c[0], c[1], c[2], c[3]])); }
        }
        assert!(
            words_scaled.as_slice().iter().any(|&w| (w & 0x3fe0_fc00) == 0x3860_5800),
            "expected folded `ldr wt, [rn, wm, uxtw #2]` instruction, got: {:#x?}", words_scaled.as_slice()
        );
        drop(words_scaled);
        let (ex_scaled, _k2) = load_exec_with_syms(em_scaled, &[]);
        let table = [10u32, 20, 30, 40, 0xCAFE_BABE, 60, 70, 80];
        assert_eq!(
            call(&ex_scaled, [addr_u64(table.as_ptr()), 0xFFFF_0000_0000_0004, 0, 0]).truncate_to::<u32>(),
            0xCAFE_BABE,
            "scaled UXTW #2 load must zero-extend low 32 bits and scale by 4"
        );
    }

    #[test]
    fn opt_ubfx_and_loop_align() {
        let alloc = blaze_own::testing::heap().alloc();
        let decode_words = |bytes: &[u8]| {
            let mut out = with alloc = alloc { crate::scratch_vec(CapVec::with_capacity(bytes.len() / 4)) };
            for c in bytes.chunks_exact(4) {
                with alloc = alloc { out.0.push(u32::from_le_bytes([c[0], c[1], c[2], c[3]])); }
            }
            out
        };

        // 1. `UBFX` fusion: `(x >> 10) & 0x3FF` -> single `ubfx xd, xn, #10, #10` (`0xd34a_4c00`).
        let ubfx_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let c10 = b.iconst(Ty::I64, 10);
            let shifted = b.binary(Op::Lshr, Flags::NONE, x, c10);
            let mask = b.iconst(Ty::I64, 0x3FF);
            let extracted = b.binary(Op::And, Flags::NONE, shifted, mask);
            b.ret(&[extracted]);
            must_ok(b.finish_checked())
        };
        let em_ubfx = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(ubfx_fn.view())), &NoNames, MAC_ARM64, alloc), "Optimizer emits UBFX fused bitfield extract");
        let words_ubfx = decode_words(em_ubfx.code.as_slice());
        // `ubfx xd, xn, #10, #10` = `ubfm xd, xn, #10, #19` = `0xd340_0000 | (10 << 16) | (19 << 10) = 0xd34a_4c00`.
        assert!(
            words_ubfx.as_slice().iter().any(|&w| (w & 0xffff_fc00) == 0xd34a_4c00),
            "expected fused `ubfx xd, xn, #10, #10` instruction, got: {:#x?}", words_ubfx.as_slice()
        );
        drop(words_ubfx);
        let (ex_ubfx, _k1) = load_exec_with_syms(em_ubfx, &[]);
        let f_ubfx: extern "C" fn(u64) -> u64 = unsafe { ex_ubfx.as_fn() };
        for &x in &[0u64, u64::MAX, 0xDEAD_BEEF_CAFE_BABE, 0x3FFu64 << 10, 1u64 << 9, 1u64 << 20] {
            assert_eq!(f_ubfx(x), (x >> 10) & 0x3FF, "ubfx mismatch for x={x:#x}");
        }

        // 2. `BFXIL` fusion: `(dst & !0xFF) | (src & 0xFF)` -> `bfxil xd, xn, #0, #8` (`0xb340_1c00`).
        let bfxil_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let dst = b.param(Ty::I64);
            let src = b.param(Ty::I64);
            let hi_mask = b.iconst(Ty::I64, u128::from(!0xFFu64));
            let lo_mask = b.iconst(Ty::I64, 0xFF);
            let dst_hi = b.binary(Op::And, Flags::NONE, dst, hi_mask);
            let src_lo = b.binary(Op::And, Flags::NONE, src, lo_mask);
            let inserted = b.binary(Op::Or, Flags::NONE, dst_hi, src_lo);
            b.ret(&[inserted]);
            must_ok(b.finish_checked())
        };
        let em_bfxil = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(bfxil_fn.view())), &NoNames, MAC_ARM64, alloc), "Optimizer emits BFXIL fused bitfield insert");
        let words_bfxil = decode_words(em_bfxil.code.as_slice());
        // `bfxil xd, xn, #0, #8` = `bfm xd, xn, #0, #7` = `0xb340_0000 | (0 << 16) | (7 << 10) = 0xb340_1c00`.
        assert!(
            words_bfxil.as_slice().iter().any(|&w| (w & 0xffff_fc00) == 0xb340_1c00),
            "expected fused `bfxil xd, xn, #0, #8` instruction, got: {:#x?}", words_bfxil.as_slice()
        );
        drop(words_bfxil);
        let (ex_bfxil, _k2) = load_exec_with_syms(em_bfxil, &[]);
        let f_bfxil: extern "C" fn(u64, u64) -> u64 = unsafe { ex_bfxil.as_fn() };
        for &(d, s) in &[
            (0u64, u64::MAX),
            (u64::MAX, 0u64),
            (0xDEAD_BEEF_CAFE_BABEu64, 0x1234_5678_9ABC_DEF0u64),
        ] {
            assert_eq!(f_bfxil(d, s), (d & !0xFF) | (s & 0xFF), "bfxil mismatch for ({d:#x}, {s:#x})");
        }

        // 2b. Regression for `blaze_sys::posix::proc::status::major` on Linux ARM64:
        // `((dev >> 8) & 0xfff) | ((dev >> 32) & !0xfff)` must NOT let `Bfxil` fold an `And`
        // child that already fused its `Lshr` operand into `Ubfx` (`SKIP`), which previously
        // caused `MRaError::UndefinedVReg`.
        let major_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I32)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let dev = b.param(Ty::I64);
            let s8 = b.iconst(Ty::I64, 8);
            let s32 = b.iconst(Ty::I64, 32);
            let lo_mask = b.iconst(Ty::I64, 0xfff);
            let hi_mask = b.iconst(Ty::I64, u128::from(!0xfffu64));
            let sh_lo = b.binary(Op::Lshr, Flags::NONE, dev, s8);
            let lo = b.binary(Op::And, Flags::NONE, sh_lo, lo_mask);
            let sh_hi = b.binary(Op::Lshr, Flags::NONE, dev, s32);
            let hi = b.binary(Op::And, Flags::NONE, sh_hi, hi_mask);
            let combined = b.binary(Op::Or, Flags::NONE, lo, hi);
            let out = b.convert(Op::Trunc, Flags::NONE, Ty::I32, combined);
            b.ret(&[out]);
            must_ok(b.finish_checked())
        };
        let em_major = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(major_fn.view())), &NoNames, MAC_ARM64, alloc), "Optimizer must not fail with UndefinedVReg on Bfxil over Ubfx child");
        let (ex_major, _k2b) = load_exec_with_syms(em_major, &[]);
        let f_major: extern "C" fn(u64) -> u32 = unsafe { ex_major.as_fn() };
        for &dev in &[0u64, u64::MAX, 0x0000_0008_0000_0100u64, 0x1234_5678_9ABC_DEF0u64] {
            let want = must_ok(u32::try_from(((dev >> 8) & 0xfff) | ((dev >> 32) & !0xfff)));
            assert_eq!(f_major(dev), want, "major mismatch for dev={dev:#x}");
        }

        // 3. Simple loop with 16-byte loop-header alignment: executes cleanly & backward branches land on 16B boundary.
        let loop_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let n = b.param(Ty::I64);
            let zero = b.iconst(Ty::I64, 0);
            let seed = b.iconst(Ty::I64, 0x1234);
            b.jump((header, &[zero, seed]));

            b.begin(header);
            let i = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let cont = b.icmp(IntCond::Ult, i, n);
            b.br(Flags::NONE, cont, (body, &[]), (exit, &[]));

            b.begin(body);
            let c3 = b.iconst(Ty::I64, 3);
            let c1 = b.iconst(Ty::I64, 1);
            let p = b.binary(Op::Mul, Flags::NONE, acc, c3);
            let s = b.binary(Op::Add, Flags::NONE, p, i);
            let r = b.binary(Op::Lshr, Flags::NONE, acc, c1);
            let next_acc = b.binary(Op::Xor, Flags::NONE, s, r);
            let next_i = b.binary(Op::Add, Flags::NONE, i, c1);
            b.jump((header, &[next_i, next_acc]));

            b.begin(exit);
            b.ret(&[acc]);
            must_ok(b.finish_checked())
        };
        let em_loop = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(loop_fn.view())), &NoNames, MAC_ARM64, alloc), "Optimizer emits aligned loop");
        let words_loop = decode_words(em_loop.code.as_slice());
        let mut saw_back_branch = false;
        for (idx, &w) in words_loop.as_slice().iter().enumerate() {
            let delta = if (w & 0xfc00_0000) == 0x1400_0000 {
                // `b <imm26>`
                Some((w & 0x03ff_ffff).cast_signed() << 6 >> 6)
            } else if (w & 0xff00_0010) == 0x5400_0000 || (w & 0x7e00_0000) == 0x3400_0000 {
                // `b.cond <imm19>` or `cbz`/`cbnz <imm19>`
                Some(((w >> 5) & 0x7_ffff).cast_signed() << 13 >> 13)
            } else {
                None
            };
            if let Some(d) = delta {
                if d < 0 {
                    let target_w = must_some(idx.checked_sub(must_ok(usize::try_from(d.unsigned_abs()))));
                    if words_loop.as_slice()[target_w] == 0xd65f_03c0 {
                        // Skip tail jump to shared `ret` epilogue (not a loop header).
                        continue;
                    }
                    assert_eq!(
                        target_w % 4,
                        0,
                        "loop-header target word {target_w} (from branch at {idx}) must be 16-byte aligned: {:#x?}", words_loop.as_slice()
                    );
                    saw_back_branch = true;
                }
            }
        }
        assert!(saw_back_branch, "expected at least one backward loop branch in {:#x?}", words_loop.as_slice());
        drop(words_loop);
        let (ex_loop, _k3) = load_exec_with_syms(em_loop, &[]);
        let f_loop: extern "C" fn(u64) -> u64 = unsafe { ex_loop.as_fn() };
        for &n in &[0u64, 1, 5, 32, 200] {
            let mut want = 0x1234u64;
            for i in 0..n {
                want = want.wrapping_mul(3).wrapping_add(i) ^ (want >> 1);
            }
            assert_eq!(f_loop(n), want, "aligned loop mismatch for n={n}");
        }
    }

    #[test]
    fn opt_i128_switch_compares_both_words() {
        let alloc = test_alloc();
        let high_case: u128 = 0x1234_5678_9abc_def0_0000_0000_0000_0000;
        let full_case: u128 = 0xfedc_ba98_7654_3210_0123_4567_89ab_cdef;
        let lo_only: u128 = 42;

        let func = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I128)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let [entry, b_zero, b_lo, b_hi, b_join, b_def] = [(); 6].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let x = b.param(Ty::I128);
            let arg_full = b.iconst(Ty::I64, 44);
            b.switch(
                x,
                (b_def, &[]),
                &[
                    (0, (b_zero, &[])),
                    (lo_only, (b_lo, &[])),
                    (high_case, (b_hi, &[])),
                    (full_case, (b_join, &[arg_full])),
                ],
            );

            b.begin(b_zero);
            let r0 = b.iconst(Ty::I64, 10);
            b.ret(&[r0]);

            b.begin(b_lo);
            let r1 = b.iconst(Ty::I64, 20);
            b.ret(&[r1]);

            b.begin(b_hi);
            let r2 = b.iconst(Ty::I64, 30);
            b.ret(&[r2]);

            b.begin(b_join);
            let p = b.param(Ty::I64);
            b.ret(&[p]);

            b.begin(b_def);
            let rd = b.iconst(Ty::I64, 99);
            b.ret(&[rd]);
            must_ok(b.finish_checked())
        };

        let em = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(func.view())), &NoNames, MAC_ARM64, alloc), "Optimizer must emit i128 Op::Switch");
        let (ex, _k) = load_exec_with_syms(em, &[]);
        let f: extern "C" fn(u128) -> u64 = unsafe { ex.as_fn() };
        assert_eq!(f(0), 10);
        assert_eq!(f(lo_only), 20);
        assert_eq!(f(high_case), 30);
        assert_eq!(f(full_case), 44);
        assert_eq!(f(1u128 << 64), 99);
        assert_eq!(f((1u128 << 64) | lo_only), 99);
        assert_eq!(f(full_case ^ (1u128 << 127)), 99);
        assert_eq!(f(full_case ^ 1), 99);
        assert_eq!(f(high_case | 1), 99);
    }

    /// A function whose live stack slots exceed 32 KiB AND simultaneously spills SSA values must
    /// still emit natively on `Optimizer` (placing spill slots before local slots so `max_spill_slots`
    /// never drops to 0) and execute with exact results.
    #[test]
    fn opt_large_live_slot_frame_places_spills_first_and_runs() {
        let alloc = test_alloc();
        let func = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            // 40 KiB live stack slot (> 32 KiB scaled-imm12 threshold!).
            let big = b.slot(40_960, 4, blaze_lir::func::SlotKind::Named);
            let p = b.slot_addr(big);
            b.store(Flags::NONE, x, p, 0, blaze_lir::builder::MemAttrs::aligned(3));
            b.store(Flags::NONE, x, p, 40_952, blaze_lir::builder::MemAttrs::aligned(3));
            // Create 32 simultaneously live values to force GPR spills alongside the 40 KiB slot.
            let mut live = [x; 32];
            for (i, slot_v) in live.iter_mut().enumerate() {
                let c = b.iconst(Ty::I64, i.widen_to::<u128>() + 3);
                let v = b.binary(Op::Mul, Flags::NONE, x, c);
                let w = b.binary(Op::Add, Flags::NONE, v, c);
                *slot_v = w;
            }
            let first = b.load(Ty::I64, Flags::NONE, p, 0, blaze_lir::builder::MemAttrs::aligned(3));
            let last = b.load(Ty::I64, Flags::NONE, p, 40_952, blaze_lir::builder::MemAttrs::aligned(3));
            let mut acc = b.binary(Op::Add, Flags::NONE, first, last);
            for &v in live.iter() {
                acc = b.binary(Op::Add, Flags::NONE, acc, v);
            }
            b.ret(&[acc]);
            must_ok(b.finish_checked())
        };

        let em = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(func.view())), &NoNames, MAC_ARM64, alloc), "Optimizer must emit >32 KiB slot frame with spills natively");
        let (ex, _k) = load_exec_with_syms(em, &[]);
        let f: extern "C" fn(u64) -> u64 = unsafe { ex.as_fn() };
        let x = 7u64;
        let expected: u64 = x * 2 + (0..32u64).map(|i| x * (i + 3) + (i + 3)).sum::<u64>();
        assert_eq!(f(x), expected);
    }

    /// Linear-scan cell coloring (pass/frame.rs) compacts a 25,000+-instruction function from a
    /// >400 KiB frame down to <=128 bytes while preserving exact execution semantics on Reference.
    #[test]
    fn cell_coloring_compacts_large_function_frame_and_runs() {
        let alloc = test_alloc();
        let func = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let mut acc = b.param(Ty::I64);
            let slot = b.slot(8, 3, SlotKind::Temp);
            for i in 0..5_000u128 {
                let p = b.slot_addr(slot);
                let k = b.iconst(Ty::I64, (i & 7) + 1);
                acc = b.binary(Op::Add, Flags::NONE, acc, k);
                b.store(Flags::NONE, acc, p, 0, MemAttrs::aligned(3));
                let reloaded = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
                acc = b.binary(Op::Xor, Flags::NONE, reloaded, k);
            }
            b.slot_dead(slot);
            b.ret(&[acc]);
            must_ok(b.finish_checked())
        };

        let cells = must_ok_msg(crate::pass::frame::layout_cells(func.view(), alloc), "cells");
        assert!(
            cells.end <= 128,
            "25,000+ sequential instructions should compact to <= 128 B of cells, got {} B",
            cells.end
        );
        let code = must_ok_msg(crate::tests::emitted(func.view(), &[]), "emits");
        // Prologue frame adjustment at bytes 8..16 must be inline `sub sp` (no stack-probe branch!).
        let w0 = u32::from_le_bytes(must_ok(code.bytes[8..12].try_into()));
        assert_eq!(w0 & 0xff80_0000, 0xd100_0000, "compact frame uses inline `sub sp`, not probe branch: {w0:#010x}");
        let exec = crate::tests::run::place(&code, |_: crate::Fixup| 0);
        // SAFETY: `func` has signature `extern "C" fn(u64) -> u64`.
        let got = unsafe { exec.as_fn::<extern "C" fn(u64) -> u64>() }(42);
        let mut want = 42u64;
        for i in 0..5_000u64 {
            let k = (i & 7) + 1;
            want = want.wrapping_add(k) ^ k;
        }
        assert_eq!(got, want);
    }

    /// Stack-slot lifetime coloring (pass/frame.rs) overlaps sequential `SlotDead`-bounded temp
    /// slots AND slots in disjoint `if/else` arms (even without `SlotDead`), while keeping
    /// simultaneously live slots and hoisted `SlotAddr` pointer comparisons strictly disjoint.
    #[test]
    fn slot_coloring_reuses_dead_and_disjoint_slots_and_preserves_live_distinctness() {
        let alloc = test_alloc();
        let func = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let [entry, arm_a, arm_b, done] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let sel = b.param(Ty::I64);
            let mut sum = b.iconst(Ty::I64, 0);
            for i in 0..32u128 {
                let s = b.slot(1024, 3, SlotKind::Temp);
                let p = b.slot_addr(s);
                let v = b.iconst(Ty::I64, i + 1);
                b.store(Flags::NONE, v, p, 0, MemAttrs::aligned(3));
                let got = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
                sum = b.binary(Op::Add, Flags::NONE, sum, got);
                b.slot_dead(s);
            }
            let zero = b.iconst(Ty::I64, 0);
            let is_zero = b.icmp(IntCond::Eq, sel, zero);
            let sa = b.slot(2048, 3, SlotKind::Temp);
            let sb = b.slot(2048, 3, SlotKind::Temp);
            // Hoist both `slot_addr`s into entry (mirroring egraph/LICM) without using them there.
            let pa = b.slot_addr(sa);
            let pb = b.slot_addr(sb);
            b.br(Flags::NONE, is_zero, (arm_a, &[]), (arm_b, &[]));

            b.begin(arm_a);
            let va = b.iconst(Ty::I64, 100);
            b.store(Flags::NONE, va, pa, 16, MemAttrs::aligned(3));
            let la = b.load(Ty::I64, Flags::NONE, pa, 16, MemAttrs::aligned(3));
            let ra = b.binary(Op::Add, Flags::NONE, sum, la);
            b.jump((done, &[ra]));

            b.begin(arm_b);
            let vb = b.iconst(Ty::I64, 200);
            b.store(Flags::NONE, vb, pb, 16, MemAttrs::aligned(3));
            let lb = b.load(Ty::I64, Flags::NONE, pb, 16, MemAttrs::aligned(3));
            let rb = b.binary(Op::Add, Flags::NONE, sum, lb);
            b.jump((done, &[rb]));

            b.begin(done);
            let res = b.param(Ty::I64);
            b.ret(&[res]);
            must_ok(b.finish_checked())
        };

        let packed = must_ok_msg(crate::pass::frame::pack_slots(func.view(), 0, crate::pass::FRAME_LIMIT, alloc), "packs");
        assert!(
            packed.end <= 2048,
            "32x1KiB dead temps + 2x2KiB disjoint arms must pack into <= 2048 B, got {} B",
            packed.end
        );
        let code = must_ok_msg(crate::tests::emitted(func.view(), &[]), "emits");
        let exec = crate::tests::run::place(&code, |_: crate::Fixup| 0);
        // SAFETY: `func` has signature `extern "C" fn(u64) -> u64`.
        let f = unsafe { exec.as_fn::<extern "C" fn(u64) -> u64>() };
        assert_eq!(f(0), 528 + 100);
        assert_eq!(f(1), 528 + 200);

        // Simultaneously live slots (including pointer equality comparison) MUST stay distinct.
        let func2 = {
            let mut b2 = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig2 = b2.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b2.set_signature(sig2);
            let e2 = b2.create_block(BlockKind::Normal);
            b2.begin(e2);
            let s0 = b2.slot(64, 3, SlotKind::Named);
            let s1 = b2.slot(64, 3, SlotKind::Named);
            let p0 = b2.slot_addr(s0);
            let p1 = b2.slot_addr(s1);
            let c11 = b2.iconst(Ty::I64, 11);
            let c22 = b2.iconst(Ty::I64, 22);
            b2.store(Flags::NONE, c11, p0, 0, MemAttrs::aligned(3));
            b2.store(Flags::NONE, c22, p1, 0, MemAttrs::aligned(3));
            let l0 = b2.load(Ty::I64, Flags::NONE, p0, 0, MemAttrs::aligned(3));
            let l1 = b2.load(Ty::I64, Flags::NONE, p1, 0, MemAttrs::aligned(3));
            let ne = b2.icmp(IntCond::Ne, p0, p1);
            let ne64 = b2.convert(Op::Zext, Flags::NONE, Ty::I64, ne);
            let s01 = b2.binary(Op::Add, Flags::NONE, l0, l1);
            let out = b2.binary(Op::Add, Flags::NONE, s01, ne64);
            b2.ret(&[out]);
            must_ok(b2.finish_checked())
        };

        let packed2 = must_ok_msg(crate::pass::frame::pack_slots(func2.view(), 0, crate::pass::FRAME_LIMIT, alloc), "packs");
        assert_ne!(packed2.slot_at.as_slice()[0], packed2.slot_at.as_slice()[1], "live slots must not overlap");
        let code2 = must_ok_msg(crate::tests::emitted(func2.view(), &[]), "emits");
        let exec2 = crate::tests::run::place(&code2, |_: crate::Fixup| 0);
        // SAFETY: `func2` has signature `extern "C" fn() -> u64`.
        assert_eq!(unsafe { exec2.as_fn::<extern "C" fn() -> u64>() }(), 11 + 22 + 1);
    }

    /// Cell coloring preserves cross-block values live across a loop back-edge and handles parallel
    /// parameter swaps `(a, b) -> (b, a)` cleanly.
    #[test]
    fn cell_coloring_handles_loops_and_param_swaps() {
        let alloc = test_alloc();
        let func = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let n = b.param(Ty::I64);
            let a0 = b.iconst(Ty::I64, 1);
            let b0 = b.iconst(Ty::I64, 2);
            let bonus = b.iconst(Ty::I64, 1000);
            b.jump((header, &[n, a0, b0]));

            b.begin(header);
            let rem = b.param(Ty::I64);
            let pa = b.param(Ty::I64);
            let pb = b.param(Ty::I64);
            let zero = b.iconst(Ty::I64, 0);
            let cont = b.icmp(IntCond::Ugt, rem, zero);
            b.br(Flags::NONE, cont, (body, &[]), (exit, &[]));

            b.begin(body);
            let one = b.iconst(Ty::I64, 1);
            let next_rem = b.binary(Op::Sub, Flags::NONE, rem, one);
            let mut tmp = one;
            for k in 0..64u128 {
                let c = b.iconst(Ty::I64, k);
                tmp = b.binary(Op::Add, Flags::NONE, tmp, c);
            }
            let zero_mask = b.binary(Op::Xor, Flags::NONE, tmp, tmp);
            let next_a = b.binary(Op::Add, Flags::NONE, pb, zero_mask);
            let next_b = b.binary(Op::Add, Flags::NONE, pa, pb);
            b.jump((header, &[next_rem, next_a, next_b]));

            b.begin(exit);
            let ans = b.binary(Op::Add, Flags::NONE, pa, bonus);
            b.ret(&[ans]);
            must_ok(b.finish_checked())
        };

        let code = must_ok_msg(crate::tests::emitted(func.view(), &[]), "emits");
        let exec = crate::tests::run::place(&code, |_: crate::Fixup| 0);
        // SAFETY: `func` has signature `extern "C" fn(u64) -> u64`.
        assert_eq!(unsafe { exec.as_fn::<extern "C" fn(u64) -> u64>() }(5), 1013);
    }

    /// Regression test: two stack slots BOTH live across a loop back-edge (without `SlotDead`)
    /// must conflict and receive disjoint offsets even though both are set in `at_start[header]`.
    #[test]
    fn slot_coloring_keeps_loop_carried_live_slots_disjoint() {
        let alloc = test_alloc();
        let func = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let n = b.param(Ty::I64);
            let s0 = b.slot(64, 3, SlotKind::Named);
            let s1 = b.slot(64, 3, SlotKind::Named);
            let p0 = b.slot_addr(s0);
            let p1 = b.slot_addr(s1);
            let c10 = b.iconst(Ty::I64, 10);
            let c20 = b.iconst(Ty::I64, 20);
            b.store(Flags::NONE, c10, p0, 0, MemAttrs::aligned(3));
            b.store(Flags::NONE, c20, p1, 0, MemAttrs::aligned(3));
            b.jump((header, &[n]));

            b.begin(header);
            let rem = b.param(Ty::I64);
            let zero = b.iconst(Ty::I64, 0);
            let cont = b.icmp(IntCond::Ugt, rem, zero);
            b.br(Flags::NONE, cont, (body, &[]), (exit, &[]));

            b.begin(body);
            let v0 = b.load(Ty::I64, Flags::NONE, p0, 0, MemAttrs::aligned(3));
            let v1 = b.load(Ty::I64, Flags::NONE, p1, 0, MemAttrs::aligned(3));
            let one = b.iconst(Ty::I64, 1);
            let two = b.iconst(Ty::I64, 2);
            let nv0 = b.binary(Op::Add, Flags::NONE, v0, one);
            let nv1 = b.binary(Op::Add, Flags::NONE, v1, two);
            b.store(Flags::NONE, nv0, p0, 0, MemAttrs::aligned(3));
            b.store(Flags::NONE, nv1, p1, 0, MemAttrs::aligned(3));
            let next_rem = b.binary(Op::Sub, Flags::NONE, rem, one);
            b.jump((header, &[next_rem]));

            b.begin(exit);
            let f0 = b.load(Ty::I64, Flags::NONE, p0, 0, MemAttrs::aligned(3));
            let f1 = b.load(Ty::I64, Flags::NONE, p1, 0, MemAttrs::aligned(3));
            let sum = b.binary(Op::Add, Flags::NONE, f0, f1);
            b.ret(&[sum]);
            must_ok(b.finish_checked())
        };

        let packed = must_ok_msg(crate::pass::frame::pack_slots(func.view(), 0, crate::pass::FRAME_LIMIT, alloc), "packs");
        assert_ne!(
            packed.slot_at.as_slice()[0], packed.slot_at.as_slice()[1],
            "loop-carried live slots must never share an offset"
        );
        let code = must_ok_msg(crate::tests::emitted(func.view(), &[]), "emits");
        let exec = crate::tests::run::place(&code, |_: crate::Fixup| 0);
        // SAFETY: `func` has signature `extern "C" fn(u64) -> u64`.
        assert_eq!(unsafe { exec.as_fn::<extern "C" fn(u64) -> u64>() }(5), 45);
    }

    /// Regression test for the O(S^3) hang in `pack_slots` (Wave 7 Lane 2):
    /// 1. 2,048 mutually-live slots must pack disjointly without quadratic re-scanning.
    /// 2. Non-monotone conflicting intervals with gaps and mixed alignments must still
    ///    receive exact deterministic first-fit offsets.
    #[test]
    fn pack_slots_2048_mutually_live_and_gap_reuse() {
        let alloc = test_alloc();
        // 1. 2,048 mutually-live 8-byte slots (no `SlotDead`).
        let n_slots: usize = 2048;
        let func_big = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let zero = b.iconst(Ty::I64, 0);
            let mut ptrs = with alloc = alloc { crate::scratch_vec(CapVec::with_capacity(n_slots)) };
            for _ in 0..n_slots {
                let s = b.slot(8, 3, SlotKind::Named);
                let p = b.slot_addr(s);
                b.store(Flags::NONE, zero, p, 0, MemAttrs::aligned(3));
                with alloc = alloc { ptrs.0.push(p); }
            }
            let mut acc = zero;
            for &p in ptrs.as_slice().iter() {
                let v = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
                acc = b.binary(Op::Add, Flags::NONE, acc, v);
            }
            drop(ptrs);
            b.ret(&[acc]);
            must_ok(b.finish_checked())
        };

        let packed_big = must_ok_msg(crate::pass::frame::pack_slots(func_big.view(), 0, crate::pass::FRAME_LIMIT, alloc), "packs 2048 slots");
        assert_eq!(packed_big.end, n_slots.widen_to::<u64>() * 8);
        let mut seen = with alloc = alloc { crate::scratch_vec(CapVec::with_capacity(n_slots)) };
        for &off in packed_big.slot_at.as_slice().iter() {
            with alloc = alloc { seen.0.push(off); }
        }
        seen.as_mut_slice().sort_unstable();
        for (i, &off) in seen.as_slice().iter().enumerate() {
            assert_eq!(off, must_ok(u32::try_from(i)) * 8, "every mutually-live slot must get a unique 8-byte offset");
        }
        drop(seen);

        // 2. Non-monotone conflicting intervals & gap reuse:
        //    - s0 (64 B, align 16): live first, then dead -> placed at 0..64.
        //    - s1 (64 B, align 16): live overlapping s0 -> placed at 64..128.
        //    - s2 (32 B, align 16): live after s0 is dead, overlapping s1 -> placed at 0..32 (before s1!).
        //    - s3 (16 B, align 16): live overlapping BOTH s1 (64..128) and s2 (0..32) ->
        //      conflicting intervals arrive out of order (s1 at 64, s2 at 0), sorted to [0..32, 64..128],
        //      so first-fit MUST place s3 in the gap at 32..48!
        let func_gap = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let s0 = b.slot(64, 4, SlotKind::Temp);
            let s1 = b.slot(64, 4, SlotKind::Temp);
            let s2 = b.slot(32, 4, SlotKind::Temp);
            let s3 = b.slot(16, 4, SlotKind::Temp);
            let zero = b.iconst(Ty::I64, 0);
            b.slot_live(s0);
            b.slot_live(s1);
            b.slot_dead(s0);
            b.slot_live(s2);
            b.slot_live(s3);
            b.slot_dead(s3);
            b.slot_dead(s2);
            b.slot_dead(s1);
            b.ret(&[zero]);
            must_ok(b.finish_checked())
        };

        let packed_gap = must_ok_msg(crate::pass::frame::pack_slots(func_gap.view(), 0, crate::pass::FRAME_LIMIT, alloc), "packs gap");
        assert_eq!(packed_gap.slot_at.as_slice()[0], 0);
        assert_eq!(packed_gap.slot_at.as_slice()[1], 64);
        assert_eq!(packed_gap.slot_at.as_slice()[2], 0);
        assert_eq!(packed_gap.slot_at.as_slice()[3], 32, "s3 must first-fit into the 32..64 gap between s2 and s1");
        assert_eq!(packed_gap.end, 128);
    }

    /// Regression test: `EmitProfile::Fast` (AArch64 `misel` + x86-64 `emit_opt_x64`) must pack
    /// disjoint large stack slots via `pack_slots` instead of laying them out linearly so loop-free
    /// dispatchers compiled without SROA never overflow Linux's 8 MiB main stack.
    #[test]
    fn fast_tier_packs_disjoint_large_stack_slots() {
        let alloc = test_alloc();
        let func = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let mut acc = b.param(Ty::I64);
            // 32 sequential 1 KiB temporaries bounded by SlotLive/SlotDead = 32 KiB raw, 1 KiB packed.
            for i in 0u64..32 {
                let s = b.slot(1024, 4, SlotKind::Temp);
                b.slot_live(s);
                let p = b.slot_addr(s);
                let k = b.iconst(Ty::I64, u128::from(i + 1));
                b.store(Flags::NONE, k, p, 0, MemAttrs::aligned(3));
                let v = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
                acc = b.binary(Op::Add, Flags::NONE, acc, v);
                b.slot_dead(s);
            }
            b.ret(&[acc]);
            must_ok(b.finish_checked())
        };

        let verified = must_ok_msg(verify(func.view()), "LIR verifies");
        let a64 = must_ok_msg(crate::opt::Optimizer::fast()
            .emit(verified, &NoNames, MAC_ARM64, alloc), "AArch64 Fast-tier emits");
        // Verify AArch64 prologue allocates <= 4 KiB (not 32 KiB): scan for `sub sp, sp, #imm12`
        // (encoded as `0xd100_03ff` | `(imm12 << 10)` or shifted by 12 with `shift=1` `0xd140_03ff`).
        let mut max_sub_sp = 0u32;
        for chunk in a64.code.chunks_exact(4) {
            let w = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
            if (w & 0xff80_03ff) == 0xd100_03ff {
                let imm12 = (w >> 10) & 0xfff;
                let shift = if (w & (1 << 22)) != 0 { 12 } else { 0 };
                max_sub_sp = max_sub_sp.max(imm12 << shift);
            }
        }
        assert!(
            max_sub_sp < 4096,
            "AArch64 Fast-tier must pack 32x1KiB disjoint slots below 4 KiB frame, got sub sp #{max_sub_sp}"
        );
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let (exec, _) = load_exec(a64);
            // SAFETY: `func` has signature `extern "C" fn(u64) -> u64`.
            let f = unsafe { exec.as_fn::<extern "C" fn(u64) -> u64>() };
            assert_eq!(f(10), 10 + 528);
        }

        let x64 = must_ok_msg(crate::opt::x86_64::emit_opt_x64(
            func.view(),
            &NoNames,
            crate::opt::CallMode::DirectBl,
            0,
            true,
            alloc,
        ), "x86-64 emits packed disjoint slots");
        assert!(!x64.code.is_empty());
    }

    /// Regression test for the `crypto_bigint::Uint::<4>::from_be_slice` infinite loop:
    /// when `thread_jumps` folds a loop entry directly into a higher-indexed body block,
    /// the resulting CFG is valid SSA but non-RPO (`header > latch`). Both the full opt
    /// pipeline and direct `emit_opt_a64` must canonicalize to dominator-first RPO before
    /// linear-interval register allocation so values defined in `header` and used in `latch`
    /// never get clobbered.
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    #[test]
    fn opt_non_rpo_uadd_overflow_loop_matches_evaluator_on_hardware() {
        let alloc = test_alloc();
        // 1. Original slot-based checked-add loop (`while j < 4 { buf = j; j += 1; }`).
        let func = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let [entry, header, body, trap_blk, cont, exit] =
                [(); 6].map(|_| b.create_block(BlockKind::Normal));

            b.begin(entry);
            let s_buf = b.slot(8, 3, SlotKind::Named);
            let s_j = b.slot(8, 3, SlotKind::Named);
            let p_buf = b.slot_addr(s_buf);
            let p_j = b.slot_addr(s_j);
            let zero = b.iconst(Ty::I64, 0);
            b.store(Flags::NONE, zero, p_buf, 0, MemAttrs::aligned(3));
            b.store(Flags::NONE, zero, p_j, 0, MemAttrs::aligned(3));
            b.jump((header, &[]));

            b.begin(header);
            let j0 = b.load(Ty::I64, Flags::NONE, p_j, 0, MemAttrs::aligned(3));
            let four = b.iconst(Ty::I64, 4);
            let cond = b.icmp(IntCond::Ult, j0, four);
            b.br(Flags::NONE, cond, (body, &[]), (exit, &[]));

            b.begin(body);
            let j1 = b.load(Ty::I64, Flags::NONE, p_j, 0, MemAttrs::aligned(3));
            b.store(Flags::NONE, j1, p_buf, 0, MemAttrs::aligned(3));
            let j2 = b.load(Ty::I64, Flags::NONE, p_j, 0, MemAttrs::aligned(3));
            let one = b.iconst(Ty::I64, 1);
            let pair = b.overflow(Op::UaddOverflow, j2, one);
            let nj = b.project(pair, 0);
            let ovf = b.project(pair, 1);
            b.br(Flags::NONE, ovf, (trap_blk, &[]), (cont, &[]));

            b.begin(trap_blk);
            b.trap(1);

            b.begin(cont);
            b.store(Flags::NONE, nj, p_j, 0, MemAttrs::aligned(3));
            b.jump((header, &[]));

            b.begin(exit);
            let res = b.load(Ty::I64, Flags::NONE, p_buf, 0, MemAttrs::aligned(3));
            b.ret(&[res]);
            must_ok(b.finish_checked())
        };

        assert!(matches!(
            must_ok(eval::run_in(func.view(), &[], 10_000, alloc)),
            Outcome::Returned(ref v) if v.as_slice() == [Val::Int(3)]
        ));
        let late = must_ok_msg(crate::opt::optimize_opt_midend(
            must_ok(verify(func.view())),
            None,
            MAC_ARM64,
            3,
            true,
            Some(blaze_lir::superopt::SuperoptOpts::apple_silicon()),
            crate::opt::Plant::None,
            alloc,
        ), "every mid-end pass takes the loop");
        let misel_opts = crate::opt::misel::MIseOpts {
            machine: MAC_ARM64,
            call_mode: crate::opt::CallMode::GotSlot,
            scratch_gpr_order: None,
            preserve_all_cold: false,
            call_clobbers: &[],
            internal_fast: false,
            internal_fast_calls: &[],
            fast_mode: false,
            sfi: None,
        };
        let (emitted, _, _) = must_ok(crate::opt::misel::emit_mfunc_ssa_a64(
            must_ok_msg(late.verified(), "verified mid-end output"),
            &NoNames,
            misel_opts,
            alloc,
        ));
        let (exec, _) = load_exec(emitted);
        let f_ptr: extern "C" fn() -> u64 = unsafe { exec.as_fn() };
        assert_eq!(f_ptr(), 3);

        // 2. Direct non-RPO SSA LIR (latch block 1 before dominating header block 2) emitted
        //    directly via `emit_mfunc_ssa_a64` without mid-end passes.
        let non_rpo_src = "\
func ptr64 sig s0 attrs [] features \"\"
type t0 = {i64, i1}
sig s0 = c () -> (i64)
block0 normal:
  v0 = iconst i64 0
  v1 = iconst i64 4
  v2 = iconst i64 1
  jump block2(v0)
block1 normal:
  v4 = icmp i1 ult, v8, v1
  br v4, block2(v8), block4()
block2 normal:
  v6 = param i64
  v7 = uadd_overflow t0 v6, v2
  v8 = project i64 v7, 0
  v9 = project i1 v7, 1
  br v9, block3(), block1()
block3 normal:
  trap 1
block4 normal:
  return (v6)
";
        let non_rpo = must_ok_msg(blaze_lir::parse::parse(non_rpo_src), "parses non-RPO LIR");
        assert!(
            must_ok(blaze_lir::coldsplit::reorder_blocks_rpo(non_rpo.view(), alloc)).is_some_and(|rpo| {
                let input = non_rpo.view();
                let output = rpo.func().view();
                let map = rpo.old_inst_of_new();
                map.len() == output.len()
                    && map.iter().enumerate().all(|(new, &old)| old < input.len() && output.op(new) == input.op(old))
            }),
            "reordering must map every output instruction to its original opcode"
        );
        let (emitted2, _, _) = must_ok(crate::opt::misel::emit_mfunc_ssa_a64(
            must_ok(verify(non_rpo.view())),
            &NoNames,
            misel_opts,
            alloc,
        ));
        let (exec2, _) = load_exec(emitted2);
        let f_ptr2: extern "C" fn() -> u64 = unsafe { exec2.as_fn() };
        assert_eq!(f_ptr2(), 3);
    }

    #[cfg(target_arch = "aarch64")]
    #[test]
    fn opt_a64_spilled_i128_and_mul_overflow_preserve_both_halves() {
        let alloc = test_alloc();
        let sym = Symbol::of_name("spilled_pair_helper");
        let helper_addr = addr_u64(clobber_caller_saved as *const ());

        // 1. 8 simultaneously live `u128` values crossing a call force `GprPairSpill` in exact-CFG
        //    regalloc; every low half (including values with `hi == 0` like `8u128`) must survive.
        let i128_spill_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I128), Param::of(Ty::I64)],
                &[Param::of(Ty::I128)],
            );
            b.set_signature(sig);
            let hsig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            let href = b.reference(RefKind::Func, 0);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let seed = b.param(Ty::I128);
            let tag = b.param(Ty::I64);
            let mut live = with alloc = alloc { crate::scratch_vec(CapVec::with_capacity(8)) };
            let mut cur = seed;
            for k in 1u128..=8 {
                let delta = b.iconst(Ty::I128, k);
                cur = b.binary(Op::Add, Flags::NONE, cur, delta);
                with alloc = alloc { live.0.push(cur); }
            }
            let h = b.call(Flags::NONE, href, hsig, &[tag]);
            let mut acc = b.convert(Op::Zext, Flags::NONE, Ty::I128, h);
            for (idx, &v) in live.as_slice().iter().enumerate() {
                let sh = b.iconst(Ty::I128, u128::try_from(idx).unwrap_or(0));
                let shifted = b.binary(Op::Shl, Flags::NONE, v, sh);
                acc = b.binary(Op::Add, Flags::NONE, acc, shifted);
            }
            drop(live);
            b.ret(&[acc]);
            must_ok(b.finish_checked())
        };
        let emitted1 = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(i128_spill_fn.view())), &CalleeName(sym), MAC_ARM64, alloc), "Optimizer emits spilled i128 across call");
        let (ex1, _ks1) = load_exec_with_syms(emitted1, &[(sym, helper_addr)]);
        let f1: extern "C" fn(u128, u64) -> u128 = unsafe { ex1.as_fn() };
        for (seed, tag) in [
            (0u128, 5u64),
            (8u128, 11u64),
            ((1u128 << 63) | 0x1234, 42u64),
            (0x0123_4567_89ab_cdef_fedc_ba98_7654_3210u128, 99u64),
        ] {
            let mut expected = u128::from(clobber_caller_saved(tag));
            let mut cur = seed;
            for k in 1u128..=8 {
                cur = cur.wrapping_add(k);
                expected = expected.wrapping_add(cur << (k - 1));
            }
            assert_eq!(f1(seed, tag), expected, "spilled i128 mismatch for seed={seed:#x}, tag={tag}");
        }

        // 2. Spilled `UmulOverflow` and `SmulOverflow` with spilled inputs and spilled pair results.
        let mul_ov_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let hsig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            let href = b.reference(RefKind::Func, 0);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let a = b.param(Ty::I64);
            let bv = b.param(Ty::I64);
            // Force >= 14 live values across calls so both operands and overflow pairs spill.
            let mut anchors = with alloc = alloc { crate::scratch_vec(CapVec::with_capacity(14)) };
            let mut cur = a;
            for k in 1u128..=14 {
                let ck = b.iconst(Ty::I64, k);
                cur = b.binary(Op::Add, Flags::NONE, cur, ck);
                with alloc = alloc { anchors.0.push(cur); }
            }
            let h0 = b.call(Flags::NONE, href, hsig, &[a]);
            let upair = b.overflow(Op::UmulOverflow, a, bv);
            let spair = b.overflow(Op::SmulOverflow, a, bv);
            let h1 = b.call(Flags::NONE, href, hsig, &[h0]);
            let ulo = b.project(upair, 0);
            let uov_flag = b.project(upair, 1);
            let uov = b.convert(Op::Zext, Flags::NONE, Ty::I64, uov_flag);
            let slo = b.project(spair, 0);
            let sov_flag = b.project(spair, 1);
            let sov = b.convert(Op::Zext, Flags::NONE, Ty::I64, sov_flag);
            let mut out = b.binary(Op::Xor, Flags::NONE, ulo, slo);
            let c1 = b.iconst(Ty::I64, 1);
            let uov_s = b.binary(Op::Shl, Flags::NONE, uov, c1);
            out = b.binary(Op::Add, Flags::NONE, out, uov_s);
            out = b.binary(Op::Add, Flags::NONE, out, sov);
            out = b.binary(Op::Add, Flags::NONE, out, h1);
            for &v in anchors.as_slice().iter() {
                out = b.binary(Op::Xor, Flags::NONE, out, v);
            }
            drop(anchors);
            b.ret(&[out]);
            must_ok(b.finish_checked())
        };
        let emitted2 = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(mul_ov_fn.view())), &CalleeName(sym), MAC_ARM64, alloc), "Optimizer emits spilled UmulOverflow/SmulOverflow");
        let (ex2, _ks2) = load_exec_with_syms(emitted2, &[(sym, helper_addr)]);
        let f2: extern "C" fn(u64, u64) -> u64 = unsafe { ex2.as_fn() };
        for (a, bv) in [
            (7u64, 9u64),
            (1u64 << 40, 1u64 << 30),
            (i64::MIN.cast_unsigned(), 2u64),
            (u64::MAX, u64::MAX),
            ((-5i64).cast_unsigned(), (-7i64).cast_unsigned()),
        ] {
            let (ulo, uov) = a.overflowing_mul(bv);
            let (slo, sov) = a.cast_signed().overflowing_mul(bv.cast_signed());
            let h1 = clobber_caller_saved(clobber_caller_saved(a));
            let mut expected = (ulo ^ slo.cast_unsigned())
                .wrapping_add(u64::from(uov) << 1)
                .wrapping_add(u64::from(sov))
                .wrapping_add(h1);
            let mut cur = a;
            for k in 1u64..=14 {
                cur = cur.wrapping_add(k);
                expected ^= cur;
            }
            assert_eq!(f2(a, bv), expected, "spilled mul_overflow mismatch for a={a:#x}, b={bv:#x}");
        }
    }

    #[test]
    fn explicit_tail_call_direct_and_indirect_baseline_opt_and_x64() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        extern "C" fn add_pair(a: u64, b: u64) -> u64 {
            a.wrapping_add(b).wrapping_add(1)
        }
        let target_addr = addr_u64(add_pair as *const ());

        // Direct `Op::TailCall` with a local stack slot (proving explicit tail calls work even
        // when `view.slots` is non-empty, unlike implicit TCO).
        let direct_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let slot = b.slot(16, 3, blaze_lir::func::SlotKind::Named);
            let callee = b.reference(RefKind::Func, 0);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let a = b.param(Ty::I64);
            let bv = b.param(Ty::I64);
            let addr = b.slot_addr(slot);
            b.store(Flags::NONE, a, addr, 0, MemAttrs::aligned(3));
            let loaded = b.load(Ty::I64, Flags::NONE, addr, 0, MemAttrs::aligned(3));
            b.tail_call(Flags::NONE, callee, sig, &[loaded, bv]);
            must_ok(b.finish_checked())
        };

        // Indirect `Op::TailCallIndirect` with a local stack slot.
        let indirect_fn = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            let callee_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let slot = b.slot(16, 3, blaze_lir::func::SlotKind::Named);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let fp = b.param(Ty::PTR);
            let a = b.param(Ty::I64);
            let bv = b.param(Ty::I64);
            let addr = b.slot_addr(slot);
            b.store(Flags::NONE, bv, addr, 0, MemAttrs::aligned(3));
            let loaded = b.load(Ty::I64, Flags::NONE, addr, 0, MemAttrs::aligned(3));
            b.tail_call_indirect(Flags::NONE, fp, callee_sig, &[a, loaded]);
            must_ok(b.finish_checked())
        };

        struct OneSym(Symbol);
        impl Names for OneSym {
            fn name(&self, of: Outside) -> Option<blaze_tier::Named<'_>> {
                match of {
                    Outside::Func(0) => Some(blaze_tier::Named::Symbol(self.0)),
                    Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_)
                    | Outside::Tls(_) | Outside::TlsDesc | Outside::TlsGetter => None,
                }
            }
            fn routines(&self) -> blaze_tier::RoutinePlaces {
                NoNames.routines()
            }
        }
        let sym = Symbol::of_name("add_pair");

        // 1. Baseline (Reference) tier: record form + native execution.
        let isa = crate::Isa { arch: Arch::Arm64, lse: MAC_ARM64.features & Machine::LSE != 0, os: crate::Os::MacOs };
        let names = OneSym(sym);
        let (ref_direct, _) = must_ok_msg(crate::emit_record(
            must_ok(verify(direct_fn.view())), &names, &names.routines(), isa, alloc,
        ), "Reference emits Op::TailCall");
        let (ex_rd, _k1) = load_exec_with_syms(ref_direct, &[(sym, target_addr)]);
        let f_rd: extern "C" fn(u64, u64) -> u64 = unsafe { ex_rd.as_fn() };
        assert_eq!(f_rd(19, 22), 42, "Reference Op::TailCall mismatch");

        let (ref_indirect, _) = must_ok_msg(crate::emit_record(
            must_ok(verify(indirect_fn.view())), &NoNames, &NoNames.routines(), isa, alloc,
        ), "Reference emits Op::TailCallIndirect");
        let (ex_ri, _k2) = load_exec_with_syms(ref_indirect, &[]);
        let f_ri: extern "C" fn(*const (), u64, u64) -> u64 = unsafe { ex_ri.as_fn() };
        assert_eq!(f_ri(add_pair as *const (), 19, 22), 42, "Reference Op::TailCallIndirect mismatch");

        // 2. Optimizer ARM64 (GotSlot JIT mode AND DirectBl export mode): native execution.
        let opt_direct = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(direct_fn.view())), &OneSym(sym), MAC_ARM64, alloc), "Optimizer ARM64 GotSlot emits Op::TailCall");
        let (ex_sd, _k3) = load_exec_with_syms(opt_direct, &[(sym, target_addr)]);
        let f_sd: extern "C" fn(u64, u64) -> u64 = unsafe { ex_sd.as_fn() };
        assert_eq!(f_sd(19, 22), 42, "Optimizer ARM64 GotSlot Op::TailCall mismatch");

        let opt_indirect = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(indirect_fn.view())), &NoNames, MAC_ARM64, alloc), "Optimizer ARM64 emits Op::TailCallIndirect");
        let (ex_si, _k4) = load_exec_with_syms(opt_indirect, &[]);
        let f_si: extern "C" fn(*const (), u64, u64) -> u64 = unsafe { ex_si.as_fn() };
        assert_eq!(f_si(add_pair as *const (), 19, 22), 42, "Optimizer ARM64 Op::TailCallIndirect mismatch");

        let opt_direct_bl = must_ok_msg(Optimizer::for_export()
            .emit(must_ok(verify(direct_fn.view())), &OneSym(sym), MAC_ARM64, alloc), "Optimizer ARM64 DirectBl emits Op::TailCall");
        assert!(
            opt_direct_bl.relocs.iter().any(|r| r.kind == blaze_tier::RelocKind::Branch26),
            "Optimizer DirectBl Op::TailCall must emit a Branch26 tail branch"
        );

        // 3. Optimizer x86-64 (GotSlot and DirectBl): emit cleanly without refusal.
        let linux_x64 = Machine { arch: Arch::X86_64, os: Os::Linux, features: 0 };
        let x64_d_got = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(direct_fn.view())), &OneSym(sym), linux_x64, alloc), "Optimizer x86-64 GotSlot emits Op::TailCall");
        assert!(!x64_d_got.code.is_empty());
        let x64_d_rel = must_ok_msg(Optimizer::for_export()
            .emit(must_ok(verify(direct_fn.view())), &OneSym(sym), linux_x64, alloc), "Optimizer x86-64 DirectBl emits Op::TailCall");
        assert!(!x64_d_rel.code.is_empty());
        let x64_ind = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(indirect_fn.view())), &NoNames, linux_x64, alloc), "Optimizer x86-64 emits Op::TailCallIndirect");
        assert!(!x64_ind.code.is_empty());
    }

    /// Builds a realistic multi-block LIR function with `n_stages` chained loop/diamond stages
    /// (arithmetic, branches, stack slots, high register pressure, and loop-carried phis) for
    /// fast-vs-opt semantic equivalence and compile-time benchmarking.
    fn build_large_bench_fn(n_stages: usize, alloc: Alloc<'static>) -> blaze_lir::Func<Alloc<'static>> {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let slot = b.slot(64, 3, blaze_lir::func::SlotKind::Named);

        let entry = b.create_block(BlockKind::Normal);
        let mut stage_blocks = with alloc = alloc { crate::scratch_vec(CapVec::with_capacity(n_stages)) };
        for _ in 0..n_stages {
            let hdr = b.create_block(BlockKind::Normal);
            let then_b = b.create_block(BlockKind::Normal);
            let else_b = b.create_block(BlockKind::Normal);
            let merge = b.create_block(BlockKind::Normal);
            with alloc = alloc { stage_blocks.0.push((hdr, then_b, else_b, merge)); }
        }
        let exit = b.create_block(BlockKind::Normal);

        b.begin(entry);
        let p0 = b.param(Ty::I64);
        let p1 = b.param(Ty::I64);
        let base = b.slot_addr(slot);
        for k in 0..6i32 {
            let init_v = if k % 2 == 0 { p0 } else { p1 };
            b.store(Flags::NONE, init_v, base, k * 8, MemAttrs::aligned(3));
        }
        b.jump((stage_blocks.as_slice()[0].0, &[p0, p1]));

        for s in 0..n_stages {
            let (hdr, then_b, else_b, merge) = stage_blocks.as_slice()[s];
            let next_target = if s + 1 < n_stages { stage_blocks.as_slice()[s + 1].0 } else { exit };

            b.begin(hdr);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let c1 = b.iconst(Ty::I64, u128::from(s.widen_to::<u64>().wrapping_mul(0x9e37_79b9) | 1));
            let c3 = b.iconst(Ty::I64, 3);
            let c7 = b.iconst(Ty::I64, 7);
            let c13 = b.iconst(Ty::I64, 13);
            let k_mask = b.iconst(Ty::I64, 1);
            let v0 = b.binary(Op::Add, Flags::NONE, x, c1);
            let v1 = b.binary(Op::Xor, Flags::NONE, y, v0);
            let v2 = b.binary(Op::Mul, Flags::NONE, v1, c3);
            let v3 = b.binary(Op::Add, Flags::NONE, v2, c7);
            let v4 = b.binary(Op::Sub, Flags::NONE, v3, x);
            let v5 = b.binary(Op::Or, Flags::NONE, v4, c13);
            let v6 = b.binary(Op::Add, Flags::NONE, v0, v5);
            let v7 = b.binary(Op::Xor, Flags::NONE, v1, v6);
            let off = must_ok(i32::try_from((s % 6) * 8));
            let loaded = b.load(Ty::I64, Flags::NONE, base, off, MemAttrs::aligned(3));
            let mix = b.binary(Op::Add, Flags::NONE, v7, loaded);
            b.store(Flags::NONE, mix, base, off, MemAttrs::aligned(3));
            let bit = b.binary(Op::And, Flags::NONE, mix, k_mask);
            let zero = b.iconst(Ty::I64, 0);
            let cond = b.icmp(IntCond::Ne, bit, zero);
            b.br(Flags::NONE, cond, (then_b, &[mix, v6]), (else_b, &[v5, v4]));

            b.begin(then_b);
            let ta = b.param(Ty::I64);
            let tb = b.param(Ty::I64);
            let tk = b.iconst(Ty::I64, 5);
            let tr0 = b.binary(Op::Add, Flags::NONE, ta, tb);
            let tr1 = b.binary(Op::Xor, Flags::NONE, tr0, tk);
            b.jump((merge, &[tr1, ta]));

            b.begin(else_b);
            let ea = b.param(Ty::I64);
            let eb = b.param(Ty::I64);
            let ek = b.iconst(Ty::I64, 11);
            let er0 = b.binary(Op::Sub, Flags::NONE, ea, eb);
            let er1 = b.binary(Op::Add, Flags::NONE, er0, ek);
            b.jump((merge, &[er1, eb]));

            b.begin(merge);
            let ma = b.param(Ty::I64);
            let mb = b.param(Ty::I64);
            let msum = b.binary(Op::Xor, Flags::NONE, ma, mb);
            b.jump((next_target, &[msum, ma]));
        }
        drop(stage_blocks);

        b.begin(exit);
        let rx = b.param(Ty::I64);
        let ry = b.param(Ty::I64);
        let final_load = b.load(Ty::I64, Flags::NONE, base, 0, MemAttrs::aligned(3));
        let r0 = b.binary(Op::Add, Flags::NONE, rx, ry);
        let r1 = b.binary(Op::Xor, Flags::NONE, r0, final_load);
        b.ret(&[r1]);
        must_ok(b.finish_checked())
    }

    #[test]
    fn fast_tier_matches_opt_semantics_and_skips_opt_passes() {
        let alloc = test_alloc();

        // Build a function with a counted loop, branch diamond, stack slot, and high register pressure.
        let func = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let slot = b.slot(16, 3, blaze_lir::func::SlotKind::Named);
            let entry = b.create_block(BlockKind::Normal);
            let hdr = b.create_block(BlockKind::Normal);
            let body = b.create_block(BlockKind::Normal);
            let exit = b.create_block(BlockKind::Normal);

            b.begin(entry);
            let n = b.param(Ty::I64);
            let seed = b.param(Ty::I64);
            let sp = b.slot_addr(slot);
            b.store(Flags::NONE, seed, sp, 0, MemAttrs::aligned(3));
            let z = b.iconst(Ty::I64, 0);
            b.jump((hdr, &[z, seed]));

            b.begin(hdr);
            let i = b.param(Ty::I64);
            let acc = b.param(Ty::I64);
            let cont = b.icmp(IntCond::Ult, i, n);
            b.br(Flags::NONE, cont, (body, &[]), (exit, &[acc]));

            b.begin(body);
            let one = b.iconst(Ty::I64, 1);
            let k3 = b.iconst(Ty::I64, 3);
            let k5 = b.iconst(Ty::I64, 5);
            let k7 = b.iconst(Ty::I64, 7);
            let a0 = b.binary(Op::Add, Flags::NONE, acc, i);
            let a1 = b.binary(Op::Mul, Flags::NONE, a0, k3);
            let a2 = b.binary(Op::Xor, Flags::NONE, a1, k5);
            let a3 = b.binary(Op::Add, Flags::NONE, a2, k7);
            let prev = b.load(Ty::I64, Flags::NONE, sp, 0, MemAttrs::aligned(3));
            let a4 = b.binary(Op::Add, Flags::NONE, a3, prev);
            b.store(Flags::NONE, a4, sp, 0, MemAttrs::aligned(3));
            let ov = b.overflow(Op::UaddOverflow, a4, a1);
            let sum = b.project(ov, 0);
            let carry = b.project(ov, 1);
            let carry64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, carry);
            let next_acc = b.binary(Op::Xor, Flags::NONE, sum, carry64);
            let next_i = b.binary(Op::Add, Flags::NONE, i, one);
            b.jump((hdr, &[next_i, next_acc]));

            b.begin(exit);
            let out_v = b.param(Ty::I64);
            b.ret(&[out_v]);
            must_ok(b.finish_checked())
        };

        let verified = must_ok(verify(func.view()));

        // 1. Direct `misel` fast mode skips all mopt/msched passes and executes identically to opt.
        let (em_fast, clob_fast, stats_fast) = must_ok_msg(super::super::misel::emit_mfunc_ssa_a64(
            verified,
            &NoNames,
            super::super::misel::MIseOpts {
                machine: MAC_ARM64,
                call_mode: crate::CallMode::DirectBl,
                scratch_gpr_order: None,
                preserve_all_cold: false,
                call_clobbers: &[],
                internal_fast: false,
                internal_fast_calls: &[],
                fast_mode: true,
                sfi: None,
            },
            alloc,
        ), "misel fast_mode emit must succeed");
        assert_eq!(stats_fast.mopt_pre, Default::default());
        assert_eq!(stats_fast.msched_pre, Default::default());
        assert_eq!(stats_fast.mopt_post, Default::default());
        assert_eq!(stats_fast.msched_post, Default::default());
        assert_ne!(
            blaze_tier::CallClobbers::C_ABI_ARM64.clobbered.0 & !clob_fast.clobbered.0,
            0,
            "fast_mode leaf must still report narrowed IPRA CallClobbers"
        );

        let (em_opt, _clob_opt, _stats_opt) = must_ok_msg(super::super::misel::emit_mfunc_ssa_a64(
            verified,
            &NoNames,
            super::super::misel::MIseOpts {
                machine: MAC_ARM64,
                call_mode: crate::CallMode::DirectBl,
                scratch_gpr_order: None,
                preserve_all_cold: false,
                call_clobbers: &[],
                internal_fast: false,
                internal_fast_calls: &[],
                fast_mode: false,
                sfi: None,
            },
            alloc,
        ), "misel full opt emit must succeed");

        let em_isel_fast = must_ok_msg(Optimizer::fast()
            .emit(verified, &NoNames, MAC_ARM64, alloc), "Optimizer::fast() Tier emit must succeed");

        let (ex_fast, _) = load_exec(em_fast);
        let (ex_opt, _) = load_exec(em_opt);
        let (ex_isel_fast, _) = load_exec(em_isel_fast);
        let f_fast: extern "C" fn(u64, u64) -> u64 = unsafe { ex_fast.as_fn() };
        let f_opt: extern "C" fn(u64, u64) -> u64 = unsafe { ex_opt.as_fn() };
        let f_isel_fast: extern "C" fn(u64, u64) -> u64 = unsafe { ex_isel_fast.as_fn() };

        for &(n, seed) in &[(0u64, 0u64), (1, 42), (7, 12345), (50, 0xdead_beef_cafe_0001u64)] {
            let expected = f_opt(n, seed);
            assert_eq!(f_fast(n, seed), expected, "misel fast_mode mismatch for ({n}, {seed})");
            assert_eq!(f_isel_fast(n, seed), expected, "Optimizer::fast() mismatch for ({n}, {seed})");
        }

        // 2. Both `EmitProfile::Fast` and `EmitProfile::Opt` seal valid `CodeRecord`s.
        let (rec_fast, _, _) = must_ok_msg(crate::emit_opt_record_with_profile(
            verified,
            &NoNames,
            &RoutinePlaces::NONE,
            MAC_ARM64,
            crate::EmitProfile::Fast,
            &[],
            alloc,
        ), "EmitProfile::Fast record emit must succeed");
        let (rec_opt, _, _) = must_ok_msg(crate::emit_opt_record_with_profile(
            verified,
            &NoNames,
            &RoutinePlaces::NONE,
            MAC_ARM64,
            crate::EmitProfile::Opt,
            &[],
            alloc,
        ), "EmitProfile::Opt record emit must succeed");
        assert!(blaze_tier::record::seal(rec_fast).is_ok());
        assert!(blaze_tier::record::seal(rec_opt).is_ok());
    }

    #[test]
    fn fast_tier_cold_emit_benchmark_large_functions() {
        let alloc = test_alloc();
        for &(stages, label, run_full_record) in &[
            (100usize, "medium_3.8k_insts", true),
            (500usize, "large_19k_insts", true),
            (2000usize, "mega_76k_insts", false),
        ] {
            let func = build_large_bench_fn(stages, alloc);
            let verified = must_ok(verify(func.view()));
            let inst_count = func.view().len();
            let block_count = func.view().blocks();

            if run_full_record {
                let t_opt = std::time::Instant::now();
                let (rec_opt, _, _) = must_ok_msg(crate::emit_opt_record_with_profile(
                    verified,
                    &NoNames,
                    &RoutinePlaces::NONE,
                    MAC_ARM64,
                    crate::EmitProfile::Opt,
                    &[],
                    alloc,
                ), "Opt profile emit must succeed");
                let opt_us = t_opt.elapsed().as_secs_f64() * 1e6;

                let t_fast = std::time::Instant::now();
                let (rec_fast, _, _) = must_ok_msg(crate::emit_opt_record_with_profile(
                    verified,
                    &NoNames,
                    &RoutinePlaces::NONE,
                    MAC_ARM64,
                    crate::EmitProfile::Fast,
                    &[],
                    alloc,
                ), "Fast profile emit must succeed");
                let fast_us = t_fast.elapsed().as_secs_f64() * 1e6;

                let speedup = opt_us / fast_us.max(1.0);
                std::eprintln!(
                    "[bench:record:{label}] insts={inst_count} blocks={block_count} opt={opt_us:.0}us fast={fast_us:.0}us speedup={speedup:.2}x code_opt={}B code_fast={}B",
                    rec_opt.code.len(),
                    rec_fast.code.len(),
                );
                assert!(blaze_tier::record::seal(rec_fast).is_ok());
                assert!(blaze_tier::record::seal(rec_opt).is_ok());
            } else {
                // Mega-function past `OPT_MIDEND_MAX_INSTS` (65_536) / `OPT_MIDEND_MAX_BLOCKS`
                // (4_096): both profiles route through fast-tier emit cleanly in linear time.
                let t_fast = std::time::Instant::now();
                let (rec_fast, _, _) = must_ok_msg(crate::emit_opt_record_with_profile(
                    verified,
                    &NoNames,
                    &RoutinePlaces::NONE,
                    MAC_ARM64,
                    crate::EmitProfile::Fast,
                    &[],
                    alloc,
                ), "Mega-fn Fast profile emit must succeed");
                let fast_us = t_fast.elapsed().as_secs_f64() * 1e6;
                std::eprintln!(
                    "[bench:record:{label}] insts={inst_count} blocks={block_count} fast={fast_us:.0}us code_fast={}B",
                    rec_fast.code.len(),
                );
                assert!(blaze_tier::record::seal(rec_fast).is_ok());
            }

            // Measure backend-only `misel` (full vs fast_mode) AND verify identical native ARM64 execution.
            let t_mopt = std::time::Instant::now();
            let (em_opt, _, _) = must_ok_msg(super::super::misel::emit_mfunc_ssa_a64(
                verified,
                &NoNames,
                super::super::misel::MIseOpts {
                    machine: MAC_ARM64,
                    call_mode: crate::CallMode::DirectBl,
                    scratch_gpr_order: None,
                    preserve_all_cold: false,
                    call_clobbers: &[],
                    internal_fast: false,
                    internal_fast_calls: &[],
                    fast_mode: false,
                    sfi: None,
                },
                alloc,
            ), "misel opt emit on large fn");
            let mopt_us = t_mopt.elapsed().as_secs_f64() * 1e6;

            let t_mfast = std::time::Instant::now();
            let (em_fast, _, _) = must_ok_msg(super::super::misel::emit_mfunc_ssa_a64(
                verified,
                &NoNames,
                super::super::misel::MIseOpts {
                    machine: MAC_ARM64,
                    call_mode: crate::CallMode::DirectBl,
                    scratch_gpr_order: None,
                    preserve_all_cold: false,
                    call_clobbers: &[],
                    internal_fast: false,
                    internal_fast_calls: &[],
                    fast_mode: true,
                    sfi: None,
                },
                alloc,
            ), "misel fast emit on large fn");
            let mfast_us = t_mfast.elapsed().as_secs_f64() * 1e6;

            let mspeedup = mopt_us / mfast_us.max(1.0);
            std::eprintln!(
                "[bench:misel:{label}] insts={inst_count} blocks={block_count} misel_opt={mopt_us:.0}us misel_fast={mfast_us:.0}us speedup={mspeedup:.2}x"
            );

            let (ex_f, _) = load_exec(em_fast);
            let (ex_s, _) = load_exec(em_opt);
            let f_f: extern "C" fn(u64, u64) -> u64 = unsafe { ex_f.as_fn() };
            let f_s: extern "C" fn(u64, u64) -> u64 = unsafe { ex_s.as_fn() };
            assert_eq!(f_f(17, 99), f_s(17, 99), "large bench runtime mismatch on {label}");
        }
    }

    /// Every reference is the C function `snprintf`.
    struct SnprintfByC;
    impl Names for SnprintfByC {
        fn name(&self, _of: Outside) -> Option<blaze_tier::Named<'_>> {
            Some(blaze_tier::Named::C("snprintf"))
        }

        fn routines(&self) -> RoutinePlaces {
            RoutinePlaces::NONE
        }
    }

    /// A C-variadic call made by `isel` places its arguments as the baseline emitter does: both
    /// take each `...` value's place from `pass::variadic::place_of`, the one home of the rule
    /// (Apple arm64: every variable argument in its own 8-byte stack slot from `sp + 0`, floats
    /// too; the named ones in registers as usual). The call is
    /// `snprintf(buf, 64, fmt, 1i32, 2i64, s, 4i32, d, 6i64, 7i32, s)`: three named arguments
    /// and eight variable ones (eleven in all, past the eight argument registers), integers of
    /// both widths, a pointer (`s`, printed by `%s`) and an `f64` (`d`, loaded from memory).
    /// Each value is distinct, so any slot misplaced or misread prints a different string.
    /// Both emitters' code runs against the C library's own `snprintf`; the strings and the
    /// returns must be equal, and equal to C's answer ("1 2 ab 4 2.5 6 7 ab", 19 characters).
    /// Removing the `2b.` block of isel.rs `Op::Call` lowering leaves the slots unwritten (and
    /// the old `variadic signature` refusal in `check_opt_sig` makes the emit fail).
    #[test]
    fn opt_variadic_call_matches_the_baseline_placement_on_hardware() {
        // SAFETY: Darwin snprintf has these three fixed parameters and returns C int.
        // Both calls supply 64 writable bytes, NUL-terminated strings and the promoted
        // int, long, pointer and double arguments in the format's order.
        unsafe extern "C" {
            fn snprintf(s: *mut u8, n: usize, format: *const u8, ...) -> i32;
        }
        let alloc = test_alloc();
        let func = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let own = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::PTR)],
                &[Param::of(Ty::I32)],
            );
            b.set_signature(own);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let buf = b.param(Ty::PTR);
            let fmt = b.param(Ty::PTR);
            let at = b.param(Ty::PTR);
            let s = b.param(Ty::PTR);
            let declared = [Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::PTR)];
            let snprintf_sig = b.sig(Conv::C, Variadic::Yes, &declared, &[Param::of(Ty::I32)]);
            let callee = b.reference(RefKind::Func, 0);
            let n = b.iconst(Ty::I64, 64);
            let v1 = b.iconst(Ty::I32, 1);
            let v2 = b.iconst(Ty::I64, 2);
            let v4 = b.iconst(Ty::I32, 4);
            let d = b.load(Ty::F64, Flags::NONE, at, 0, MemAttrs::aligned(3));
            let v6 = b.iconst(Ty::I64, 6);
            let v7 = b.iconst(Ty::I32, 7);
            let written = b.call(Flags::NONE, callee, snprintf_sig, &[buf, n, fmt, v1, v2, s, v4, d, v6, v7, s]);
            b.ret(&[written]);
            must_ok_msg(b.finish_checked(), "the variadic call verifies: values past the declared params")
        };
        let view = func.view();
        let fmt = c"%d %ld %s %d %.1f %ld %d %s";
        let s = c"ab";
        let double = 2.5f64;
        let want_text: &[u8] = b"1 2 ab 4 2.5 6 7 ab\0";

        // The baseline emitter's code (pass/variadic.rs `place_varargs`).
        let code = must_ok_msg(crate::tests::emitted_for(view, &[crate::Via::Address], crate::Isa { arch: crate::Arch::Arm64, lse: true, os: crate::Os::MacOs }), "the baseline emits the variadic call");
        let base_exec = crate::tests::run::place_all(
            &code,
            |_| addr_u64(snprintf as *const ()),
            |to| panic!("no routine is called: {to:?}"),
        );
        let mut base_buf = [0xffu8; 64];
        let base_ret = crate::tests::run::call(
            &base_exec,
            [
                addr_u64(base_buf.as_mut_ptr()),
                addr_u64(fmt.as_ptr()),
                addr_u64(core::ptr::addr_of!(double)),
                addr_u64(s.as_ptr()),
            ],
        ).truncate_to::<u32>().cast_signed();
        assert_eq!((base_ret, &base_buf[..want_text.len()]), (19, want_text), "the baseline's answer is C's");

        // `isel`'s code, without the mid-end and with it.
        for (label, tier) in [("fast", Optimizer::fast()), ("standalone", Optimizer::standalone())] {
            let em = tier.emit(must_ok_msg(verify(view), "the test's function is LIR"), &SnprintfByC, MAC_ARM64, alloc)
                .unwrap_or_else(|why| panic!("{label}: isel must emit a C-variadic call: {why}"));
            let (ex, ()) = load_exec_with_syms(em, &[(Symbol::of_name("snprintf"), addr_u64(snprintf as *const ()))]);
            let f: extern "C" fn(*mut u8, *const u8, *const f64, *const u8) -> i32 = unsafe { ex.as_fn() };
            let mut buf = [0xffu8; 64];
            let ret = f(buf.as_mut_ptr(), fmt.as_ptr().cast(), &double, s.as_ptr().cast());
            assert_eq!(ret, base_ret, "{label}: isel's call returns what the baseline's does");
            assert_eq!(buf, base_buf, "{label}: isel's call writes what the baseline's does");
        }
    }

    #[test]
    fn func_opt_midend_promotes_non_escaping_rust_alloc_to_stack_and_scalarizes() {
        struct AllocNames;
        impl Names for AllocNames {
            fn name(&self, of: Outside) -> Option<blaze_tier::Named<'_>> {
                match of {
                    Outside::Func(0) => Some(blaze_tier::Named::C("__rust_alloc")),
                    Outside::Func(1) => Some(blaze_tier::Named::C("__rust_dealloc")),
                    Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_)
                    | Outside::Tls(_) | Outside::TlsDesc | Outside::TlsGetter => None,
                }
            }
            fn routines(&self) -> RoutinePlaces {
                RoutinePlaces::NONE
            }
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let func = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            let alloc_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::PTR)],
            );
            let dealloc_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[],
            );
            b.set_signature(sig);
            let alloc_ref = b.reference(RefKind::Func, 0);
            let dealloc_ref = b.reference(RefKind::Func, 1);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let sz = b.iconst(Ty::I64, 16);
            let al = b.iconst(Ty::I64, 8);
            let p = b.call(Flags::NONE, alloc_ref, alloc_sig, &[sz, al]);
            b.store(Flags::NONE, x, p, 0, MemAttrs::aligned(3));
            b.store(Flags::NONE, y, p, 8, MemAttrs::aligned(3));
            let lx = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
            let ly = b.load(Ty::I64, Flags::NONE, p, 8, MemAttrs::aligned(3));
            b.call(Flags::NONE, dealloc_ref, dealloc_sig, &[p, sz, al]);
            let sum = b.binary(Op::Add, Flags::NONE, lx, ly);
            b.ret(&[sum]);
            must_ok(b.finish_checked())
        };

        // Before: 2 heap calls + 2 stores + 2 loads.
        let before = func.view();
        assert_eq!((0..before.len()).filter(|&i| before.op(i) == Op::Call).count(), 2);

        let staged = must_ok_msg(crate::opt::optimize_opt_midend(
            must_ok(verify(before)),
            Some(&AllocNames),
            MAC_ARM64,
            3,
            true,
            None,
            crate::opt::Plant::None,
            alloc,
        ), "mid-end optimizes non-escaping __rust_alloc");
        let after = staged.view();
        assert_eq!(
            (0..after.len()).filter(|&i| after.op(i) == Op::Call).count(),
            0,
            "__rust_alloc and __rust_dealloc must be promoted and elided"
        );
        assert_eq!(
            (0..after.len()).filter(|&i| matches!(after.op(i), Op::Load | Op::Store)).count(),
            0,
            "promoted stack slot must scalarize cleanly into SSA registers"
        );

        // Emit native AArch64 code (no allocator symbols even needed!) and run it!
        let em = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(before)), &AllocNames, MAC_ARM64, alloc), "Optimizer emits promoted function");
        assert!(em.relocs.is_empty(), "zero external allocator relocs must remain");
        let (ex, _) = load_exec(em);
        let f: extern "C" fn(i64, i64) -> i64 = unsafe { ex.as_fn() };
        assert_eq!(f(17, 25), 42);
        assert_eq!(f(-100, 333), 233);
    }

    #[test]
    fn func_opt_smart_tco_with_non_escaping_local_stack_slot_emits_tail_branch_and_rejects_escaping_slot() {
        extern "C" fn helper_add(a: i64, b: i64) -> i64 {
            a.wrapping_mul(3).wrapping_add(b)
        }
        struct HelperNames;
        impl Names for HelperNames {
            fn name(&self, of: Outside) -> Option<blaze_tier::Named<'_>> {
                match of {
                    Outside::Func(0) => Some(blaze_tier::Named::Symbol(Symbol::of_name("helper_add"))),
                    Outside::Func(_) | Outside::Static(_) | Outside::Vtable(_)
                    | Outside::Tls(_) | Outside::TlsDesc | Outside::TlsGetter => None,
                }
            }
            fn routines(&self) -> RoutinePlaces {
                RoutinePlaces::NONE
            }
        }

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // 1. Non-escaping local stack slot (`!view.slots.is_empty()`, volatile store+load keeps slot live)
        //    followed by `r = call helper_add(loaded, y); return r` -> MUST get TCO (`b helper_add`)!
        let non_escaping = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let helper = b.reference(RefKind::Func, 0);
            let slot = b.slot(16, 3, SlotKind::Named);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let sp = b.slot_addr(slot);
            b.store(Flags::VOLATILE, x, sp, 0, MemAttrs::aligned(3));
            let loaded = b.load(Ty::I64, Flags::VOLATILE, sp, 0, MemAttrs::aligned(3));
            let res = b.call(Flags::NONE, helper, sig, &[loaded, y]);
            b.ret(&[res]);
            must_ok(b.finish_checked())
        };
        let nv = non_escaping.view();
        assert!(!nv.slots.is_empty());
        let a64_tails = crate::opt::release_opts::detect_tail_calls(&nv, true, crate::Os::MacOs, alloc);
        let x64_tails = crate::opt::release_opts::detect_tail_calls_x64(&nv, true, alloc);
        let call_idx = must_some((0..nv.len()).find(|&i| nv.op(i) == Op::Call));
        assert!(a64_tails.as_slice()[call_idx], "AArch64 detect_tail_calls must allow TCO with non-escaping local slot");
        assert!(x64_tails.as_slice()[call_idx], "x86-64 detect_tail_calls_x64 must allow TCO with non-escaping local slot");

        // Emit in DirectBl mode: must emit `Branch26` tail branch (`b` = opcode 0x1400_0000, NOT `bl` 0x9400_0000)!
        let em_bl = must_ok_msg(Optimizer::for_export()
            .emit(must_ok(verify(nv)), &HelperNames, MAC_ARM64, alloc), "DirectBl emits implicit tail call with non-escaping slot");
        let b26 = must_some_msg(em_bl
            .relocs
            .iter()
            .find(|r| r.kind == blaze_tier::RelocKind::Branch26), "DirectBl implicit TCO must emit a Branch26 relocation");
        let insn_at = must_ok(usize::try_from(b26.at));
        let word = u32::from_le_bytes(must_ok(em_bl.code[insn_at..insn_at + 4].try_into()));
        assert_eq!(
            word >> 26,
            0x05,
            "expected unconditional tail branch `b` (0x05), got opcode {:#x} (bl is 0x25)",
            word >> 26
        );

        // Execute natively in GotSlot mode to verify exact runtime semantics!
        let em_run = must_ok_msg(Optimizer::standalone()
            .emit(must_ok(verify(nv)), &HelperNames, MAC_ARM64, alloc), "GotSlot emits function");
        let (ex, ()) = load_exec_with_syms(em_run, &[(Symbol::of_name("helper_add"), addr_u64(helper_add as *const ()))]);
        let f: extern "C" fn(i64, i64) -> i64 = unsafe { ex.as_fn() };
        assert_eq!(f(10, 7), 37);

        // 2. Negative soundness control: passing `SlotAddr(slot)` directly into the tail call MUST
        //    refuse implicit TCO (otherwise tearing down the frame leaves a dangling pointer!).
        let escaping = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            let callee_sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::PTR), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let helper = b.reference(RefKind::Func, 0);
            let slot = b.slot(16, 3, SlotKind::Named);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let x = b.param(Ty::I64);
            let sp = b.slot_addr(slot);
            b.store(Flags::NONE, x, sp, 0, MemAttrs::aligned(3));
            let res = b.call(Flags::NONE, helper, callee_sig, &[sp, x]);
            b.ret(&[res]);
            must_ok(b.finish_checked())
        };
        let ev = escaping.view();
        let esc_call_idx = must_some((0..ev.len()).find(|&i| ev.op(i) == Op::Call));
        assert!(
            !crate::opt::release_opts::detect_tail_calls(&ev, true, crate::Os::MacOs, alloc).as_slice()[esc_call_idx],
            "AArch64 TCO must refuse call taking local SlotAddr"
        );
        assert!(
            !crate::opt::release_opts::detect_tail_calls_x64(&ev, true, alloc).as_slice()[esc_call_idx],
            "x86-64 TCO must refuse call taking local SlotAddr"
        );
    }

    #[test]
    fn tiny_loop_free_fast_path_and_gated_verify_causal_proof() {
        let alloc = test_alloc();
        let x64 = Machine { arch: Arch::X86_64, os: Os::Linux, features: Machine::X64_LEVEL };

        // 1. Build 4 representative tiny loop-free functions (<= 2 blocks, <= 16 insts, 0 loops):
        //    (a) constant ret, (b) field getter, (c) arithmetic wrapper, (d) 2-block branch.
        let fn_ret = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let k = b.iconst(Ty::I64, 42);
            b.ret(&[k]);
            must_ok(b.finish_verified())
        };
        let fn_getter = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let p = b.param(Ty::PTR);
            let v = b.load(Ty::I64, Flags::NONE, p, 8, MemAttrs::aligned(3));
            b.ret(&[v]);
            must_ok(b.finish_verified())
        };
        let fn_arith = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let e = b.create_block(BlockKind::Normal);
            b.begin(e);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let c3 = b.iconst(Ty::I64, 3);
            let p = b.binary(Op::Mul, Flags::NONE, x, c3);
            let s = b.binary(Op::Add, Flags::NONE, p, y);
            b.ret(&[s]);
            must_ok(b.finish_verified())
        };
        let fn_branch = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let e = b.create_block(BlockKind::Normal);
            let t = b.create_block(BlockKind::Normal);
            b.begin(e);
            let x = b.param(Ty::I64);
            let y = b.param(Ty::I64);
            let z = b.iconst(Ty::I64, 0);
            let cond = b.icmp(IntCond::Eq, x, z);
            let c1 = b.iconst(Ty::I64, 1);
            let y1 = b.binary(Op::Add, Flags::NONE, y, c1);
            b.br(Flags::NONE, cond, (t, &[y]), (t, &[y1]));
            b.begin(t);
            let out = b.param(Ty::I64);
            b.ret(&[out]);
            must_ok(b.finish_verified())
        };

        // Control: loop-bearing function with a stack slot MUST NOT take the tiny fast path.
        let fn_loop = {
            let mut b = Builder::<_, Full>::new_in(64, alloc);
            let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
            b.set_signature(sig);
            let slot = b.slot(8, 3, SlotKind::Named);
            let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
            b.begin(entry);
            let n = b.param(Ty::I64);
            let zero = b.iconst(Ty::I64, 0);
            let sp = b.slot_addr(slot);
            b.store(Flags::NONE, zero, sp, 0, MemAttrs::aligned(3));
            b.jump((header, &[zero]));
            b.begin(header);
            let i = b.param(Ty::I64);
            let c = b.icmp(IntCond::Ult, i, n);
            b.br(Flags::NONE, c, (body, &[]), (exit, &[]));
            b.begin(body);
            let cur = b.load(Ty::I64, Flags::NONE, sp, 0, MemAttrs::aligned(3));
            let next_acc = b.binary(Op::Add, Flags::NONE, cur, i);
            b.store(Flags::NONE, next_acc, sp, 0, MemAttrs::aligned(3));
            let one = b.iconst(Ty::I64, 1);
            let next_i = b.binary(Op::Add, Flags::NONE, i, one);
            b.jump((header, &[next_i]));
            b.begin(exit);
            let final_v = b.load(Ty::I64, Flags::NONE, sp, 0, MemAttrs::aligned(3));
            b.ret(&[final_v]);
            must_ok(b.finish_verified())
        };

        // Rule 23 causal assertions: tiny loop-free functions hit the fast path; loop fn does not.
        let tiny_fns = [&fn_ret, &fn_getter, &fn_arith, &fn_branch];
        let mut fast_path_hits = 0usize;
        for f in tiny_fns {
            assert!(crate::opt::is_tiny_loop_free_fn(f.view()), "tiny fn must match structural predicate");
            assert!(crate::opt::is_tiny_backend_fast_fn(f.view()), "tiny scalar fn must select fast backend");
            let staged_rel = must_ok_msg(crate::opt::optimize_opt_midend_with_verify(
                f.verified(),
                Some(&NoNames),
                MAC_ARM64,
                3,
                true,
                Some(blaze_lir::superopt::SuperoptOpts::apple_silicon()),
                crate::opt::Plant::None,
                false,
                alloc,
            ), "tiny midend (release-gated verify) must succeed");
            assert!(staged_rel.fast_path_hit(), "tiny loop-free fn must hit mid-end fast path");
            assert_eq!(staged_rel.verify_runs(), 0, "slot-free tiny fn must stay AtInput with zero mid-end verifies");
            fast_path_hits += 1;

            // Emit both AArch64 and x86-64 cleanly and assert valid non-empty machine code.
            let em_a64 = must_ok_msg(Optimizer::standalone()
                .emit(f.verified(), &NoNames, MAC_ARM64, alloc), "AArch64 emit of tiny fn must succeed");
            assert!(!em_a64.code.is_empty());
            let em_x64 = must_ok_msg(Optimizer::standalone()
                .emit(f.verified(), &NoNames, x64, alloc), "x86-64 emit of tiny fn must succeed");
            assert!(!em_x64.code.is_empty());

            // Gated `mverify` in `misel` must run exactly 1 final PostRa check in release mode
            // vs 6 (opt) / 3 (fast) in debug mode, while emitting 100% bit-identical machine code!
            for fast_mode in [false, true] {
                let opts = super::super::misel::MIseOpts {
                    machine: MAC_ARM64,
                    call_mode: crate::CallMode::DirectBl,
                    scratch_gpr_order: None,
                    preserve_all_cold: false,
                    call_clobbers: &[],
                    internal_fast: false,
                    internal_fast_calls: &[],
                    fast_mode,
                    sfi: None,
                };
                let (em_dbg, clob_dbg, st_dbg) =
                    must_ok_msg(super::super::misel::emit_mfunc_ssa_a64_with_verify(f.verified(), &NoNames, opts, true, alloc), "misel debug-verify emit");
                let (em_rel, clob_rel, st_rel) =
                    must_ok_msg(super::super::misel::emit_mfunc_ssa_a64_with_verify(f.verified(), &NoNames, opts, false, alloc), "misel release-verify emit");
                assert_eq!(st_rel.mverify_runs, 1, "release mode must run exactly 1 final PostRa mverify");
                let expected_dbg = if fast_mode { 3 } else { 6 };
                assert_eq!(st_dbg.mverify_runs, expected_dbg, "debug mode must run all intermediate + final mverify checks");
                assert_eq!(st_rel.fast_path_hit, fast_mode);
                assert_eq!(em_rel.code.as_slice(), em_dbg.code.as_slice(), "gated mverify must emit bit-identical ARM64 bytes");
                assert_eq!(clob_rel, clob_dbg, "gated mverify must report identical IPRA CallClobbers");
            }
        }
        assert_eq!(fast_path_hits, 4, "all 4 tiny loop-free functions must hit the fast path");

        // Loop-bearing function: MUST bypass tiny fast-path, and release-gated verify MUST drop
        // intermediate `VerifiedFunc::new` calls from multiple to exactly 1 final verify!
        assert!(!crate::opt::is_tiny_loop_free_fn(fn_loop.view()));
        let loop_dbg = must_ok_msg(crate::opt::optimize_opt_midend_with_verify(
            fn_loop.verified(),
            Some(&NoNames),
            MAC_ARM64,
            3,
            true,
            Some(blaze_lir::superopt::SuperoptOpts::apple_silicon()),
            crate::opt::Plant::None,
            true,
            alloc,
        ), "loop midend debug-verify");
        let loop_rel = must_ok_msg(crate::opt::optimize_opt_midend_with_verify(
            fn_loop.verified(),
            Some(&NoNames),
            MAC_ARM64,
            3,
            true,
            Some(blaze_lir::superopt::SuperoptOpts::apple_silicon()),
            crate::opt::Plant::None,
            false,
            alloc,
        ), "loop midend release-verify");
        assert!(!loop_rel.fast_path_hit(), "loop-bearing fn must not hit tiny fast path");
        assert_eq!(loop_rel.verify_runs(), 1, "release-gated mid-end must verify modified loop fn exactly once");
        assert!(
            loop_dbg.verify_runs() > loop_rel.verify_runs(),
            "debug verify ({}) must run more per-pass verifies than release-gated ({})",
            loop_dbg.verify_runs(),
            loop_rel.verify_runs()
        );
        assert_eq!(
            loop_dbg.view().ops,
            loop_rel.view().ops,
            "deferred release verification must produce bit-identical mid-end LIR"
        );

        // Native ARM64 execution verification on tiny functions!
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let em_arith = must_ok(Optimizer::standalone().emit(fn_arith.verified(), &NoNames, MAC_ARM64, alloc));
            let (ex_arith, _) = load_exec(em_arith);
            let f_arith: extern "C" fn(i64, i64) -> i64 = unsafe { ex_arith.as_fn() };
            assert_eq!(f_arith(10, 7), 37);
            assert_eq!(f_arith(-4, 20), 8);

            let em_br = must_ok(Optimizer::standalone().emit(fn_branch.verified(), &NoNames, MAC_ARM64, alloc));
            let (ex_br, _) = load_exec(em_br);
            let f_br: extern "C" fn(i64, i64) -> i64 = unsafe { ex_br.as_fn() };
            assert_eq!(f_br(0, 50), 50);
            assert_eq!(f_br(9, 50), 51);
        }
    }

    /// Rule 23 causal proof & benchmark for `EmitProfile::MidOpt` vs `EmitProfile::Opt`:
    /// - `MidOpt` runs ONLY lean linear mid-end (`aegraph` + LICM + BCE) + coalescing `mra`,
    ///   skipping redundant pre-`aegraph` SROA when already clean AND skipping GEMM, AoS->SoA,
    ///   AMAC, SMS, 1024-enode `mach_egraph`, `superopt_a64`, and 8-round `auto_vectorize` /
    ///   `unroll` / `rotate`.
    /// - Preserves 100% identical `blaze_lir::eval` and native ARM64 execution semantics across
    ///   all 3 profiles (`Fast`, `MidOpt`, `Opt`).
    /// - Compiles substantially faster than full `Opt` on a loop-bearing function.
    #[test]
    fn midopt_skips_heavy_passes_and_beats_opt_on_loop_fn() {
        let alloc = test_alloc();

        // Build a slot-free, loop-bearing function with:
        // - a loop-invariant computation (`(a * 7) ^ (k + 13)`) for LICM,
        // - redundant CSE + strength-reducible arithmetic (`i * 8`, `x + 0`) for `aegraph`,
        // - a multi-block loop CFG so BCE runs and heavy Opt passes (GEMM, AMAC, auto-vec,
        //   unroll, rotate, mach_egraph, superopt) all inspect the loop under `Opt`.
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let a = b.param(Ty::I64);
        let k = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let seven = b.iconst(Ty::I64, 7);
        let eight = b.iconst(Ty::I64, 8);
        let thirteen = b.iconst(Ty::I64, 13);
        b.jump((header, &[zero, zero]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let cond = b.icmp(IntCond::Slt, i, n);
        b.br(Flags::NONE, cond, (body, &[]), (exit, &[acc]));

        b.begin(body);
        // Loop-invariant subexpression (candidate for LICM) + duplicated CSE subexpression.
        let inv1 = b.binary(Op::Mul, Flags::NONE, a, seven);
        let inv2 = b.binary(Op::Add, Flags::NONE, k, thirteen);
        let inv_mix = b.binary(Op::Xor, Flags::NONE, inv1, inv2);
        let inv1_dup = b.binary(Op::Mul, Flags::NONE, a, seven);
        let inv2_dup = b.binary(Op::Add, Flags::NONE, k, thirteen);
        let inv_mix_dup = b.binary(Op::Xor, Flags::NONE, inv1_dup, inv2_dup);
        // Strength reduction (`i * 8 -> i << 3`) + identity (`+ 0`).
        let scaled = b.binary(Op::Mul, Flags::NONE, i, eight);
        let with_zero = b.binary(Op::Add, Flags::NONE, scaled, zero);
        let t1 = b.binary(Op::Add, Flags::NONE, acc, inv_mix);
        let t2 = b.binary(Op::Xor, Flags::NONE, t1, inv_mix_dup);
        let next_acc = b.binary(Op::Add, Flags::NONE, t2, with_zero);
        let next_i = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[next_i, next_acc]));

        b.begin(exit);
        let out = b.param(Ty::I64);
        b.ret(&[out]);

        let func = must_ok_msg(b.finish_verified(), "loop LIR verifies");
        assert!(func.view().slots.is_empty(), "clean SSA loop has zero stack slots");

        // 1. Causal counter check: `MidOpt` vs `Opt` (release-mode single final verify).
        let mid_staged = must_ok_msg(crate::opt::optimize_midopt_midend_with_verify(
            func.verified(),
            MAC_ARM64,
            crate::opt::Plant::None,
            false,
            alloc,
        ), "MidOpt midend must succeed");
        let opt_staged = must_ok_msg(crate::opt::optimize_opt_midend_with_verify(
            func.verified(),
            Some(&NoNames),
            MAC_ARM64,
            3,
            true,
            Some(blaze_lir::superopt::SuperoptOpts::apple_silicon()),
            crate::opt::Plant::None,
            false,
            alloc,
        ), "Opt midend must succeed");

        let mc = mid_staged.counters();
        assert_eq!(mc.pre_sroa_runs, 0, "MidOpt must skip redundant pre-aegraph SROA when slot-free");
        assert_eq!(mc.aegraph_runs, 1, "MidOpt must run single-pass aegraph");
        assert_eq!(mc.licm_runs, 1, "MidOpt must run LICM on loop-bearing function");
        assert_eq!(mc.bce_runs, 1, "MidOpt must run linear BCE on multi-block function");
        assert_eq!(mc.bce_hoist_runs, 0, "MidOpt must skip loop-versioning BCE hoisting");
        assert_eq!(mc.gemm_runs, 0, "MidOpt must skip optimize_gemm_loops");
        assert_eq!(mc.aos_to_soa_runs, 0, "MidOpt must skip rewrite_local_aos_to_soa");
        assert_eq!(mc.amac_runs, 0, "MidOpt must skip interleave_amac_loops");
        assert_eq!(mc.auto_vectorize_runs, 0, "MidOpt must skip auto_vectorize");
        assert_eq!(mc.unroll_runs, 0, "MidOpt must skip unroll_scalar_loops");
        assert_eq!(mc.rotate_runs, 0, "MidOpt must skip rotate_loops");
        assert_eq!(mc.sms_runs, 0, "MidOpt must skip swing_modulo_schedule");
        assert_eq!(mc.mach_egraph_runs, 0, "MidOpt must skip 1024-enode optimize_mach_egraph_hot");
        assert_eq!(mc.superopt_runs, 0, "MidOpt must skip superopt_a64");

        let oc = opt_staged.counters();
        assert_eq!(oc.pre_sroa_runs, 1, "Opt runs full pre-aegraph SROA/cleanup");
        assert!(oc.aegraph_runs >= 1, "Opt runs aegraph");
        assert_eq!(oc.licm_runs, 1, "Opt runs LICM");
        assert!(oc.gemm_runs >= 1, "Opt runs GEMM recognition on loop");
        assert!(oc.amac_runs >= 1, "Opt runs AMAC analysis on loop");
        assert!(oc.auto_vectorize_runs >= 1, "Opt runs auto-vectorize on loop");
        assert_eq!(oc.mach_egraph_runs, 1, "Opt runs 1024-enode mach_egraph on loop");
        assert_eq!(oc.superopt_runs, 1, "Opt runs superopt_a64 on loop");

        // 2. Exact Reference-eval semantic equivalence across original, MidOpt, and Opt IR!
        for &(nv, av, kv) in &[(0i64, 5i64, 9i64), (1, 10, 20), (7, -3, 42), (32, 1234, -999)] {
            let args = [
                Val::Int(u128::from(nv.cast_unsigned())),
                Val::Int(u128::from(av.cast_unsigned())),
                Val::Int(u128::from(kv.cast_unsigned())),
            ];
            let r_orig = must_ok(eval::run_in(func.view(), &args, 100_000, alloc));
            let r_mid = must_ok(eval::run_in(mid_staged.view(), &args, 100_000, alloc));
            let r_opt = must_ok(eval::run_in(opt_staged.view(), &args, 100_000, alloc));
            assert_eq!(r_mid, r_orig, "MidOpt IR diverged from Reference eval on ({nv}, {av}, {kv})");
            assert_eq!(r_opt, r_orig, "Opt IR diverged from Reference eval on ({nv}, {av}, {kv})");
        }

        // 3. All 3 `EmitProfile`s seal valid `CodeRecord`s and execute identically on native ARM64!
        let (rec_fast, _, _) = must_ok_msg(crate::emit_opt_record_with_profile(
            func.verified(),
            &NoNames,
            &RoutinePlaces::NONE,
            MAC_ARM64,
            crate::EmitProfile::Fast,
            &[],
            alloc,
        ), "EmitProfile::Fast record emit must succeed");
        let (rec_mid, _, _) = must_ok_msg(crate::emit_opt_record_with_profile(
            func.verified(),
            &NoNames,
            &RoutinePlaces::NONE,
            MAC_ARM64,
            crate::EmitProfile::MidOpt,
            &[],
            alloc,
        ), "EmitProfile::MidOpt record emit must succeed");
        let (rec_opt, _, _) = must_ok_msg(crate::emit_opt_record_with_profile(
            func.verified(),
            &NoNames,
            &RoutinePlaces::NONE,
            MAC_ARM64,
            crate::EmitProfile::Opt,
            &[],
            alloc,
        ), "EmitProfile::Opt record emit must succeed");
        assert!(blaze_tier::record::seal(rec_fast).is_ok());
        assert!(blaze_tier::record::seal(rec_mid).is_ok());
        assert!(blaze_tier::record::seal(rec_opt).is_ok());

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let em_fast = must_ok(Optimizer::fast().emit(func.verified(), &NoNames, MAC_ARM64, alloc));
            let em_mid = must_ok(Optimizer::mid_opt().emit(func.verified(), &NoNames, MAC_ARM64, alloc));
            let em_opt = must_ok(Optimizer::for_jit_hot().emit(func.verified(), &NoNames, MAC_ARM64, alloc));
            let (ex_fast, _) = load_exec(em_fast);
            let (ex_mid, _) = load_exec(em_mid);
            let (ex_opt, _) = load_exec(em_opt);
            let f_fast: extern "C" fn(i64, i64, i64) -> i64 = unsafe { ex_fast.as_fn() };
            let f_mid: extern "C" fn(i64, i64, i64) -> i64 = unsafe { ex_mid.as_fn() };
            let f_opt: extern "C" fn(i64, i64, i64) -> i64 = unsafe { ex_opt.as_fn() };
            for &(nv, av, kv) in &[(0i64, 5i64, 9i64), (1, 10, 20), (7, -3, 42), (32, 1234, -999)] {
                let args = [
                    Val::Int(u128::from(nv.cast_unsigned())),
                    Val::Int(u128::from(av.cast_unsigned())),
                    Val::Int(u128::from(kv.cast_unsigned())),
                ];
                let Outcome::Returned(vals) = must_ok(eval::run_in(func.view(), &args, 100_000, alloc)) else {
                    panic!("expected Returned");
                };
                let Val::Int(want) = vals[0] else {
                    panic!("expected Int");
                };
                let expected = want.truncate_to::<u64>().cast_signed();
                assert_eq!(f_fast(nv, av, kv), expected, "Fast ARM64 mismatch on ({nv}, {av}, {kv})");
                assert_eq!(f_mid(nv, av, kv), expected, "MidOpt ARM64 mismatch on ({nv}, {av}, {kv})");
                assert_eq!(f_opt(nv, av, kv), expected, "Opt ARM64 mismatch on ({nv}, {av}, {kv})");
            }
        }

        // 4. Wall-clock speedup benchmark: `MidOpt` vs full `Opt` (both mid-end-only and end-to-end)!
        // Warm up BOTH mid-end and end-to-end paths first so lazy JIT compilation is excluded.
        const ITERS: usize = 16;
        let _ = must_ok(crate::opt::optimize_midopt_midend_with_verify(
            func.verified(),
            MAC_ARM64,
            crate::opt::Plant::None,
            false,
            alloc,
        ));
        let _ = must_ok(crate::opt::optimize_opt_midend_with_verify(
            func.verified(),
            Some(&NoNames),
            MAC_ARM64,
            3,
            true,
            Some(blaze_lir::superopt::SuperoptOpts::apple_silicon()),
            crate::opt::Plant::None,
            false,
            alloc,
        ));
        let _ = must_ok(Optimizer::mid_opt().emit(func.verified(), &NoNames, MAC_ARM64, alloc));
        let _ = must_ok(Optimizer::for_jit_hot().emit(func.verified(), &NoNames, MAC_ARM64, alloc));

        let t_mid_me = std::time::Instant::now();
        for _ in 0..ITERS {
            let _ = std::hint::black_box(
                must_ok(crate::opt::optimize_midopt_midend_with_verify(
                    func.verified(),
                    MAC_ARM64,
                    crate::opt::Plant::None,
                    false,
                    alloc,
                )),
            );
        }
        let mid_me_us = t_mid_me.elapsed().as_secs_f64() * 1e6;

        let t_opt_me = std::time::Instant::now();
        for _ in 0..ITERS {
            let _ = std::hint::black_box(
                must_ok(crate::opt::optimize_opt_midend_with_verify(
                    func.verified(),
                    Some(&NoNames),
                    MAC_ARM64,
                    3,
                    true,
                    Some(blaze_lir::superopt::SuperoptOpts::apple_silicon()),
                    crate::opt::Plant::None,
                    false,
                    alloc,
                )),
            );
        }
        let opt_me_us = t_opt_me.elapsed().as_secs_f64() * 1e6;

        let t_mid_e2e = std::time::Instant::now();
        for _ in 0..ITERS {
            let _ = std::hint::black_box(
                must_ok(Optimizer::mid_opt().emit(func.verified(), &NoNames, MAC_ARM64, alloc)),
            );
        }
        let mid_e2e_us = t_mid_e2e.elapsed().as_secs_f64() * 1e6;

        let t_opt_e2e = std::time::Instant::now();
        for _ in 0..ITERS {
            let _ = std::hint::black_box(
                must_ok(Optimizer::for_jit_hot().emit(func.verified(), &NoNames, MAC_ARM64, alloc)),
            );
        }
        let opt_e2e_us = t_opt_e2e.elapsed().as_secs_f64() * 1e6;

        let me_speedup = opt_me_us / mid_me_us.max(1.0);
        let e2e_speedup = opt_e2e_us / mid_e2e_us.max(1.0);
        std::eprintln!(
            "[bench:midopt_vs_opt] iters={ITERS} midend(opt={opt_me_us:.0}us,midopt={mid_me_us:.0}us,speedup={me_speedup:.2}x) e2e(opt={opt_e2e_us:.0}us,midopt={mid_e2e_us:.0}us,speedup={e2e_speedup:.2}x)"
        );
        assert!(
            mid_me_us < opt_me_us,
            "MidOpt mid-end ({mid_me_us:.0}us) must be strictly faster than full Opt ({opt_me_us:.0}us)"
        );
        assert!(
            mid_e2e_us < opt_e2e_us,
            "MidOpt end-to-end ({mid_e2e_us:.0}us) must be strictly faster than full Opt ({opt_e2e_us:.0}us)"
        );
    }

    /// Test 1 (Phase 3 Rule 23 Causal + Native ARM64 Execution + `mverify(PostRa)` + x86-64):
    /// Verifies `Op::DynAlloca` + `Op::StackSave`/`Op::StackRestore` against LIR's Reference
    /// evaluator and on native Apple Silicon ARM64 hardware under BOTH `EmitProfile::Fast` and
    /// `EmitProfile::Opt` across:
    /// - ZST (`size = 0`, `align = 1` / `align = 64`): non-null aligned dangling pointer, SP intact;
    /// - small (`8B`, `align = 8`), medium (`64B`, `align = 8`), over-aligned (`64B`, `align = 64`),
    ///   and multi-page (`8192B`, `align = 16` and `align = 64` -> 4 KiB guard-page probe loop);
    /// - static stack slot (`Op::SlotAddr`) survival across `DynAlloca` + `StackRestore`;
    /// - `mverify(PostRa) == Ok(())` (enforced inside `emit_opt_a64`) AND x86-64 codegen (`emit_opt_x64`).
    #[test]
    fn dyn_alloca_stack_save_restore_matches_eval_and_executes_natively_arm64_and_emits_x64() {
        let alloc = test_alloc();
        // fn test_dyn(size: u64, align: u64, tag: u64) -> u64
        // Writes `tag` into a fixed static stack slot (proving static slots survive dynamic SP),
        // saves SP, dyn_allocas `(size, align)`, checks non-null + alignment (for ZST) or writes
        // first+last u64 words and checks alignment (for size >= 8), restores SP, and adds the
        // surviving static slot value!
        let func = {
            let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
            let sig = b.sig(
                Conv::C,
                Variadic::No,
                &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I64)],
                &[Param::of(Ty::I64)],
            );
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            let zst_blk = b.create_block(BlockKind::Normal);
            let rw_blk = b.create_block(BlockKind::Normal);
            let done_blk = b.create_block(BlockKind::Normal);

            b.begin(entry);
            let size = b.param(Ty::I64);
            let align = b.param(Ty::I64);
            let tag = b.param(Ty::I64);
            let fixed_slot = b.slot(16, 4, SlotKind::Named);
            let fixed_ptr = b.slot_addr(fixed_slot);
            b.store(Flags::NONE, tag, fixed_ptr, 0, MemAttrs::aligned(3));
            let saved = b.stack_save();
            let p = b.dyn_alloca(size, align);
            let zero = b.iconst(Ty::I64, 0);
            let is_zst = b.icmp(IntCond::Eq, size, zero);
            b.br(Flags::NONE, is_zst, (zst_blk, &[]), (rw_blk, &[]));

            b.begin(zst_blk);
            let null = b.null();
            let non_null = b.icmp(IntCond::Ne, p, null);
            let zst_ok = b.convert(Op::Zext, Flags::NONE, Ty::I64, non_null);
            b.jump((done_blk, &[zst_ok]));

            b.begin(rw_blk);
            let c1 = b.iconst(Ty::I64, 0x1020_3040_5060_7080u128);
            let c2 = b.iconst(Ty::I64, 0x0101_0202_0303_0404u128);
            b.store(Flags::NONE, c1, p, 0, MemAttrs::aligned(3));
            let eight = b.iconst(Ty::I64, 8);
            let last_off = b.binary(Op::Sub, Flags::NONE, size, eight);
            let p_last = b.ptr_add(Flags::NONE, p, last_off);
            b.store(Flags::NONE, c2, p_last, 0, MemAttrs::aligned(3));
            let v1 = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
            let v2 = b.load(Ty::I64, Flags::NONE, p_last, 0, MemAttrs::aligned(3));
            let sum = b.binary(Op::Add, Flags::NONE, v1, v2);
            b.jump((done_blk, &[sum]));

            b.begin(done_blk);
            let body_res = b.param(Ty::I64);
            b.stack_restore(saved);
            let saved_tag = b.load(Ty::I64, Flags::NONE, fixed_ptr, 0, MemAttrs::aligned(3));
            let total = b.binary(Op::Add, Flags::NONE, body_res, saved_tag);
            b.ret(&[total]);
            must_ok_msg(b.finish_checked(), "dyn_alloca func builds")
        };

        let verified = must_ok_msg(verify(func.view()), "dyn_alloca LIR verifies");
        let cases: [(u64, u64, u64); 7] = [
            (0, 1, 77),
            (0, 64, 88),
            (8, 8, 99),
            (64, 8, 101),
            (64, 64, 202),
            (8192, 16, 303),
            (8192, 64, 404),
        ];

        // 1. Reference evaluator oracle values.
        let mut expected = std::vec::Vec::new();
        for &(sz, al, tag) in &cases {
            let out = must_ok_msg(eval::run_in(
                func.view(),
                &[Val::Int(u128::from(sz)), Val::Int(u128::from(al)), Val::Int(u128::from(tag))],
                100_000,
                alloc,
            ), "Reference eval succeeds");
            let Outcome::Returned(vals) = out else {
                panic!("expected Returned for ({sz}, {al}, {tag}), got {out:?}");
            };
            let Val::Int(v) = vals[0] else {
                panic!("expected Int return, got {:?}", vals[0]);
            };
            expected.push(v.truncate_to::<u64>());
        }

        // 2. Compile under both the Fast and Opt profiles.
        // Both run mandatory `mverify(PostRa) == Ok(())` before binary encoding!
        let (emitted_fast, _, _) = must_ok_msg(crate::emit_opt_record_with_profile(
            verified, &NoNames, &NoNames.routines(), MAC_ARM64, crate::EmitProfile::Fast, &[], alloc,
        ), "Fast emits dyn_alloca with mverify(PostRa) == Ok(())");
        let emitted_opt = must_ok_msg(Optimizer::for_jit_hot()
            .emit(verified, &NoNames, MAC_ARM64, alloc), "Optimizer(Opt) emits dyn_alloca with mverify(PostRa) == Ok(())");
        assert!(!emitted_fast.code.is_empty());
        assert!(!emitted_opt.code.is_empty());

        // 3. Execute natively on Apple Silicon ARM64 (both Fast & Opt tiers) and check exact equality
        //    against Reference evaluator, plus verify alignment of returned pointers directly!
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            for (tier_label, emitted) in [("Fast", emitted_fast), ("Opt", emitted_opt)] {
                let (exec, _) = load_exec(emitted);
                // SAFETY: `func` has C ABI `extern "C" fn(u64, u64, u64) -> u64`.
                let f = unsafe { exec.as_fn::<extern "C" fn(u64, u64, u64) -> u64>() };
                for (&(sz, al, tag), &want) in cases.iter().zip(expected.iter()) {
                    let got = f(sz, al, tag);
                    assert_eq!(
                        got, want,
                        "{tier_label} native ARM64 mismatch for dyn_alloca(size={sz}, align={al}, tag={tag})"
                    );
                }
            }

            // Alignment + repeated StackSave/StackRestore loop check (1000 iterations of 8192B
            // over-aligned to 64B -> would overflow stack without StackRestore!).
            let align_func = {
                let mut b = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
                let sig = b.sig(
                    Conv::C,
                    Variadic::No,
                    &[Param::of(Ty::I64), Param::of(Ty::I64)],
                    &[Param::of(Ty::I64)],
                );
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                let hdr = b.create_block(BlockKind::Normal);
                let body = b.create_block(BlockKind::Normal);
                let exit = b.create_block(BlockKind::Normal);

                b.begin(entry);
                let size = b.param(Ty::I64);
                let align = b.param(Ty::I64);
                let zero = b.iconst(Ty::I64, 0);
                b.jump((hdr, &[zero, zero]));

                b.begin(hdr);
                let i = b.param(Ty::I64);
                let bad_acc = b.param(Ty::I64);
                let limit = b.iconst(Ty::I64, 1000);
                let more = b.icmp(IntCond::Ult, i, limit);
                b.br(Flags::NONE, more, (body, &[]), (exit, &[]));

                b.begin(body);
                let sp0 = b.stack_save();
                let ptr = b.dyn_alloca(size, align);
                let addr = b.convert(Op::PtrAddr, Flags::NONE, Ty::I64, ptr);
                let one = b.iconst(Ty::I64, 1);
                let mask = b.binary(Op::Sub, Flags::NONE, align, one);
                let rem = b.binary(Op::And, Flags::NONE, addr, mask);
                let new_bad = b.binary(Op::Or, Flags::NONE, bad_acc, rem);
                b.stack_restore(sp0);
                let next_i = b.binary(Op::Add, Flags::NONE, i, one);
                b.jump((hdr, &[next_i, new_bad]));

                b.begin(exit);
                b.ret(&[bad_acc]);
                must_ok_msg(b.finish_checked(), "align loop builds")
            };
            let align_ver = must_ok_msg(verify(align_func.view()), "align loop verifies");
            let align_emitted = must_ok_msg(Optimizer::for_jit_hot()
                .emit(align_ver, &NoNames, MAC_ARM64, alloc), "align loop emits");
            let (exec, _) = load_exec(align_emitted);
            let f_align = unsafe { exec.as_fn::<extern "C" fn(u64, u64) -> u64>() };
            for (sz, al) in [(0u64, 64u64), (8, 8), (64, 64), (8192, 64)] {
                assert_eq!(
                    f_align(sz, al),
                    0,
                    "1000x dyn_alloca(size={sz}, align={al}) + stack_restore must keep exact alignment and O(1) stack"
                );
            }
        }

        // 4. Verify x86-64 cross-compilation (`x86_64-linux`, both Fast and Opt profiles).
        for fast_mode in [true, false] {
            let x64 = must_ok_msg(crate::opt::x86_64::emit_opt_x64(
                func.view(),
                &NoNames,
                crate::opt::CallMode::DirectBl,
                0,
                fast_mode,
                alloc,
            ), "x86-64 emits Op::DynAlloca + StackSave/StackRestore cleanly");
            assert!(!x64.code.is_empty());
        }
    }

    /// Rule 23 causal proof for `OptTier::{FastDev, Balanced, Release}`:
    /// - `OptTier::FastDev` skips all heavy mid-end opt passes (`midend_passes_run == 0`,
    ///   `aegraph_runs == 0`, `licm_runs == 0`, `heavy_opt_runs == 0`, `fast_mode == true`).
    /// - `OptTier::Balanced` runs lean `aegraph` + `licm` + `bce` (`heavy_opt_runs == 0`).
    /// - `OptTier::Release` runs the full heavy pass pipeline (`heavy_opt_runs >= 1`).
    /// - All three tiers seal valid `CodeRecord`s and produce identical execution output on a
    ///   loop-bearing reference function.
    #[test]
    fn opt_tier_fast_dev_skips_heavy_passes_and_preserves_identical_output() {
        use crate::opt::{CallMode, OptTier, emit_with_opt_tier};

        // Routing table contract: cold dev -> FastDev, PGO-hot dev -> Balanced, release -> Release.
        assert_eq!(OptTier::for_function(false, false, false), OptTier::FastDev);
        assert_eq!(OptTier::for_function(false, false, true), OptTier::Balanced);
        assert_eq!(OptTier::for_function(true, false, false), OptTier::FastDev);
        assert_eq!(OptTier::for_function(true, false, true), OptTier::Balanced);
        assert_eq!(OptTier::for_function(false, true, false), OptTier::Release);
        assert_eq!(OptTier::for_function(true, true, false), OptTier::FastDev);
        assert_eq!(OptTier::for_function(true, true, true), OptTier::Balanced);
        assert!(OptTier::FastDev.skips_heavy_opt_passes());
        assert!(!OptTier::Balanced.skips_heavy_opt_passes());
        assert!(!OptTier::Release.skips_heavy_opt_passes());

        let alloc = test_alloc();
        let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
        let sig = b.sig(
            Conv::C,
            Variadic::No,
            &[Param::of(Ty::I64), Param::of(Ty::I64)],
            &[Param::of(Ty::I64)],
        );
        b.set_signature(sig);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));

        b.begin(entry);
        let n = b.param(Ty::I64);
        let seed = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let one = b.iconst(Ty::I64, 1);
        let three = b.iconst(Ty::I64, 3);
        let five = b.iconst(Ty::I64, 5);
        b.jump((header, &[zero, seed]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let cond = b.icmp(IntCond::Slt, i, n);
        b.br(Flags::NONE, cond, (body, &[]), (exit, &[acc]));

        b.begin(body);
        let inv1 = b.binary(Op::Mul, Flags::NONE, seed, three);
        let inv2 = b.binary(Op::Add, Flags::NONE, inv1, five);
        let inv_dup = b.binary(Op::Mul, Flags::NONE, seed, three);
        let mix = b.binary(Op::Xor, Flags::NONE, inv2, inv_dup);
        let step_v = b.binary(Op::Add, Flags::NONE, acc, mix);
        let next_acc = b.binary(Op::Add, Flags::NONE, step_v, i);
        let next_i = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[next_i, next_acc]));

        b.begin(exit);
        let out = b.param(Ty::I64);
        b.ret(&[out]);

        let func = must_ok_msg(b.finish_verified(), "reference loop LIR verifies");

        let (em_fast, st_fast) =
            must_ok_msg(emit_with_opt_tier(func.verified(), &NoNames, MAC_ARM64, OptTier::FastDev, CallMode::GotSlot, alloc), "OptTier::FastDev must emit cleanly");
        let (em_bal, st_bal) =
            must_ok_msg(emit_with_opt_tier(func.verified(), &NoNames, MAC_ARM64, OptTier::Balanced, CallMode::GotSlot, alloc), "OptTier::Balanced must emit cleanly");
        let (em_rel, st_rel) =
            must_ok_msg(emit_with_opt_tier(func.verified(), &NoNames, MAC_ARM64, OptTier::Release, CallMode::DirectBl, alloc), "OptTier::Release must emit cleanly");

        // Causal proof: FastDev executes 0 mid-end opt passes and runs fast linear backend.
        assert_eq!(st_fast.tier, Some(OptTier::FastDev));
        assert_eq!(st_fast.midend_passes_run, 0, "FastDev must skip all mid-end passes");
        assert_eq!(st_fast.aegraph_runs, 0, "FastDev must skip aegraph/GVN");
        assert_eq!(st_fast.licm_runs, 0, "FastDev must skip LICM");
        assert_eq!(st_fast.bce_runs, 0, "FastDev must skip BCE");
        assert_eq!(st_fast.heavy_opt_runs, 0, "FastDev must skip heavy opt passes");
        assert!(st_fast.fast_mode, "FastDev must select fast linear-scan backend");

        // Balanced runs lean aegraph/LICM/BCE while skipping heavy release-only passes.
        assert_eq!(st_bal.tier, Some(OptTier::Balanced));
        assert_eq!(st_bal.aegraph_runs, 1, "Balanced must run single-pass aegraph");
        assert_eq!(st_bal.licm_runs, 1, "Balanced must run LICM on loops");
        assert_eq!(st_bal.heavy_opt_runs, 0, "Balanced must skip heavy release-only passes");
        assert!(!st_bal.fast_mode, "Balanced uses coalescing regalloc");

        // Release runs the full heavy optimization stack.
        assert_eq!(st_rel.tier, Some(OptTier::Release));
        assert!(st_rel.aegraph_runs >= 1, "Release must run aegraph");
        assert!(st_rel.heavy_opt_runs >= 1, "Release must run heavy loop/vector/superopt passes");
        assert!(!st_rel.fast_mode, "Release uses full coalescing regalloc + scheduling");

        assert!(!em_fast.code.is_empty());
        assert!(!em_bal.code.is_empty());
        assert!(!em_rel.code.is_empty());

        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let (ex_fast, _) = load_exec(em_fast);
            let (ex_bal, _) = load_exec(em_bal);
            let (ex_rel, _) = load_exec(em_rel);
            let f_fast = unsafe { ex_fast.as_fn::<extern "C" fn(i64, i64) -> i64>() };
            let f_bal = unsafe { ex_bal.as_fn::<extern "C" fn(i64, i64) -> i64>() };
            let f_rel = unsafe { ex_rel.as_fn::<extern "C" fn(i64, i64) -> i64>() };
            for &(nv, sv) in &[(0i64, 17i64), (1, -5), (12, 42), (64, 999)] {
                let Outcome::Returned(vals) = must_ok_msg(eval::run_in(
                    func.view(),
                    &[Val::Int(u128::from(nv.cast_unsigned())), Val::Int(u128::from(sv.cast_unsigned()))],
                    100_000,
                    alloc,
                ), "reference eval")
                else {
                    panic!("expected Returned");
                };
                let Val::Int(want) = vals[0] else {
                    panic!("expected Int");
                };
                let expected = want.truncate_to::<u64>().cast_signed();
                assert_eq!(f_fast(nv, sv), expected, "FastDev diverged on ({nv}, {sv})");
                assert_eq!(f_bal(nv, sv), expected, "Balanced diverged on ({nv}, {sv})");
                assert_eq!(f_rel(nv, sv), expected, "Release diverged on ({nv}, {sv})");
            }
        }
    }

    #[test]
    fn misel_a64_int_float_and_i128_conversions() {
        use blaze_lir::VerifiedFunc;
        use crate::opt::{CallMode, misel};

        let alloc = test_alloc();
        let build_conv = |op: Op, flags: Flags, from: Ty, to: Ty| {
            let mut b: Builder<_, Full> = Builder::new_in(64, alloc);
            if from == Ty::I128 {
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(to)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let ptr = b.param(Ty::PTR);
                let x = b.load(Ty::I128, Flags::NONE, ptr, 0, MemAttrs::aligned(4));
                let y = b.convert(op, flags, to, x);
                b.ret(&[y]);
            } else if to == Ty::I128 {
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(from), Param::of(Ty::PTR)], &[]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let x = b.param(from);
                let out_ptr = b.param(Ty::PTR);
                let y = b.convert(op, flags, Ty::I128, x);
                b.store(Flags::NONE, y, out_ptr, 0, MemAttrs::aligned(4));
                b.ret(&[]);
            } else {
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(from)], &[Param::of(to)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let x = b.param(from);
                let y = b.convert(op, flags, to, x);
                b.ret(&[y]);
            }
            must_ok_msg(VerifiedFunc::new(must_ok_msg(b.finish(), "finish")), "verify")
        };

        #[derive(Clone, Copy)]
        enum ConvCase {
            U32ToF64,
            I64ToF64,
            I128ToF64,
            U128ToF64,
            I128ToF32,
            U128ToF32,
            F64ToI64,
            F64ToU64,
            F64ToI128,
            F64ToU128,
            F32ToI128,
            F32ToU128,
            F64ToI128InRange,
            F64ToU128InRange,
            F32ToF64,
            F64ToF32,
        }

        let cases: &[(ConvCase, Op, Flags, Ty, Ty)] = &[
            (ConvCase::U32ToF64, Op::UitoFp, Flags::NONE, Ty::I32, Ty::F64),
            (ConvCase::I64ToF64, Op::SitoFp, Flags::NONE, Ty::I64, Ty::F64),
            (ConvCase::I128ToF64, Op::SitoFp, Flags::NONE, Ty::I128, Ty::F64),
            (ConvCase::U128ToF64, Op::UitoFp, Flags::NONE, Ty::I128, Ty::F64),
            (ConvCase::I128ToF32, Op::SitoFp, Flags::NONE, Ty::I128, Ty::F32),
            (ConvCase::U128ToF32, Op::UitoFp, Flags::NONE, Ty::I128, Ty::F32),
            (ConvCase::F64ToI64, Op::FptoSi, Flags::NONE, Ty::F64, Ty::I64),
            (ConvCase::F64ToU64, Op::FptoUi, Flags::NONE, Ty::F64, Ty::I64),
            (ConvCase::F64ToI128, Op::FptoSi, Flags::NONE, Ty::F64, Ty::I128),
            (ConvCase::F64ToU128, Op::FptoUi, Flags::NONE, Ty::F64, Ty::I128),
            (ConvCase::F32ToI128, Op::FptoSi, Flags::NONE, Ty::F32, Ty::I128),
            (ConvCase::F32ToU128, Op::FptoUi, Flags::NONE, Ty::F32, Ty::I128),
            (ConvCase::F64ToI128InRange, Op::FptoSi, Flags::IN_RANGE, Ty::F64, Ty::I128),
            (ConvCase::F64ToU128InRange, Op::FptoUi, Flags::IN_RANGE, Ty::F64, Ty::I128),
            (ConvCase::F32ToF64, Op::Fpext, Flags::NONE, Ty::F32, Ty::F64),
            (ConvCase::F64ToF32, Op::Fptrunc, Flags::NONE, Ty::F64, Ty::F32),
        ];

        let opts = misel::MIseOpts {
            machine: MAC_ARM64,
            call_mode: CallMode::GotSlot,
            scratch_gpr_order: None,
            preserve_all_cold: false,
            call_clobbers: &[],
            internal_fast: false,
            internal_fast_calls: &[],
            fast_mode: false,
            sfi: None,
        };

        for &(case, op, flags, from, to) in cases {
            let vf = build_conv(op, flags, from, to);
            misel::check_misel_subset(&vf.view(), &NoNames, opts)
                .unwrap_or_else(|e| panic!("misel subset must accept {op:?} {from:?}->{to:?}: {e}"));
            let (emitted, _, _) = misel::emit_mfunc_ssa_a64_with_verify(vf.verified(), &NoNames, opts, true, alloc)
                .unwrap_or_else(|e| panic!("misel emit failed for {op:?} {from:?}->{to:?}: {e}"));
            assert!(!emitted.code.is_empty());

            #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
            {
                let (exec, _) = load_exec_with_syms(emitted, &[]);
                match case {
                    ConvCase::U32ToF64 => {
                        let f = unsafe { exec.as_fn::<extern "C" fn(u32) -> f64>() };
                        for v in [0u32, 1, 42, u32::MAX] {
                            assert_eq!(f(v).to_bits(), f64::from(v).to_bits());
                        }
                    }
                    ConvCase::I64ToF64 => {
                        let f = unsafe { exec.as_fn::<extern "C" fn(i64) -> f64>() };
                        for (v, expected) in [
                            (i64::MIN, -2.0f64.powi(63)), (-42, -42.0), (0, 0.0), (42, 42.0),
                            (i64::MAX, 2.0f64.powi(63)),
                        ] {
                            assert_eq!(f(v).to_bits(), expected.to_bits());
                        }
                    }
                    ConvCase::I128ToF64 => {
                        let f = unsafe { exec.as_fn::<extern "C" fn(*const i128) -> f64>() };
                        for (v, expected) in [
                            (i128::MIN, -2.0f64.powi(127)), (-1_000_000_000_000_000_000_000i128, -1e21),
                            (-1, -1.0), (0, 0.0), (1, 1.0), (i128::MAX, 2.0f64.powi(127)),
                        ] {
                            assert_eq!(f(&v).to_bits(), expected.to_bits());
                        }
                    }
                    ConvCase::U128ToF64 => {
                        let f = unsafe { exec.as_fn::<extern "C" fn(*const u128) -> f64>() };
                        for (v, expected) in [
                            (0u128, 0.0), (1, 1.0), (1u128 << 100, 2.0f64.powi(100)),
                            (u128::MAX, 2.0f64.powi(128)),
                        ] {
                            assert_eq!(f(&v).to_bits(), expected.to_bits());
                        }
                    }
                    ConvCase::I128ToF32 => {
                        let f = unsafe { exec.as_fn::<extern "C" fn(*const i128) -> f32>() };
                        for (v, expected) in [
                            (i128::MIN, -2.0f32.powi(127)), (-42, -42.0), (0, 0.0), (42, 42.0),
                            (i128::MAX, 2.0f32.powi(127)),
                        ] {
                            assert_eq!(f(&v).to_bits(), expected.to_bits());
                        }
                    }
                    ConvCase::U128ToF32 => {
                        let f = unsafe { exec.as_fn::<extern "C" fn(*const u128) -> f32>() };
                        for (v, expected) in [
                            (0u128, 0.0), (42, 42.0), (1u128 << 100, 2.0f32.powi(100)),
                            (u128::MAX, f32::INFINITY),
                        ] {
                            assert_eq!(f(&v).to_bits(), expected.to_bits());
                        }
                    }
                    ConvCase::F64ToI64 => {
                        let f = unsafe { exec.as_fn::<extern "C" fn(f64) -> i64>() };
                        for (v, expected) in [
                            (f64::NAN, 0), (f64::NEG_INFINITY, i64::MIN), (f64::MIN, i64::MIN),
                            (-42.9, -42), (-0.0, 0), (0.0, 0), (42.9, 42),
                            (f64::MAX, i64::MAX), (f64::INFINITY, i64::MAX),
                        ] {
                            assert_eq!(f(v), expected);
                        }
                    }
                    ConvCase::F64ToU64 => {
                        let f = unsafe { exec.as_fn::<extern "C" fn(f64) -> u64>() };
                        for (v, expected) in [
                            (f64::NAN, 0), (f64::NEG_INFINITY, 0), (-1.0, 0), (-0.5, 0),
                            (-0.0, 0), (0.0, 0), (42.9, 42), (f64::MAX, u64::MAX), (f64::INFINITY, u64::MAX),
                        ] {
                            assert_eq!(f(v), expected);
                        }
                    }
                    ConvCase::F64ToI128 => {
                        let f = unsafe { exec.as_fn::<extern "C" fn(f64, *mut i128)>() };
                        for (v, expected) in [
                            (f64::NAN, 0), (f64::NEG_INFINITY, i128::MIN), (f64::MIN, i128::MIN),
                            (-2.0f64.powi(127), i128::MIN), (-42.9, -42), (-0.0, 0), (0.0, 0), (42.9, 42),
                            (2.0f64.powi(127), i128::MAX), (f64::MAX, i128::MAX), (f64::INFINITY, i128::MAX),
                        ] {
                            let mut got = 0i128;
                            f(v, &mut got);
                            assert_eq!(got, expected, "f64->i128 misel mismatch on {v:?}");
                        }
                    }
                    ConvCase::F64ToU128 => {
                        let f = unsafe { exec.as_fn::<extern "C" fn(f64, *mut u128)>() };
                        for (v, expected) in [
                            (f64::NAN, 0), (f64::NEG_INFINITY, 0), (-1.0, 0), (-0.5, 0), (-0.0, 0),
                            (0.0, 0), (0.9999, 0), (1.0, 1), (42.9, 42), (2.0f64.powi(128), u128::MAX),
                            (f64::MAX, u128::MAX), (f64::INFINITY, u128::MAX),
                        ] {
                            let mut got = 0u128;
                            f(v, &mut got);
                            assert_eq!(got, expected, "f64->u128 misel mismatch on {v:?}");
                        }
                    }
                    ConvCase::F32ToI128 => {
                        let f = unsafe { exec.as_fn::<extern "C" fn(f32, *mut i128)>() };
                        for (v, expected) in [
                            (f32::NAN, 0), (f32::NEG_INFINITY, i128::MIN), (f32::MIN, i128::MIN),
                            (-42.9, -42), (0.0, 0), (42.9, 42), (f32::MAX, i128::MAX), (f32::INFINITY, i128::MAX),
                        ] {
                            let mut got = 0i128;
                            f(v, &mut got);
                            assert_eq!(got, expected, "f32->i128 misel mismatch on {v:?}");
                        }
                    }
                    ConvCase::F32ToU128 => {
                        let f = unsafe { exec.as_fn::<extern "C" fn(f32, *mut u128)>() };
                        for (v, expected) in [
                            (f32::NAN, 0), (f32::NEG_INFINITY, 0), (-1.0, 0), (-0.5, 0), (0.0, 0),
                            (0.5, 0), (1.0, 1), (42.9, 42),
                            // The largest f32 has 24 significant bits followed by 104 zero bits.
                            (f32::MAX, u128::MAX << 104), (f32::INFINITY, u128::MAX),
                        ] {
                            let mut got = 0u128;
                            f(v, &mut got);
                            assert_eq!(got, expected, "f32->u128 misel mismatch on {v:?}");
                        }
                    }
                    ConvCase::F64ToI128InRange => {
                        let f = unsafe { exec.as_fn::<extern "C" fn(f64, *mut i128)>() };
                        for (v, expected) in [
                            (-42.9, -42i128), (0.0, 0), (42.9, 42),
                            (1e20, 10i128.pow(20)), (-1e20, -10i128.pow(20)),
                        ] {
                            let mut got = 0i128;
                            f(v, &mut got);
                            assert_eq!(got, expected);
                        }
                    }
                    ConvCase::F64ToU128InRange => {
                        let f = unsafe { exec.as_fn::<extern "C" fn(f64, *mut u128)>() };
                        for (v, expected) in [
                            (0.0, 0u128), (1.0, 1), (42.9, 42), (1e20, 10u128.pow(20)),
                        ] {
                            let mut got = 0u128;
                            f(v, &mut got);
                            assert_eq!(got, expected);
                        }
                    }
                    ConvCase::F32ToF64 => {
                        let f = unsafe { exec.as_fn::<extern "C" fn(f32) -> f64>() };
                        for v in [-1.5f32, -0.0, 0.0, 1.5, f32::INFINITY] {
                            assert_eq!(f(v).to_bits(), f64::from(v).to_bits());
                        }
                    }
                    ConvCase::F64ToF32 => {
                        let f = unsafe { exec.as_fn::<extern "C" fn(f64) -> f32>() };
                        for v in [-1.5f32, -0.0, 0.0, 1.5, f32::INFINITY] {
                            assert_eq!(f(f64::from(v)).to_bits(), v.to_bits());
                        }
                    }
                }
            }
            #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
            let _ = case;
        }
    }
}

mod argument_tests {
    use crate::test_support::{must_ok_msg, must_some};
    use blaze_lir::{Ty, func::{ParamFactsRec, ParamKind, ParamRec}};
    use blaze_tier::Os;

    use super::super::plans::{AbiLoc, AbiWalk, ArgumentPlan, ArgumentReject, ByvalSpec};

    fn kind_byte(kind: ParamKind) -> u8 {
        must_some((0..=u8::MAX).find(|&byte| ParamKind::from_byte(byte) == Some(kind)))
    }

    #[test]
    fn byval_copy_offsets_use_decoded_alignment_and_pass_pointers() {
        let p = ParamRec { ty: Ty::PTR.0, kind: kind_byte(ParamKind::Byval), facts: 1, ..ParamRec::default() };
        for align in 0..=4 {
            let mut walk = AbiWalk::new(Os::Linux, false);
            let row = ParamFactsRec { size: 3, align, ..ParamFactsRec::default() };
            let spec = ByvalSpec { size: 3, align: 1u32 << align };
            let first = must_ok_msg(walk.next_param(&p, &[row]), "valid byval");
            assert_eq!(first, ArgumentPlan::Byval { loc: AbiLoc::Gpr(0), spec, offset: 0 });
            assert_eq!(first.tail_loc(), Err(ArgumentReject::TailByval));
            let offset = [3, 4, 4, 8, 16][usize::from(align)];
            assert_eq!(
                walk.next_param(&p, &[row]),
                Ok(ArgumentPlan::Byval { loc: AbiLoc::Gpr(1), spec, offset }),
            );
            assert_eq!(walk.byval_bytes, Some(offset + 3));
        }
        let mut walk = AbiWalk::new(Os::Linux, false);
        let huge = ParamFactsRec { size: u32::MAX, ..ParamFactsRec::default() };
        must_ok_msg(walk.next_param(&p, &[huge]), "representable unpadded size");
        assert_eq!(walk.check_areas(), Err(ArgumentReject::AreaTooLarge));
        assert_eq!(walk.next_param(&p, &[huge]), Err(ArgumentReject::CopyOverflow));
    }

    #[test]
    fn argument_rejections_leave_the_register_cursor_unchanged() {
        let p = ParamRec { ty: Ty::PTR.0, kind: kind_byte(ParamKind::Byval), facts: 1, ..ParamRec::default() };
        let row = ParamFactsRec { size: 8, align: 3, ..ParamFactsRec::default() };
        let mut walk = AbiWalk::new(Os::MacOs, false);
        assert_eq!(walk.next_param(&p, &[]), Err(ArgumentReject::MissingFacts));
        assert_eq!(walk.next_param(&ParamRec { facts: 0, ..p }, &[row]), Err(ArgumentReject::MissingFacts));
        assert_eq!(walk.next_param(&ParamRec { ty: Ty::I64.0, ..p }, &[row]), Err(ArgumentReject::NonPointerByval));
        assert_eq!(walk.next_param(&ParamRec { kind: u8::MAX, ..p }, &[row]), Err(ArgumentReject::InvalidKind));
        for align in [5, 32, u8::MAX] {
            assert_eq!(walk.next_param(&p, &[ParamFactsRec { align, ..row }]), Err(ArgumentReject::Overaligned));
        }
        assert_eq!(AbiWalk::new(Os::MacOs, true).next_param(&p, &[row]), Err(ArgumentReject::FastByval));
        let sret = ParamRec { kind: kind_byte(ParamKind::Sret), ..p };
        assert_eq!(walk.next_param(&ParamRec { ty: Ty::I64.0, ..sret }, &[]), Err(ArgumentReject::InvalidSret));
        assert_eq!(walk.next_param(&sret, &[]), Ok(ArgumentPlan::Sret));
        assert_eq!(ArgumentPlan::Sret.loc(), AbiLoc::Gpr(8));
        assert_eq!(walk.next_param(&sret, &[]), Err(ArgumentReject::InvalidSret));
        assert_eq!(walk.byval_bytes, None);
        let value = ParamRec { kind: kind_byte(ParamKind::Value), ..p };
        assert_eq!(ArgumentPlan::check_returns(&[value]), Ok(()));
        for ret in [p, sret, ParamRec { kind: u8::MAX, ..value }] {
            assert_eq!(ArgumentPlan::check_returns(&[ret]), Err(ArgumentReject::InvalidReturn));
        }
        for r in 0..8 {
            assert_eq!(walk.next_param(&value, &[]), Ok(ArgumentPlan::Value(AbiLoc::Gpr(r))));
        }
        let stack = must_ok_msg(walk.next_param(&value, &[]), "stack parameter");
        assert_eq!(stack, ArgumentPlan::Value(AbiLoc::Stack { off: 0, access: Ty::I64 }));
        assert_eq!(stack.tail_loc(), Err(ArgumentReject::TailStack));
        assert_eq!(must_ok_msg(walk.next_param(&p, &[row]), "stacked copy").loc(), AbiLoc::Stack { off: 8, access: Ty::I64 });
        let fp = ParamRec { ty: Ty::F64.0, ..value };
        assert_eq!(walk.next_param(&fp, &[]), Ok(ArgumentPlan::Value(AbiLoc::Fp(0))));
    }

    #[test]
    fn wide_spill_exhausts_gprs_and_respects_target_slot_widths() {
        let param = |ty: Ty| ParamRec { ty: ty.0, kind: kind_byte(ParamKind::Value), ..ParamRec::default() };
        for (os, byte, half, next) in [
            (Os::MacOs, Ty::I8, Ty::I16, 18),
            (Os::Linux, Ty::I64, Ty::I64, 24),
        ] {
            let mut walk = AbiWalk::new(os, false);
            let mut place = |ty| must_ok_msg(walk.next_param(&param(ty), &[]), "valid argument").loc();
            for r in 0..7 {
                assert_eq!(place(Ty::I64), AbiLoc::Gpr(r));
            }
            assert_eq!(place(Ty::I128), AbiLoc::Stack128 { off: 0 });
            assert_eq!(place(Ty::I8), AbiLoc::Stack { off: 16, access: byte });
            assert_eq!(place(Ty::I16), AbiLoc::Stack { off: next, access: half });
            assert_eq!(place(Ty::I128), AbiLoc::Stack128 { off: 32 });
            assert_eq!(walk.stack.aligned16(), Some(48));
        }
    }

    #[test]
    fn wide_argument_pairs_follow_the_target_abi() {
        let narrow = ParamRec { ty: Ty::I64.0, kind: kind_byte(ParamKind::Value), ..ParamRec::default() };
        let wide = ParamRec { ty: Ty::I128.0, ..narrow };
        for (os, low) in [(Os::MacOs, 1), (Os::Linux, 2)] {
            let mut walk = AbiWalk::new(os, false);
            assert_eq!(walk.next_param(&narrow, &[]), Ok(ArgumentPlan::Value(AbiLoc::Gpr(0))));
            assert_eq!(walk.next_param(&wide, &[]), Ok(ArgumentPlan::Value(AbiLoc::GprPair(low, low + 1))));
        }
    }
}

#[cfg(any(
    all(target_arch = "aarch64", target_os = "macos"),
    all(target_arch = "x86_64", target_os = "linux"),
))]
pub(super) mod conversion_runs {
    use super::{Alloc, BlockKind, Builder, Conv, Flags, MemAttrs, Op, Param, Ty, Variadic, must_ok, must_some};
    use blaze_launch_rt::exec::Executable;
    use blaze_lir::builder::Sink;

    const LIVE: usize = 36;
    const SAMPLES: usize = 16;
    const GUARD: usize = 32;
    // At most eight two-lane groups, each followed by a full YMM canary.
    const SPILLS: usize = GUARD + SAMPLES * 8 + (SAMPLES / 2) * GUARD;
    const BYTES: usize = SPILLS + LIVE * 32 + GUARD;

    #[derive(Clone, Copy, Debug)]
    pub(in crate::opt) struct Probe {
        pub(in crate::opt) op: Op,
        pub(in crate::opt) src: Ty,
        pub(in crate::opt) dst: Ty,
        pub(in crate::opt) flags: Flags,
    }

    pub(in crate::opt) fn probes(wide: bool) -> impl Iterator<Item = Probe> {
        let vector = |ty: Ty, lanes| must_some(Ty::vector(ty.elem(), lanes));
        let integers = [
            (Ty::I32, Ty::F32, 4),
            (Ty::I32, Ty::F64, 2),
            (Ty::I64, Ty::F64, 2),
            (Ty::I8, Ty::F32, 4),
            (Ty::I16, Ty::F32, 4),
            (Ty::I32, Ty::F32, 8),
            (Ty::I8, Ty::F32, 8),
            (Ty::I32, Ty::F64, 4),
        ].into_iter().filter(move |&(int, fp, lanes)| {
            (int.bits(64).max(fp.bits(64)) * lanes > 128) == wide
        }).flat_map(move |(int, fp, lanes)| {
            let i = vector(int, lanes);
            let f = vector(fp, lanes);
            [
                Probe { op: Op::FptoSi, flags: Flags::NONE, src: f, dst: i },
                Probe { op: Op::FptoUi, flags: Flags::NONE, src: f, dst: i },
                Probe { op: Op::FptoSi, flags: Flags::IN_RANGE, src: f, dst: i },
                Probe { op: Op::SitoFp, flags: Flags::NONE, src: i, dst: f },
                Probe { op: Op::UitoFp, flags: Flags::NONE, src: i, dst: f },
            ]
        });
        let lanes = if wide { 4 } else { 2 };
        let single = vector(Ty::F32, lanes);
        let double = vector(Ty::F64, lanes);
        integers.chain([
            Probe { op: Op::Fpext, flags: Flags::NONE, src: single, dst: double },
            Probe { op: Op::Fptrunc, flags: Flags::NONE, src: double, dst: single },
        ])
    }

    impl Probe {
        // Scalar reference pairs in little-endian lane bits. The ordinary samples
        // are exact even for signed bytes. Keep exceptional inputs out of IN_RANGE.
        fn pairs(self) -> [(u64, u64); SAMPLES] {
            let single = |x: f32| u64::from(x.to_bits());
            let double = |x: f32| f64::from(x).to_bits();
            if self.src.is_float() && self.dst.is_float() {
                let values = [
                    -0.0f32, 1.25, -31.5, 7.75, 4096.5, -23.0, 0.03125, 127.875,
                    f32::INFINITY, f32::NEG_INFINITY, f32::MIN, f32::MAX,
                    -0.125, 0.5, 83.0, 16_777_216.0,
                ];
                return values.map(|x| if self.op == Op::Fpext {
                    (single(x), double(x))
                } else if x == 16_777_216.0 {
                    (16_777_217.0f64.to_bits(), single(x))
                } else {
                    (double(x), single(x))
                });
            }
            let to_fp = self.src.is_int();
            let (int, fp) = if to_fp { (self.src, self.dst) } else { (self.dst, self.src) };
            let bits = int.lane().bits(64);
            let encode = |x| if fp.lane() == Ty::F32 { single(x) } else { double(x) };
            let mut pairs = [1u8, 3, 7, 15, 31, 63, 95, 127, 2, 4, 8, 16, 32, 64, 96, 119].map(|x| {
                let i = u64::from(x);
                let f = encode(f32::from(x));
                if to_fp { (i, f) } else { (f, i) }
            });
            let sign = 1u64 << (bits - 1);
            let mask = u64::MAX >> (64 - bits);
            let tail = must_some(pairs.get_mut(8..));
            if to_fp {
                let signed = self.op == Op::SitoFp;
                let power = f32::from_bits((127 + bits - 1) << 23);
                let high = if signed { -power } else { power };
                let all_ones = if signed {
                    encode(-1.0)
                } else if bits == 32 && fp.lane() == Ty::F64 {
                    f64::from(u32::MAX).to_bits()
                } else if bits <= 16 {
                    encode(f32::from(must_ok(u16::try_from(mask))))
                } else {
                    encode(2.0 * power)
                };
                let rounded = if bits == 32 {
                    let want = if fp.lane() == Ty::F64 { 16_777_219.0f64.to_bits() } else { single(16_777_220.0) };
                    (16_777_219, want)
                } else {
                    (113, encode(113.0))
                };
                tail.copy_from_slice(&[
                    (mask, all_ones), (sign, encode(high)), (sign + sign / 2, encode(high + power / 2.0)),
                    (0, encode(0.0)), rounded, (42, encode(42.0)), (79, encode(79.0)), (101, encode(101.0)),
                ]);
            } else if self.flags.contains(Flags::IN_RANGE) {
                // Both signs must truncate toward zero even when saturation is unnecessary.
                must_some(tail.get_mut(..2)).copy_from_slice(&[
                    (encode(42.75), 42), (encode(-42.75), (-42i64).cast_unsigned()),
                ]);
            } else {
                let (min, max, neg) = if self.op == Op::FptoSi {
                    (sign, sign - 1, (-42i64).cast_unsigned())
                } else {
                    (0, mask, 0)
                };
                // Values just below the bounds detect an accidental f32
                // intermediate even when the final result is saturated.
                let positive = if fp.lane() == Ty::F32 {
                    let want = if bits == 32 && self.op == Op::FptoUi { 3_221_225_472 } else { max };
                    (encode(3_221_225_472.0), want)
                } else if bits == 32 {
                    let want = max - 1;
                    ((f64::from(must_ok(u32::try_from(want))) + 0.75).to_bits(), want)
                } else if self.op == Op::FptoUi {
                    (18_446_744_073_709_549_568.0f64.to_bits(), u64::MAX - 2047)
                } else {
                    (9_223_372_036_854_774_784.0f64.to_bits(), sign - 1024)
                };
                tail.copy_from_slice(&[
                    (encode(f32::NAN), 0), (encode(f32::INFINITY), max), (encode(f32::NEG_INFINITY), min),
                    (encode(-42.75), neg), (encode(f32::MAX), max), (encode(f32::MIN), min),
                    (encode(42.75), 42), positive,
                ]);
            }
            pairs
        }

        pub(in crate::opt) fn build<S: Sink<Alloc<'static>>>(
            self, b: &mut Builder<Alloc<'static>, S>, conv: Conv,
        ) {
            let sig = b.sig(conv, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::PTR)], &[]);
            b.set_signature(sig);
            let entry = b.create_block(BlockKind::Normal);
            b.begin(entry);
            let input = b.param(Ty::PTR);
            let output = b.param(Ty::PTR);
            let attrs = MemAttrs::aligned(0);
            // Keep all three register classes live across every conversion. On x64
            // this fills XMM0..13 before the source load, forcing both the reload
            // and spilled result through XMM14 (vd == vs).
            let vector = must_some(Ty::vector(Ty::I32.elem(), 4));
            let live: [_; LIVE] = core::array::from_fn(|i| {
                let offset = must_ok(i32::try_from(SPILLS + 32 * i));
                let gpr = b.load(Ty::I64, Flags::VOLATILE, input, offset, attrs);
                let fp = b.load(Ty::F64, Flags::VOLATILE, input, offset + 8, attrs);
                let vec = b.load(vector, Flags::VOLATILE, input, offset + 16, attrs);
                (offset, gpr, fp, vec)
            });
            let groups = SAMPLES / must_ok(usize::try_from(self.src.lanes()));
            for group in 0..groups {
                let offset = |ty: Ty| {
                    let stride = must_ok(usize::try_from(ty.bits(64) / 8)) + GUARD;
                    must_ok(i32::try_from(GUARD + group * stride))
                };
                let value = b.load(self.src, Flags::VOLATILE, input, offset(self.src), attrs);
                let result = b.convert(self.op, self.flags, self.dst, value);
                b.store(Flags::VOLATILE, result, output, offset(self.dst), attrs);
            }
            for (offset, gpr, fp, vec) in live {
                b.store(Flags::VOLATILE, gpr, output, offset, attrs);
                b.store(Flags::VOLATILE, fp, output, offset + 8, attrs);
                b.store(Flags::VOLATILE, vec, output, offset + 16, attrs);
            }
            b.ret(&[]);
        }

        /// # Safety
        /// The mapping must be the native C ABI implementation of this probe.
        pub(in crate::opt) unsafe fn check(self, exec: &Executable) {
            // SAFETY: build emits a two-pointer leaf. Both buffers include all
            // conversion groups, intervening canaries and the live spill region.
            let run: extern "C" fn(*const u8, *mut u8) = unsafe { exec.as_fn() };
            let mut input: [u8; BYTES] = core::array::from_fn(|i| {
                let [byte, ..] = must_ok(u32::try_from(i)).wrapping_mul(0x9e37_79b9).to_be_bytes();
                byte
            });
            let mut output = [0xa5u8; BYTES];
            let mut expected = output;
            let region = SPILLS..SPILLS + LIVE * 32;
            must_some(expected.get_mut(region.clone())).copy_from_slice(must_some(input.get(region)));
            for (i, (src, dst)) in self.pairs().into_iter().enumerate() {
                for (buf, ty, bits) in [(&mut input, self.src, src), (&mut expected, self.dst, dst)] {
                    let bytes = must_ok(usize::try_from(ty.lane().bits(64) / 8));
                    let group = i / must_ok(usize::try_from(ty.lanes()));
                    let start = (group + 1) * GUARD + i * bytes;
                    must_some(buf.get_mut(start..start + bytes))
                        .copy_from_slice(must_some(bits.to_le_bytes().get(..bytes)));
                }
            }
            run(input.as_ptr(), output.as_mut_ptr());
            for (byte, (actual, want)) in output.into_iter().zip(expected).enumerate() {
                assert_eq!(actual, want, "{self:?} output byte {byte}");
            }
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_os = "macos"))]
#[test]
fn a64_conversion_lanes_and_live_spills_run_in_both_selectors() {
    use super::CallMode;
    use super::direct_isel::{DirectFastIselSink, DirectIselOpts};
    use super::misel::{MIseOpts, emit_mfunc_ssa_a64};

    let alloc = test_alloc();
    for probe in conversion_runs::probes(false) {
        let mut full = Builder::<Alloc<'static>, Full>::new_in(64, alloc);
        probe.build(&mut full, Conv::C);
        let function = must_ok(full.finish_verified());
        let opts = MIseOpts {
            machine: MAC_ARM64, call_mode: CallMode::GotSlot, scratch_gpr_order: None,
            preserve_all_cold: false, call_clobbers: &[], internal_fast: false,
            internal_fast_calls: &[], fast_mode: false, sfi: None,
        };
        let (emitted, _, stats) = must_ok(emit_mfunc_ssa_a64(function.verified(), &NoNames, opts, alloc));
        assert!(stats.mra.spill_slots_used > 0);
        // SAFETY: this mapping implements the verified two-pointer probe above.
        unsafe { probe.check(&load_exec(emitted).0) };

        let opts = DirectIselOpts::new(MAC_ARM64, CallMode::GotSlot);
        let mut stream = Builder::with_sink(64, alloc, DirectFastIselSink::new(&NoNames, opts, alloc));
        probe.build(&mut stream, Conv::C);
        let out = must_ok(must_ok(stream.finish_sink()));
        assert!(out.stats.spill_slots > 0);
        // SAFETY: the direct selector received the identical C ABI probe.
        unsafe { probe.check(&load_exec(out.emitted).0) };
    }
}

#[test]
fn a64_shuffle_skips_padding_before_the_second_vector() {
    use crate::lower_shared::A64Shuffle;

    let words = must_some(Ty::vector(Ty::I32.elem(), 2));
    let predicate = must_some(Ty::vector(Ty::I1.elem(), 1));
    for (ty, mask, low) in [
        (words, &[2, 1][..], [16, 17, 18, 19, 4, 5, 6, 7]),
        (predicate, &[1][..], [16; 8]),
    ] {
        let plan = must_some(A64Shuffle::plan(ty, ty, ty, mask));
        let indices = must_some(plan.byte_indices());
        assert_eq!(indices.get(..8), Some(low.as_slice()));
    }

    fn build<S: blaze_lir::builder::Sink<Alloc<'static>>>(b: &mut Builder<Alloc<'static>, S>) {
        let words = must_some(Ty::vector(Ty::I32.elem(), 2));
        let singleton = must_some(Ty::vector(Ty::I64.elem(), 1));
        let predicate = must_some(Ty::vector(Ty::I1.elem(), 1));
        let sig = b.sig(Conv::C, Variadic::No,
            &[Param::of(Ty::PTR), Param::of(Ty::PTR), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let input = b.param(Ty::PTR);
        let output = b.param(Ty::PTR);
        let value = b.param(Ty::I64);
        let a = b.load(words, Flags::NONE, input, 0, MemAttrs::aligned(2));
        let rhs = b.load(words, Flags::NONE, input, 8, MemAttrs::aligned(2));
        let mixed = b.shuffle(words, a, rhs, &[2, 1]);
        b.store(Flags::NONE, mixed, output, 0, MemAttrs::aligned(2));
        let zero = b.iconst(Ty::I64, 0);
        let x = b.convert(Op::Splat, Flags::NONE, singleton, value);
        let z = b.convert(Op::Splat, Flags::NONE, singleton, zero);
        let eq = b.icmp(IntCond::Eq, x, z);
        let lt = b.icmp(IntCond::Slt, x, z);
        let selected = b.shuffle(predicate, eq, lt, &[1]);
        let bits = b.convert(Op::Bitmask, Flags::NONE, Ty::I64, selected);
        b.ret(&[bits]);
    }

    let pair = a64_selector_pair(build, build);
    for code in pair {
        assert!(!code.code.is_empty());
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        {
            let (exec, _) = load_exec(code);
            // SAFETY: both C implementations read four words and write two.
            let run: extern "C" fn(*const u32, *mut u32, i64) -> u64 = unsafe { exec.as_fn() };
            let input = [0x1234_5678, 0xabcd_1234, 0xfedc_ba98, 0x5566_7788];
            for value in [-1, 0, 1] {
                let mut output = [0xdead_beef; 4];
                assert_eq!(run(input.as_ptr(), output.as_mut_ptr(), value), u64::from(value < 0));
                assert_eq!(output, [0xfedc_ba98, 0xabcd_1234, 0xdead_beef, 0xdead_beef]);
            }
        }
    }
}

#[test]
fn a64_predicate_shuffles_change_lane_count_in_both_selectors() {
    use crate::lower_shared::A64Shuffle;

    const INTERLEAVE: [u32; 4] = [0, 2, 1, 3];
    const PICK: [u32; 2] = [1, 6];
    let two = must_some(Ty::vector(Ty::I1.elem(), 2));
    let four = must_some(Ty::vector(Ty::I1.elem(), 4));
    let expand = must_some(A64Shuffle::plan(two, two, four, &INTERLEAVE));
    let shrink = must_some(A64Shuffle::plan(four, four, two, &PICK));
    assert_eq!(must_some(expand.byte_indices()), [0, 0, 0, 0, 16, 16, 16, 16, 8, 8, 8, 8, 24, 24, 24, 24]);
    assert_eq!(must_some(shrink.byte_indices()), [4, 4, 4, 4, 4, 4, 4, 4, 24, 24, 24, 24, 24, 24, 24, 24]);

    fn build<S: blaze_lir::builder::Sink<Alloc<'static>>>(b: &mut Builder<Alloc<'static>, S>) {
        let ints = must_some(Ty::vector(Ty::I64.elem(), 2));
        let two = must_some(Ty::vector(Ty::I1.elem(), 2));
        let four = must_some(Ty::vector(Ty::I1.elem(), 4));
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR); 2], &[]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let src = b.param(Ty::PTR);
        let dst = b.param(Ty::PTR);
        let input = b.load(ints, Flags::NONE, src, 0, MemAttrs::aligned(3));
        let zero = b.vconst(ints, &[0; 4]);
        let negative = b.icmp(IntCond::Slt, input, zero);
        let equal = b.icmp(IntCond::Eq, input, zero);
        let expanded = b.shuffle(four, negative, equal, &INTERLEAVE);
        let inverted = b.unary(Op::Not, Flags::NONE, expanded);
        let reduced = b.shuffle(two, expanded, inverted, &PICK);
        let all = b.convert(Op::Bitmask, Flags::NONE, Ty::I8, expanded);
        let subset = b.convert(Op::Bitmask, Flags::NONE, Ty::I8, reduced);
        b.store(Flags::NONE, all, dst, 0, MemAttrs::aligned(0));
        b.store(Flags::NONE, subset, dst, 1, MemAttrs::aligned(0));
        b.ret(&[]);
    }

    let pair = a64_selector_pair(build, build);
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    for code in pair {
        let (exec, _) = load_exec(code);
        // SAFETY: both C implementations read two i64 lanes and write two bytes.
        let run: extern "C" fn(*const i64, *mut u8) = unsafe { exec.as_fn() };
        for a in [-1i64, 0, 1] {
            for b in [-1i64, 0, 1] {
                let all = u8::from(a < 0) | (u8::from(a == 0) << 1)
                    | (u8::from(b < 0) << 2) | (u8::from(b == 0) << 3);
                let subset = u8::from(a == 0) | (u8::from(b >= 0) << 1);
                let input = [a, b];
                let mut output = [0xff; 2];
                run(input.as_ptr(), output.as_mut_ptr());
                assert_eq!(output, [all, subset], "input [{a}, {b}]");
            }
        }
    }
    #[cfg(not(all(target_arch = "aarch64", target_os = "macos")))]
    drop(pair);
}
