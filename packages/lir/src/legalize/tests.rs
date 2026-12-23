//! Scalar and target-aware vector legalization, and soft-float routine binding.

use blaze_own::Alloc;
use blaze_own::testing::{TestHeap, heap};

use super::{LegalizeError, QuadRoutines, SoftFloat, VectorTarget, legalize, legalize_for};
use crate::{
    tests::{must_ok, must_ok_msg, must_some, must_some_msg},
    BlockKind, Builder, Flags, Full, Func, Op, Ty, Value, View,
    builder::{Param, Variadic},
    eval::{Outcome, Val, run_in},
    func::{Conv, RefId, RefKind},
    print,
    ty::Scalar,
};

#[test]
fn table_reservation_preserves_the_allocation_failure() {
    use blaze_own::AllocFailure;
    use core::error::Error;

    for cause in [
        AllocFailure::CapacityOverflow { what: "u32", len: usize::MAX, additional: 1 },
        AllocFailure::Refused { what: "u32", layout: core::alloc::Layout::new::<u32>() },
    ] {
        let error = LegalizeError::allocation("value map", cause);
        assert_eq!(error.source().and_then(|e| e.downcast_ref::<AllocFailure>()), Some(&cause));
        let message = error.to_string();
        assert!(message.contains("value map"));
        assert!(message.contains(cause.to_string().as_str()));
    }
    assert!(LegalizeError::full("instructions").source().is_none());
}

#[test]
fn previous_legalization_version_is_rejected() {
    // Records are addressed by key. A miss rejects old code before its bytes are opened.
    let prefix = || blaze_ids::Hasher::new("legalization code record test");
    let mut current = prefix();
    super::hash_version(&mut current);
    let mut previous = prefix();
    previous.part(&1u32.to_le_bytes());
    let mut expected = prefix();
    expected.part(&2u32.to_le_bytes());
    let key = current.finish();
    assert_eq!(key, expected.finish());
    assert_ne!(key, previous.finish());
    assert_ne!(key, prefix().finish(), "unversioned records must also miss");
}

/// Binds no routine.
struct NoRoutines;

impl QuadRoutines for NoRoutines {
    fn routine(&self, _: SoftFloat) -> Option<RefId> {
        None
    }
}

/// Binds `__addtf3` only, to one reference.
struct AddOnly(RefId);

impl QuadRoutines for AddOnly {
    fn routine(&self, r: SoftFloat) -> Option<RefId> {
        (r == SoftFloat::AddTf3).then_some(self.0)
    }
}

const I32: Param = Param::of(Ty::I32);
const F128: Param = Param::of(Ty::F128);

/// A test target with one register width and no vector subtraction or reduction.
struct Registers(Ty);

impl VectorTarget for Registers {
    fn native(&self, ty: Ty) -> bool {
        ty == self.0
    }

    fn supports(&self, view: &View<'_>, inst: usize) -> bool {
        let ty = Ty(view.tys[inst]);
        (!ty.is_vector() || self.native(ty)) && !matches!(view.op(inst), Op::Sub | Op::ReduceMul)
    }
}

#[test]
fn mask_stores_pack_lane_zero_lowest_and_preserve_byte_boundaries() {
    use crate::{builder::MemAttrs, func::SlotKind};

    for lanes in [4, 8, 16, 32, 64, 128] {
        let ty = must_some(Ty::vector(Scalar::I1, lanes));
        let int = must_some(Ty::int(lanes.max(8)));
        let bits = 0xb8e3_016b_8742_f5aa_0321_f0dc_3578_49b5u128 >> (128 - lanes);
        let words: [u32; 4] = core::array::from_fn(|i| crate::arith::low_u32(bits >> (32 * i)));
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, heap().alloc());
        let sig = b.sig(Conv::C, Variadic::No, &[], &[Param::of(int)]);
        b.set_signature(sig);
        let slot = b.slot(1 + crate::arith::ceil_div_u32(lanes, 8), 0, SlotKind::Temp);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let ptr = b.slot_addr(slot);
        let mask = b.vconst(ty, &words[..crate::index(ty.const_words())]);
        b.store(Flags::NONE, mask, ptr, 1, MemAttrs::aligned(0));
        let packed = b.load(int, Flags::NONE, ptr, 1, MemAttrs::aligned(0));
        b.ret(&[packed]);
        let mut func = must_ok_msg(b.finish_checked(), "valid mask store");
        must_ok_msg(legalize(&mut func, &NoRoutines, heap().alloc()), "pack the mask");
        let outcome = must_ok_msg(run_in(func.view(), &[], 10_000, TestHeap), "evaluate packed store");
        let Outcome::Returned(values) = outcome else {
            panic!("{outcome:?}");
        };
        assert_eq!(&values[..], &[Val::Int(bits)], "{lanes} lanes");
    }
}

#[test]
fn only_wide_arguments_split_and_only_reductions_read_lanes() {
    for lanes in [4, 8] {
        let native = must_some_msg(Ty::vector(Scalar::I32, lanes), "native width");
        let wide = must_some_msg(Ty::vector(Scalar::I32, lanes * 2), "double width");
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, heap().alloc());
        let sig = b.sig(Conv::C, Variadic::No, &[I32], &[I32; 2]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let join = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I32);
        let a = b.convert(Op::Splat, Flags::NONE, native, x);
        let c = b.convert(Op::Splat, Flags::NONE, wide, x);
        b.jump((join, &[a, c]));
        b.begin(join);
        let a = b.param(native);
        let c = b.param(wide);
        let mut product = |v| {
            let sum = b.binary(Op::Add, Flags::NONE, v, v);
            b.convert(Op::ReduceMul, Flags::NONE, Ty::I32, sum)
        };
        let results = [product(a), product(c)];
        b.ret(&results);
        let mut func = must_ok_msg(b.finish_checked(), "mixed vector widths");
        must_ok_msg(legalize_for(&mut func, &|_| None, heap().alloc(), Some(&Registers(native))), "split the wide argument");
        let view = func.view();
        assert_eq!(view.params(join).len(), 3);
        assert!(view.params(join).all(|i| Ty(view.tys[i]) == native));
        assert!(view.tys.iter().all(|&bits| Ty(bits) != wide));
        let count = |op| (0..view.len()).filter(|&i| view.op(i) == op).count();
        assert_eq!(count(Op::Add), 3);
        assert_eq!(count(Op::Splat), 3);
        assert_eq!(count(Op::ReduceMul), 0);
        assert_eq!(count(Op::Extract), 3 * crate::index(lanes));
        assert_eq!(count(Op::Insert), 0);
    }
}

#[test]
fn rejected_vector_params_repack_after_the_full_prefix() {
    struct ScalarParams(Registers);

    impl VectorTarget for ScalarParams {
        fn native(&self, ty: Ty) -> bool {
            self.0.native(ty)
        }

        fn supports(&self, view: &View<'_>, inst: usize) -> bool {
            !(view.op(inst) == Op::Param && Ty(view.tys[inst]).is_vector()) && self.0.supports(view, inst)
        }
    }

    let native = must_some_msg(Ty::vector(Scalar::I32, 4), "v4i32");
    for vector in [native, must_some_msg(Ty::vector(Scalar::I32, 8), "v8i32")] {
        let mut b = Builder::<Alloc<'static>, Full>::new_in(64, heap().alloc());
        let sig = b.sig(Conv::C, Variadic::No, &[I32; 2], &[I32]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        let join = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I32);
        let y = b.param(Ty::I32);
        let a = b.convert(Op::Splat, Flags::NONE, vector, x);
        let c = b.convert(Op::Splat, Flags::NONE, vector, y);
        let diff = b.binary(Op::Sub, Flags::NONE, a, c);
        b.jump((join, &[a, diff, y]));
        b.begin(join);
        let a = b.param(vector);
        let diff = b.param(vector);
        let y = b.param(Ty::I32);
        let sum = b.binary(Op::Add, Flags::NONE, a, diff);
        let lane = b.extract(sum, vector.lanes() - 1);
        let result = b.binary(Op::Sub, Flags::NONE, lane, y);
        b.ret(&[result]);

        let mut func = must_ok_msg(b.finish_checked(), "two vector parameters and a scalar");
        must_ok_msg(legalize_for(&mut func, &|_| None, heap().alloc(), Some(&ScalarParams(Registers(native)))), "scalar edges");
        let view = func.view();
        let scalars = 2 * crate::index(vector.lanes());
        assert_eq!(view.params(join).len(), scalars + 1);
        assert!(view.params(join).all(|i| Ty(view.tys[i]) == Ty::I32));
        assert_eq!(view.block(join).filter(|&i| view.op(i) == Op::Insert).count(), scalars);
        assert!(view.block(join).any(|i| view.op(i) == Op::Add && Ty(view.tys[i]) == native));

        must_ok_msg(legalize(&mut func, &NoRoutines, heap().alloc()), "expand retained vectors");
        let outcome = must_ok_msg(run_in(func.view(), &[Val::Int(7), Val::Int(4)], 10_000, TestHeap), "evaluate");
        let Outcome::Returned(values) = outcome else {
            panic!("{outcome:?}");
        };
        assert_eq!(&values[..], &[Val::Int(6)]);
    }
}

#[test]
fn scalarized_producer_feeds_native_add() {
    let native = must_some_msg(Ty::vector(Scalar::I32, 4), "v4i32");
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, heap().alloc());
    let sig = b.sig(Conv::C, Variadic::No, &[I32; 2], &[I32]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I32);
    let y = b.param(Ty::I32);
    let a = b.convert(Op::Splat, Flags::NONE, native, x);
    let c = b.convert(Op::Splat, Flags::NONE, native, y);
    let diff = b.binary(Op::Sub, Flags::NONE, a, c);
    let sum = b.binary(Op::Add, Flags::NONE, diff, a);
    let result = b.extract(sum, 3);
    b.ret(&[result]);
    let mut func = must_ok_msg(b.finish_checked(), "subtraction followed by addition");
    must_ok_msg(legalize_for(&mut func, &|_| None, heap().alloc(), Some(&Registers(native))), "repack subtraction");
    let view = func.view();
    let count = |op, ty| (0..view.len()).filter(|&i| view.op(i) == op && Ty(view.tys[i]) == ty).count();
    assert_eq!(count(Op::Sub, Ty::I32), 4);
    assert_eq!(count(Op::Sub, native), 0);
    assert_eq!(count(Op::Add, native), 1);
    assert_eq!(count(Op::Add, Ty::I32), 0);

    // The evaluator takes scalar LIR, so expand the retained vectors before checking the result.
    must_ok_msg(legalize(&mut func, &NoRoutines, heap().alloc()), "expand retained vectors");
    let outcome = must_ok_msg(run_in(func.view(), &[Val::Int(7), Val::Int(4)], 10_000, TestHeap), "evaluate");
    let Outcome::Returned(values) = outcome else {
        panic!("{outcome:?}");
    };
    assert_eq!(&values[..], &[Val::Int(10)]);
}

/// `fn(a0..a3, b0..b3: i32) -> (i32, i32, i32, i32)`: the lanes of `<a> + <b>` as
/// `<4 x i32>`, built with `insert`, `add` and `extract`.
fn add_v4i32() -> Func<Alloc<'static>> {
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, heap().alloc());
    let sig = b.sig(Conv::C, Variadic::No, &[I32; 8], &[I32; 4]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let args: [Value; 8] = core::array::from_fn(|_| b.param(Ty::I32));
    let v4 = must_some_msg(Ty::vector(Scalar::I32, 4), "`<4 x i32>` is a LIR type");
    let mut a = b.uninit(v4);
    let mut c = b.uninit(v4);
    for k in 0..4 {
        a = b.insert(a, args[k], must_ok(u32::try_from(k)));
        c = b.insert(c, args[4 + k], must_ok(u32::try_from(k)));
    }
    let sum = b.binary(Op::Add, Flags::NONE, a, c);
    let lanes: [Value; 4] = core::array::from_fn(|k| b.extract(sum, must_ok(u32::try_from(k))));
    b.ret(&lanes);
    must_ok_msg(b.finish_checked(), "the vector add is valid LIR")
}

/// `fn(x: f128, y: f128) -> f128 { x + y }`, with a reference for `__addtf3` (place 0).
fn add_f128() -> (Func<Alloc<'static>>, RefId) {
    let mut b = Builder::<Alloc<'static>, Full>::new_in(64, heap().alloc());
    let sig = b.sig(Conv::C, Variadic::No, &[F128, F128], &[F128]);
    b.set_signature(sig);
    let addtf3 = b.reference(RefKind::Func, 0);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let (x, y) = (b.param(Ty::F128), b.param(Ty::F128));
    let sum = b.binary(Op::Fadd, Flags::NONE, x, y);
    b.ret(&[sum]);
    (must_ok_msg(b.finish_checked(), "the f128 add is valid LIR"), addtf3)
}

/// The next of a splitmix64 sequence: fixed inputs, the same on every run.
fn next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// LIR's rule (lib.rs, "Semantics"): an operation without flags is defined, and `add` on
/// integers wraps (Cranelift's `iadd`, LLVM's `add` without `nsw`/`nuw`), lane by lane on a
/// vector (op.rs: "Floats, scalar or lane by lane"; integer arithmetic likewise). So lane `k`
/// of `<a> + <b>` is `a[k].wrapping_add(b[k])`. The evaluator has no vectors (eval.rs: "Anything
/// else (a vector, ...)" is refused), so the input is checked against that rule, not against
/// a run of it; the output must have no vector left and give the rule's lanes on eight fixed
/// pseudo-random inputs (edge values among them by the wrap). A legalize that dropped a lane,
/// swapped two, or lost the wrap fails.
///
/// Expected line: `test legalize::tests::scalarize_add_v4i32 ... ok`.
#[test]
fn scalarize_add_v4i32() {
    let mut func = add_v4i32();
    let stats = must_ok_msg(legalize(&mut func, &NoRoutines, heap().alloc()), "a vector add legalizes");
    assert!(stats.scalarized >= 1, "{stats:?}");
    assert!(func.tys.iter().all(|&ty| !Ty(ty).is_vector()), "a vector is left:\n{}", print(func.view()));
    let mut state = 0x5eed_u64;
    for case in 0..8 {
        let inputs: [u32; 8] = core::array::from_fn(|_| match case {
            0 => u32::MAX,
            _ => crate::arith::low_u32(u128::from(next(&mut state))),
        });
        let args: [Val; 8] = core::array::from_fn(|k| Val::Int(u128::from(inputs[k])));
        let outcome = must_ok_msg(run_in(func.view(), &args, 10_000, TestHeap), "the scalar function runs in the evaluator");
        let Outcome::Returned(values) = outcome else {
            panic!("case {case}: {outcome:?}");
        };
        let expected: [Val; 4] = core::array::from_fn(|k| Val::Int(u128::from(inputs[k].wrapping_add(inputs[4 + k]))));
        assert_eq!(&values[..], &expected[..], "case {case}: {inputs:?}");
    }
}

/// compiler_builtins (float/add.rs, nightly-2026-10-27): `pub extern "C" fn __addtf3(a: f128,
/// b: f128) -> f128`, the routine LLVM itself calls for an `fadd fp128` on a target with no
/// quad-precision unit (aarch64). After legalize the add is a `call` of the reference the
/// caller bound for [`SoftFloat::AddTf3`], whose symbol is `__addtf3`, and no `fadd` is left;
/// with no routine bound, legalize refuses by the routine's name.
///
/// Expected line: `test legalize::tests::f128_add_becomes_call ... ok`.
#[test]
fn f128_add_becomes_call() {
    assert_eq!(SoftFloat::AddTf3.symbol(), "__addtf3");
    let (mut func, addtf3) = add_f128();
    let stats = must_ok_msg(legalize(&mut func, &AddOnly(addtf3), heap().alloc()), "an f128 add legalizes");
    assert_eq!((stats.calls, stats.routines), (1, SoftFloat::AddTf3.bit()), "{stats:?}");
    let text = print(func.view());
    let callee = addtf3.to_string();
    assert!(text.lines().any(|line| line.contains("= call") && line.contains(&callee)), "no call of {callee} (__addtf3):\n{text}");
    assert!(!text.contains("fadd"), "an `fadd` is left:\n{text}");

    let (mut unbound, _) = add_f128();
    let refused = legalize(&mut unbound, &NoRoutines, heap().alloc());
    assert_eq!(refused, Err(LegalizeError::NoRoutine(SoftFloat::AddTf3)));
}

#[test]
fn targeted_quad_binding_reuses_the_existing_function_reference() {
    let (mut func, addtf3) = add_f128();
    let target = Registers(must_some(Ty::vector(Scalar::I32, 4)));
    let stats = must_ok_msg(legalize_for(&mut func, &|_| Some(0), heap().alloc(), Some(&target)), "bind by place");
    assert_eq!(stats.routines, SoftFloat::AddTf3.bit());
    assert_eq!(func.refs.len(), 1);
    assert_eq!(func.refs[addtf3.index()].place, 0);
}
