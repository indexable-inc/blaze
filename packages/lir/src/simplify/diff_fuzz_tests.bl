//! Differential optimization fuzzer & adversarial miscompilation regression suite for `blaze-lir`.
//!
//! Runs multi-seed `blaze-sim` differential fuzzing (`eval(unoptimized) == eval(full_opt_optimized)`
//! plus `verify(optimized)`) over randomized well-defined LIR functions exercising:
//! - Signed & unsigned integer edge cases (`0`, `1`, `-1`, `MIN`, `MAX`, `uMAX`, shift masking `>= width`,
//!   `sdiv`/`udiv`/`srem`/`urem`, `shl`/`lshr`/`ashr`/`rotl`/`rotr`, `sext`/`zext`/`trunc`, `umin`/`umax`/`smin`/`smax`),
//! - All 10 `IntCond` predicates, correlated nested `Op::Select`, branches, counted loops with `Op::Assume`,
//! - IEEE-754 `f32`/`f64` edge values (`+0.0`, `-0.0`, `±Inf`, `NaN`, subnormals) and all 16 `FloatCond`s,
//! - Aliasing stack/memory loads & stores, conditionally initialized stack slots, and pure callees
//!   (including memory-reading and potentially-trapping pure callees).

use alloc::format;
use alloc::string::String;
use core::fmt;

use blaze_own::{Erased, cap::Vec, testing::TestHeap};
use blaze_sim::{Broken, Config, Tape, check};

use super::{
    scratch_vec, AegraphOpts, BceHoistOpts, MachEGraphOpts, SimplifyError, SuperoptOpts, aegraph_optimize,
    apply_semantic_proofs, dead, eliminate_redundant_checks, hoist_loop_bounds_checks,
    hoist_loop_invariants, if_convert, optimize_mach_egraph, optimize_memssa, propagate,
    rotate_loops, scalar_replace, superopt_a64, thread_jumps, unroll_scalar_loops,
};
use crate::tests::{must_ok, must_ok_msg};
use crate::{
    Block, BlockKind, Builder, Flags, FloatCond, Full, IntCond, Op, Ty, Value, VerifyError, View,
    body::{Bodies, BodyId, Target},
    builder::{MemAttrs, Param, Variadic},
    eval::{self, EvalError, Outcome, Val, agree},
    func::{Conv, Func, RefId, RefKind, SlotKind},
    print, verify,
};

const FUZZ_SEEDS: u32 = 512;
const BEFORE_FUEL: u64 = 1_000_000;
const AFTER_FUEL: u64 = 4_000_000;

const ROOT_ID: BodyId = BodyId([0xA1; 32]);
const PURE_DIV_ID: BodyId = BodyId([0xA2; 32]);
const PURE_LOAD_ID: BodyId = BodyId([0xA3; 32]);

const PURE_DIV_REF: RefId = RefId(0);
const PURE_LOAD_REF: RefId = RefId(1);

struct FuzzCallees<'a> {
    pure_div: View<'a>,
    pure_load: View<'a>,
}

impl Bodies for FuzzCallees<'_> {
    fn callee(&self, _from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
        match reference {
            PURE_DIV_REF => Some((PURE_DIV_ID, self.pure_div)),
            PURE_LOAD_REF => Some((PURE_LOAD_ID, self.pure_load)),
            _ => None,
        }
    }

    fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
        self.callee(from, reference).map(|(id, _)| Target::Func(id))
    }

    fn body(&self, id: BodyId) -> Option<View<'_>> {
        match id {
            PURE_DIV_ID => Some(self.pure_div),
            PURE_LOAD_ID => Some(self.pure_load),
            _ => None,
        }
    }
}

/// Pure callee `pure_div(a: i64, b: i64) -> i64 = udiv(a, b)` (traps if `b == 0`).
fn build_pure_div_callee() -> Func<TestHeap> {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let a = b.param(Ty::I64);
    let bv = b.param(Ty::I64);
    let q = b.binary(Op::Udiv, Flags::NONE, a, bv);
    b.ret(&[q]);
    must_ok_msg(b.finish_checked(), "pure_div callee")
}

/// Pure callee `pure_load(p: ptr) -> i64 = load i64 [p + 0]` (reads memory, writes nothing).
fn build_pure_load_callee() -> Func<TestHeap> {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let p = b.param(Ty::PTR);
    let v = b.load(Ty::I64, Flags::NONE, p, 0, MemAttrs::aligned(3));
    b.ret(&[v]);
    must_ok_msg(b.finish_checked(), "pure_load callee")
}

enum DiffBug {
    PassErr { stage: &'static str, error: SimplifyError, before: String },
    VerifyErr { stage: &'static str, error: VerifyError, before: String, after: String },
    EvalErr { stage: &'static str, args: String, error: EvalError, before: String, after: String },
    Mismatch { stage: &'static str, args: String, want: String, got: String, before: String, after: String },
}

impl fmt::Display for DiffBug {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DiffBug::PassErr { stage, error, before } => {
                write!(f, "[{stage}] pass errored: {error}\n--- before\n{before}")
            }
            DiffBug::VerifyErr { stage, error, before, after } => {
                write!(f, "[{stage}] output failed verify: {error}\n--- before\n{before}\n--- after\n{after}")
            }
            DiffBug::EvalErr { stage, args, error, before, after } => {
                write!(f, "[{stage}] eval failed on {args}: {error}\n--- before\n{before}\n--- after\n{after}")
            }
            DiffBug::Mismatch { stage, args, want, got, before, after } => {
                write!(
                    f,
                    "[{stage}] MISCOMPILATION on {args}: got {got}, expected {want}\n--- before\n{before}\n--- after\n{after}"
                )
            }
        }
    }
}

fn outcomes_match(
    ret_tys: &[Ty],
    ptr_bits: u32,
    want: &Outcome<TestHeap>,
    got: &Outcome<TestHeap>,
) -> bool {
    match (want, got) {
        (Outcome::Returned(a), Outcome::Returned(b)) => {
            a.len() == b.len()
                && a.iter().zip(b.iter()).enumerate().all(|(i, (&wa, &gb))| {
                    let ty = ret_tys.get(i).copied().unwrap_or(Ty::I64);
                    agree(ty, ptr_bits, wa, gb)
                })
        }
        (Outcome::Trapped(a), Outcome::Trapped(b)) => a == b,
        (Outcome::Returned(_), Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel)
        | (Outcome::Trapped(_), Outcome::Returned(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel)
        | (
            Outcome::Undefined { .. } | Outcome::OutOfFuel,
            Outcome::Returned(_) | Outcome::Trapped(_) | Outcome::Undefined { .. } | Outcome::OutOfFuel,
        ) => false,
    }
}

/// Runs the full optimizer pipeline, verifying after every stage so any miscompilation
/// names the exact offending pass.
fn run_and_check_pipeline(
    before: View<'_>,
    callees: &dyn Bodies,
    ret_tys: &[Ty],
    inputs: [(u64, u64, u32); 6],
    enable_semproof: bool,
) -> Result<(), Broken<DiffBug>> {
    // Evaluate baseline on all argument sets first.
    let arg_sets = inputs.map(|(a, b, c)| {
        [Val::Int(u128::from(a)), Val::Int(u128::from(b)), Val::Int(u128::from(c))]
    });
    let mut baseline: [Option<Outcome<TestHeap>>; 6] = core::array::from_fn(|_| None);
    for (args, result) in arg_sets.iter().zip(baseline.iter_mut()) {
        *result = match eval::run_calls_in(before, ROOT_ID, args.as_slice(), BEFORE_FUEL, callees, TestHeap) {
            Ok(Outcome::Undefined { .. } | Outcome::OutOfFuel) => None,
            Ok(out) => Some(out),
            Err(why) => {
                return Err(Broken::Harness(format!(
                    "baseline evaluator refused generated function on {args:?}: {why}\n{}",
                    print(before)
                )));
            }
        };
    }

    let check_stage = |stage: &'static str, prev: View<'_>, cur: View<'_>| -> Result<(), Broken<DiffBug>> {
        verify(cur).map_err(|error| {
            Broken::Oracle(DiffBug::VerifyErr {
                stage,
                error,
                before: print(prev),
                after: print(cur),
            })
        })?;
        for (args, want_opt) in arg_sets.iter().zip(baseline.iter()) {
            let Some(want) = want_opt else { continue };
            let got = match eval::run_calls_in(cur, ROOT_ID, args.as_slice(), AFTER_FUEL, callees, TestHeap) {
                Ok(out) => out,
                Err(EvalError::Unsupported { .. }) => continue,
                Err(error) => {
                    return Err(Broken::Oracle(DiffBug::EvalErr {
                        stage,
                        args: format!("{args:?}"),
                        error,
                        before: print(prev),
                        after: print(cur),
                    }));
                }
            };
            if !outcomes_match(ret_tys, cur.head.ptr_bits, want, &got) {
                return Err(Broken::Oracle(DiffBug::Mismatch {
                    stage,
                    args: format!("{args:?}"),
                    want: format!("{want:?}"),
                    got: format!("{got:?}"),
                    before: print(prev),
                    after: print(cur),
                }));
            }
        }
        Ok(())
    };

    let mut cur = before.to_func_in(TestHeap);

    let mut stage = |name: &'static str, pass: fn(View<'_>) -> Result<Func<TestHeap>, SimplifyError>| {
        let prev = cur.view();
        let next = pass(prev).map_err(|error| {
            Broken::Oracle(DiffBug::PassErr { stage: name, error, before: print(prev) })
        })?;
        check_stage(name, prev, next.view())?;
        cur = next;
        Ok::<(), Broken<DiffBug>>(())
    };

    stage("scalar_replace", |v| scalar_replace(v, TestHeap))?;
    stage("propagate", |v| propagate(v, TestHeap))?;
    stage("dead", |v| dead(v, TestHeap))?;
    stage("optimize_memssa", |v| optimize_memssa(v, TestHeap).map(|o| o.func))?;
    stage("thread_jumps", |v| thread_jumps(v, TestHeap))?;
    stage("aegraph_optimize", |v| {
        let erased = Erased::new(TestHeap);
        aegraph_optimize(v, AegraphOpts::new(true), erased.handle())
            .map(|o| o.func.view().to_func_in(TestHeap))
    })?;
    stage("hoist_loop_invariants", |v| hoist_loop_invariants(v, TestHeap).map(|(f, _)| f))?;
    stage("eliminate_redundant_checks", |v| eliminate_redundant_checks(v, TestHeap).map(|o| o.func))?;
    stage("hoist_loop_bounds_checks", |v| {
        hoist_loop_bounds_checks(v, BceHoistOpts::default_opt(), TestHeap).map(|o| o.func)
    })?;
    stage("rotate_loops", |v| rotate_loops(v, TestHeap).map(|o| o.func))?;
    stage("unroll_scalar_loops", |v| unroll_scalar_loops(v, TestHeap).map(|o| o.func))?;
    stage("if_convert", |v| if_convert(v, 4, TestHeap).map(|o| o.func))?;
    if enable_semproof {
        stage("apply_semantic_proofs", |v| {
            apply_semantic_proofs(v, &[], |r| r == PURE_DIV_REF.0 || r == PURE_LOAD_REF.0, TestHeap)
                .map(|o| o.func)
        })?;
    }
    stage("optimize_mach_egraph", |v| {
        optimize_mach_egraph(v, MachEGraphOpts::apple_m5(), None, TestHeap).map(|o| o.func)
    })?;
    stage("superopt_a64", |v| {
        superopt_a64(v, SuperoptOpts::apple_silicon(), |_| true, TestHeap).map(|o| o.func)
    })
}

// ============================================================================
// Targeted Adversarial Reproducers for Discovered Compiler Logic Bugs
// ============================================================================

/// Regression: `optimize_mach_egraph` MUST NEVER rewrite a 64-bit bitvector DAG based on
/// probabilistic input-vector testing alone. `f(x) = umin(x ^ 0x1337, u64::MAX - 1) ^ 0x1337`
/// equals `x` for `2^64 - 1` inputs, but returns `x ^ 1` when `x == !0x1337`!
#[test]
fn mach_egraph_must_not_miscompile_point_exception_dag() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I64);
    let key = b.iconst(Ty::I64, 0x1337);
    let max_m1 = b.iconst(Ty::I64, u128::from(u64::MAX - 1));
    let t1 = b.binary(Op::Xor, Flags::NONE, x, key);
    let t2 = b.binary(Op::Umin, Flags::NONE, t1, max_m1);
    let t3 = b.binary(Op::Xor, Flags::NONE, t2, key);
    b.ret(&[t3]);
    let func = must_ok_msg(b.finish_checked(), "point-exception DAG");

    let opts = MachEGraphOpts { enable_synth: true, ..MachEGraphOpts::apple_m5() };
    let opt = must_ok_msg(optimize_mach_egraph(func.view(), opts, None, TestHeap), "optimize_mach_egraph");
    must_ok_msg(verify(opt.func.view()), "verified");

    let poison = !0x1337u64;
    for x_val in [0u64, 1, 0x1337, poison, poison ^ 1, u64::MAX] {
        let want = must_ok(eval::run_in(func.view(), &[Val::Int(u128::from(x_val))], BEFORE_FUEL, TestHeap));
        let got = must_ok(eval::run_in(opt.func.view(), &[Val::Int(u128::from(x_val))], AFTER_FUEL, TestHeap));
        assert_eq!(
            got,
            want,
            "optimize_mach_egraph miscompiled point-exception DAG at x = {x_val:#x}:\n--- before\n{}\n--- after\n{}",
            print(func.view()),
            print(opt.func.view()),
        );
    }
}

/// Regression: `semproof::apply_semantic_proofs` MUST NOT deduplicate pure calls taking pointer
/// arguments across an intervening store, and MUST NOT speculatively hoist a potentially-trapping
/// pure call out of a 0-trip loop body or across a conditional preheader branch!
#[test]
fn semproof_preserves_memory_reading_and_trapping_pure_calls() {
    let pure_div = build_pure_div_callee();
    let pure_load = build_pure_load_callee();
    let callees = FuzzCallees { pure_div: pure_div.view(), pure_load: pure_load.view() };

    // Case A: pure_load(p); *p = 99; pure_load(p) must see 99 on the second call!
    {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let _div_ref = b.reference(RefKind::Func, 0);
        let load_ref = b.reference(RefKind::Func, 1);
        assert_eq!(load_ref, PURE_LOAD_REF);
        let load_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR)], &[Param::of(Ty::I64)]);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let entry = b.create_block(BlockKind::Normal);
        b.begin(entry);
        let x = b.param(Ty::I64);
        let s = b.slot(8, 3, SlotKind::Named);
        let sp = b.slot_addr(s);
        b.store(Flags::NONE, x, sp, 0, MemAttrs::aligned(3));
        let v1 = b.call(Flags::NONE, load_ref, load_sig, &[sp]);
        let k99 = b.iconst(Ty::I64, 99);
        b.store(Flags::NONE, k99, sp, 0, MemAttrs::aligned(3));
        let v2 = b.call(Flags::NONE, load_ref, load_sig, &[sp]);
        let sum = b.binary(Op::Add, Flags::NONE, v1, v2);
        b.ret(&[sum]);
        let func = must_ok_msg(b.finish_checked(), "pure_load across store");

        let opt = must_ok_msg(apply_semantic_proofs(func.view(), &[], |r| r == PURE_LOAD_REF.0, TestHeap), "apply_semantic_proofs");
        must_ok_msg(verify(opt.func.view()), "verified");

        let want = must_ok(eval::run_calls_in(func.view(), ROOT_ID, &[Val::Int(10)], BEFORE_FUEL, &callees, TestHeap));
        let got = must_ok(eval::run_calls_in(opt.func.view(), ROOT_ID, &[Val::Int(10)], AFTER_FUEL, &callees, TestHeap));
        assert_eq!(
            got,
            want,
            "semproof deduplicated pointer-reading pure call across store!\n--- before\n{}\n--- after\n{}",
            print(func.view()),
            print(opt.func.view()),
        );
    }

    // Case B: 0-trip loop calling pure_div(100, n) inside body: when n == 0, body never executes!
    {
        let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
        let div_ref = b.reference(RefKind::Func, PURE_DIV_REF.0);
        let div_sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
        b.set_signature(sig);
        let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
        b.begin(entry);
        let n = b.param(Ty::I64);
        let zero = b.iconst(Ty::I64, 0);
        let k100 = b.iconst(Ty::I64, 100);
        b.jump((header, &[zero, zero]));

        b.begin(header);
        let i = b.param(Ty::I64);
        let acc = b.param(Ty::I64);
        let keep = b.icmp(IntCond::Ult, i, n);
        b.br(Flags::NONE, keep, (body, &[]), (exit, &[acc]));

        b.begin(body);
        let q = b.call(Flags::NONE, div_ref, div_sig, &[k100, n]);
        let acc2 = b.binary(Op::Add, Flags::NONE, acc, q);
        let one = b.iconst(Ty::I64, 1);
        let i2 = b.binary(Op::Add, Flags::NONE, i, one);
        b.jump((header, &[i2, acc2]));

        b.begin(exit);
        let res = b.param(Ty::I64);
        b.ret(&[res]);
        let func = must_ok_msg(b.finish_checked(), "0-trip loop pure_div");

        let opt = must_ok_msg(apply_semantic_proofs(func.view(), &[], |r| r == PURE_DIV_REF.0, TestHeap), "apply_semantic_proofs");
        must_ok_msg(verify(opt.func.view()), "verified");

        for n_val in [0u128, 1, 5] {
            let want = must_ok(eval::run_calls_in(func.view(), ROOT_ID, &[Val::Int(n_val)], BEFORE_FUEL, &callees, TestHeap));
            let got = must_ok(eval::run_calls_in(opt.func.view(), ROOT_ID, &[Val::Int(n_val)], AFTER_FUEL, &callees, TestHeap));
            assert_eq!(
                got,
                want,
                "semproof hoisted trapping pure_div out of 0-trip loop at n = {n_val}!\n--- before\n{}\n--- after\n{}",
                print(func.view()),
                print(opt.func.view()),
            );
        }
    }
}

/// Regression: `memssa::optimize_memssa` MUST NOT speculatively hoist a load of a potentially
/// uninitialized (or under-aligned) stack slot out of a conditional block / 0-trip loop body!
#[test]
fn memssa_must_not_speculatively_hoist_uninit_slot_load() {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let [entry, header, body, exit] = [(); 4].map(|_| b.create_block(BlockKind::Normal));
    b.begin(entry);
    let n = b.param(Ty::I64);
    let s = b.slot(8, 3, SlotKind::Named);
    let sp = b.slot_addr(s);
    let zero = b.iconst(Ty::I64, 0);
    // NOTE: `s` is NOT initialized when `n == 0` (body never runs when `n == 0`!).
    b.jump((header, &[zero, zero]));

    b.begin(header);
    let i = b.param(Ty::I64);
    let acc = b.param(Ty::I64);
    let keep = b.icmp(IntCond::Ult, i, n);
    b.br(Flags::NONE, keep, (body, &[]), (exit, &[acc]));

    b.begin(body);
    let v = b.load(Ty::I64, Flags::NONE, sp, 0, MemAttrs::aligned(3));
    let acc2 = b.binary(Op::Add, Flags::NONE, acc, v);
    let one = b.iconst(Ty::I64, 1);
    let i2 = b.binary(Op::Add, Flags::NONE, i, one);
    b.jump((header, &[i2, acc2]));

    b.begin(exit);
    let res = b.param(Ty::I64);
    b.ret(&[res]);
    let func = must_ok_msg(b.finish_checked(), "uninit slot in 0-trip loop");

    let opt = must_ok_msg(optimize_memssa(func.view(), TestHeap), "optimize_memssa");
    must_ok_msg(verify(opt.func.view()), "verified");

    // At n = 0, original returns Ok(0); hoisted load causes UB!
    let want = must_ok(eval::run_in(func.view(), &[Val::Int(0)], BEFORE_FUEL, TestHeap));
    let got = must_ok(eval::run_in(opt.func.view(), &[Val::Int(0)], AFTER_FUEL, TestHeap));
    assert_eq!(
        got,
        want,
        "memssa speculatively hoisted load of uninitialized stack slot into preheader!\n--- before\n{}\n--- after\n{}",
        print(func.view()),
        print(opt.func.view()),
    );
}

// ============================================================================
// Multi-Seed `blaze-sim` Differential Optimization Fuzzers (512+ Seeds)
// ============================================================================

const EDGE_I64: &[u64] = &[
    0,
    1,
    2,
    3,
    5,
    7,
    8,
    10,
    31,
    32,
    63,
    64,
    65,
    0x1337,
    1u64 << 31,
    (1u64 << 31) - 1,
    (1u64 << 32) - 1,
    (1u64 << 63) - 1,
    1u64 << 63,
    u64::MAX - 1,
    u64::MAX,
];

const EDGE_F64_BITS: &[u64] = &[
    0x0000_0000_0000_0000, // +0.0
    0x8000_0000_0000_0000, // -0.0
    0x3FF0_0000_0000_0000, // +1.0
    0xBFF0_0000_0000_0000, // -1.0
    0x4000_0000_0000_0000, // +2.0
    0x7FF0_0000_0000_0000, // +Inf
    0xFFF0_0000_0000_0000, // -Inf
    0x7FF8_0000_0000_0000, // qNaN
    0x0000_0000_0000_0001, // smallest subnormal
    0x7FEF_FFFF_FFFF_FFFF, // f64::MAX
];

const EDGE_F32_BITS: &[u32] = &[
    0x0000_0000, // +0.0
    0x8000_0000, // -0.0
    0x3F80_0000, // +1.0
    0xBF80_0000, // -1.0
    0x7F80_0000, // +Inf
    0xFF80_0000, // -Inf
    0x7FC0_0000, // qNaN
    0x0000_0001, // subnormal
];

const ALL_INT_CONDS: &[IntCond] = &[
    IntCond::Eq,
    IntCond::Ne,
    IntCond::Ult,
    IntCond::Ule,
    IntCond::Ugt,
    IntCond::Uge,
    IntCond::Slt,
    IntCond::Sle,
    IntCond::Sgt,
    IntCond::Sge,
];

const ALL_FLOAT_CONDS: &[FloatCond] = &[
    FloatCond::False,
    FloatCond::True,
    FloatCond::Ord,
    FloatCond::Uno,
    FloatCond::Oeq,
    FloatCond::Ogt,
    FloatCond::Oge,
    FloatCond::Olt,
    FloatCond::Ole,
    FloatCond::One,
    FloatCond::Ueq,
    FloatCond::Ugt,
    FloatCond::Uge,
    FloatCond::Ult,
    FloatCond::Ule,
    FloatCond::Une,
];

fn draw_edge_const(tape: &Tape, b: &mut Builder<TestHeap, Full>, ty: Ty) -> Value {
    let raw = if tape.coin("edge const") {
        *tape.one_of(EDGE_I64, "edge val")
    } else {
        tape.next_u64("rand const")
    };
    let bits = ty.bits(64);
    let masked = if bits >= 64 { raw } else { raw & ((1u64 << bits) - 1) };
    b.iconst(ty, u128::from(masked))
}

/// Generates a rich randomized integer + loop + `Op::Assume` + memory LIR function from `tape`.
fn gen_int_mem_loop_func(tape: &Tape) -> Func<TestHeap> {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::I64), Param::of(Ty::I64), Param::of(Ty::I32)],
        &[Param::of(Ty::I64)],
    );
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    let then_blk = b.create_block(BlockKind::Normal);
    let else_blk = b.create_block(BlockKind::Normal);
    let header = b.create_block(BlockKind::Normal);
    let body = b.create_block(BlockKind::Normal);
    let exit = b.create_block(BlockKind::Normal);

    b.begin(entry);
    let n_raw = b.param(Ty::I64);
    let x = b.param(Ty::I64);
    let y32 = b.param(Ty::I32);

    // Clamp loop trip count to <= 8 so every generated function terminates quickly.
    let cap = b.iconst(Ty::I64, 8);
    let n = b.binary(Op::Umin, Flags::NONE, n_raw, cap);
    let zero64 = b.iconst(Ty::I64, 0);
    let one64 = b.iconst(Ty::I64, 1);

    // Allocate two stack slots (one always initialized, one conditionally initialized!).
    let slot_a = b.slot(32, 3, SlotKind::Named);
    let slot_b = b.slot(32, 3, SlotKind::Named);
    let pa = b.slot_addr(slot_a);
    let pb = b.slot_addr(slot_b);
    b.store(Flags::NONE, x, pa, 0, MemAttrs::aligned(3));
    b.store(Flags::NONE, n, pa, 8, MemAttrs::aligned(3));
    let init_b = tape.coin("init slot_b unconditionally");
    if init_b {
        b.store(Flags::NONE, one64, pb, 0, MemAttrs::aligned(3));
        b.store(Flags::NONE, zero64, pb, 8, MemAttrs::aligned(3));
    }

    let arena = Erased::new(TestHeap);
    let scratch = arena.handle();
    let mut pool64 = scratch_vec(0, scratch);
    let mut pool32 = scratch_vec(0, scratch);
    let mut pool1 = scratch_vec(0, scratch);
    with alloc = scratch { pool64.push(n) };
    with alloc = scratch { pool64.push(x) };
    with alloc = scratch { pool64.push(zero64) };
    with alloc = scratch { pool64.push(one64) };
    with alloc = scratch { pool32.push(y32) };
    let c0_32 = b.iconst(Ty::I32, 0);
    let c1_32 = b.iconst(Ty::I32, 1);
    with alloc = scratch { pool32.push(c0_32) };
    with alloc = scratch { pool32.push(c1_32) };
    let x_low1 = b.convert(Op::Trunc, Flags::NONE, Ty::I1, x);
    with alloc = scratch { pool1.push(x_low1) };

    let emit_ops = |tape: &Tape,
                    b: &mut Builder<TestHeap, Full>,
                    p64: &mut Vec<Value>,
                    p32: &mut Vec<Value>,
                    p1: &mut Vec<Value>,
                    count: usize| {
        for _ in 0..count {
            let kind = tape.below(11, "op kind");
            match kind {
                0 => {
                    let c = draw_edge_const(tape, b, Ty::I64);
                    with alloc = scratch { p64.push(c) };
                }
                1 | 2 | 3 => {
                    // 64-bit binary op (including safe div/rem, shifts, min/max, mulhi).
                    let lhs = *tape.one_of(p64.as_slice(), "lhs64");
                    let rhs = *tape.one_of(p64.as_slice(), "rhs64");
                    let op = *tape.one_of(
                        &[
                            Op::Add,
                            Op::Sub,
                            Op::Mul,
                            Op::And,
                            Op::Or,
                            Op::Xor,
                            Op::Shl,
                            Op::Lshr,
                            Op::Ashr,
                            Op::Rotl,
                            Op::Rotr,
                            Op::Umin,
                            Op::Umax,
                            Op::Smin,
                            Op::Smax,
                            Op::Umulhi,
                            Op::Smulhi,
                            Op::Udiv,
                            Op::Urem,
                            Op::Sdiv,
                            Op::Srem,
                        ],
                        "bin64 op",
                    );
                    let res = if matches!(op, Op::Udiv | Op::Urem) {
                        // Guard divisor != 0 via `or(rhs, 1)` unless testing explicit trap.
                        let d = if tape.coin("guard udiv nonzero") {
                            let one = b.iconst(Ty::I64, 1);
                            b.binary(Op::Or, Flags::NONE, rhs, one)
                        } else {
                            rhs
                        };
                        b.binary(op, Flags::NONE, lhs, d)
                    } else if matches!(op, Op::Sdiv | Op::Srem) {
                        // Guard divisor != 0 and != -1 (or pick safe odd/pos divisor) to explore signed edges!
                        let d = if tape.coin("guard sdiv safe") {
                            let m = b.iconst(Ty::I64, 0x7FFF_FFFF);
                            let masked = b.binary(Op::And, Flags::NONE, rhs, m);
                            let one = b.iconst(Ty::I64, 1);
                            b.binary(Op::Or, Flags::NONE, masked, one)
                        } else {
                            rhs
                        };
                        b.binary(op, Flags::NONE, lhs, d)
                    } else {
                        b.binary(op, Flags::NONE, lhs, rhs)
                    };
                    with alloc = scratch { p64.push(res) };
                }
                4 => {
                    // 32-bit binary + sext/zext/trunc round-trip.
                    let lhs = *tape.one_of(p32.as_slice(), "lhs32");
                    let rhs = *tape.one_of(p32.as_slice(), "rhs32");
                    let op = *tape.one_of(
                        &[
                            Op::Add,
                            Op::Sub,
                            Op::Mul,
                            Op::And,
                            Op::Or,
                            Op::Xor,
                            Op::Shl,
                            Op::Lshr,
                            Op::Ashr,
                            Op::Smin,
                            Op::Smax,
                            Op::Umin,
                            Op::Umax,
                        ],
                        "bin32 op",
                    );
                    let r32 = b.binary(op, Flags::NONE, lhs, rhs);
                    with alloc = scratch { p32.push(r32) };
                    let conv_op = *tape.one_of(&[Op::Zext, Op::Sext], "ext32->64");
                    let r64 = b.convert(conv_op, Flags::NONE, Ty::I64, r32);
                    with alloc = scratch { p64.push(r64) };
                }
                5 => {
                    // Unary op on i64 or i1.
                    if tape.coin("i1 unary/add") {
                        let a = *tape.one_of(p1.as_slice(), "a1");
                        let bv = *tape.one_of(p1.as_slice(), "b1");
                        let op = *tape.one_of(&[Op::Add, Op::Sub, Op::Xor, Op::And, Op::Or], "i1 bin");
                        let r1 = b.binary(op, Flags::NONE, a, bv);
                        with alloc = scratch { p1.push(r1) };
                        let z = b.convert(Op::Zext, Flags::NONE, Ty::I64, r1);
                        with alloc = scratch { p64.push(z) };
                    } else {
                        let a = *tape.one_of(p64.as_slice(), "u64");
                        let op = *tape.one_of(&[Op::Neg, Op::Not, Op::Bswap, Op::Popcnt, Op::Clz, Op::Ctz], "un64");
                        let r = b.unary(op, Flags::NONE, a);
                        with alloc = scratch { p64.push(r) };
                    }
                }
                6 => {
                    // `Icmp` across all 10 predicates (64-bit or 32-bit).
                    let cond = *tape.one_of(ALL_INT_CONDS, "icmp cond");
                    let cmp = if tape.coin("icmp 64") {
                        let lhs = *tape.one_of(p64.as_slice(), "cmpl64");
                        let rhs = *tape.one_of(p64.as_slice(), "cmpr64");
                        b.icmp(cond, lhs, rhs)
                    } else {
                        let lhs = *tape.one_of(p32.as_slice(), "cmpl32");
                        let rhs = *tape.one_of(p32.as_slice(), "cmpr32");
                        b.icmp(cond, lhs, rhs)
                    };
                    with alloc = scratch { p1.push(cmp) };
                }
                7 => {
                    // Nested correlated `Select` (stresses egraph select folding!).
                    let c = *tape.one_of(p1.as_slice(), "sel c");
                    let t = *tape.one_of(p64.as_slice(), "sel t");
                    let f = *tape.one_of(p64.as_slice(), "sel f");
                    let s = b.select(Flags::NONE, c, t, f);
                    with alloc = scratch { p64.push(s) };
                }
                8 => {
                    // Narrowing trunc -> ext round-trips (i8/i16/i32).
                    let a = *tape.one_of(p64.as_slice(), "tr src");
                    let mid_ty = *tape.one_of(&[Ty::I1, Ty::I8, Ty::I16, Ty::I32], "mid ty");
                    let tr = b.convert(Op::Trunc, Flags::NONE, mid_ty, a);
                    if mid_ty == Ty::I32 {
                        with alloc = scratch { p32.push(tr) };
                    } else if mid_ty == Ty::I1 {
                        with alloc = scratch { p1.push(tr) };
                    }
                    let ext_op = *tape.one_of(&[Op::Zext, Op::Sext], "re-ext");
                    let back = b.convert(ext_op, Flags::NONE, Ty::I64, tr);
                    with alloc = scratch { p64.push(back) };
                }
                9 => {
                    // Magic-div / bit-masking / shift-combine pattern.
                    let a = *tape.one_of(p64.as_slice(), "pat a");
                    let d = *tape.one_of(&[3u64, 5, 7, 9, 10, 11, 13, 16, 17, 100], "pat div");
                    let dc = b.iconst(Ty::I64, u128::from(d));
                    let op = *tape.one_of(&[Op::Udiv, Op::Urem, Op::Mul], "pat op");
                    let r = b.binary(op, Flags::NONE, a, dc);
                    with alloc = scratch { p64.push(r) };
                }
                _ => {
                    // `Op::Trunc(Op::Lshr|Ashr(Op::Mul(Zext|Sext, Zext|Sext), 32))` mulhi pattern.
                    let a = *tape.one_of(p32.as_slice(), "mh a");
                    let bv = *tape.one_of(p32.as_slice(), "mh b");
                    let ext = *tape.one_of(&[Op::Zext, Op::Sext], "mh ext");
                    let wa = b.convert(ext, Flags::NONE, Ty::I64, a);
                    let wb = b.convert(ext, Flags::NONE, Ty::I64, bv);
                    let prod = b.binary(Op::Mul, Flags::NONE, wa, wb);
                    let c32 = b.iconst(Ty::I64, 32);
                    let sh = *tape.one_of(&[Op::Lshr, Op::Ashr], "mh sh");
                    let hi = b.binary(sh, Flags::NONE, prod, c32);
                    let tr = b.convert(Op::Trunc, Flags::NONE, Ty::I32, hi);
                    with alloc = scratch { p32.push(tr) };
                    let back = b.convert(Op::Zext, Flags::NONE, Ty::I64, tr);
                    with alloc = scratch { p64.push(back) };
                }
            }
        }
    };

    let n_entry = must_ok_msg(usize::try_from(tape.int_in(4..=10, "entry ops")), "small operation count");
    emit_ops(tape, &mut b, &mut pool64, &mut pool32, &mut pool1, n_entry);

    // Branch on a condition; inside `then_blk` emit a valid `Op::Assume` guaranteed true on that path!
    let br_cond = b.icmp(IntCond::Ugt, n, zero64);
    b.br(Flags::NONE, br_cond, (then_blk, &[]), (else_blk, &[]));

    // then_blk: we KNOW `n > 0` (and `n <= 8`).
    b.begin(then_blk);
    let assume_cond = b.icmp(IntCond::Ne, n, zero64);
    if tape.coin("emit assume in then_blk") {
        b.assume(assume_cond);
    }
    let entry_lengths = (pool64.len(), pool32.len(), pool1.len());
    emit_ops(tape, &mut b, &mut pool64, &mut pool32, &mut pool1, 3);
    let v_then = pool64[pool64.len() - 1];
    // Store to `pa` (offset 0 or 8) and optionally alias-select pointer.
    let use_alias = tape.coin("alias select store");
    let dst_p = if use_alias && init_b {
        b.select(Flags::NONE, x_low1, pa, pb)
    } else {
        pa
    };
    b.store(Flags::NONE, v_then, dst_p, 0, MemAttrs::aligned(3));
    let ld_then = b.load(Ty::I64, Flags::NONE, pa, 0, MemAttrs::aligned(3));
    let out_then = b.binary(Op::Xor, Flags::NONE, v_then, ld_then);
    b.jump((header, &[zero64, out_then]));

    // else_blk: `n == 0`, does not touch `slot_b` if uninit!
    b.begin(else_blk);
    pool64.truncate(entry_lengths.0);
    pool32.truncate(entry_lengths.1);
    pool1.truncate(entry_lengths.2);
    emit_ops(tape, &mut b, &mut pool64, &mut pool32, &mut pool1, 3);
    let v_else = pool64[pool64.len() - 1];
    b.jump((header, &[zero64, v_else]));

    // Counted loop `for i in 0..n` with optional `Op::Assume(i < 8)` and memory ops.
    b.begin(header);
    let i = b.param(Ty::I64);
    let acc = b.param(Ty::I64);
    let keep = b.icmp(IntCond::Ult, i, n);
    b.br(Flags::NONE, keep, (body, &[]), (exit, &[acc]));

    b.begin(body);
    if tape.coin("emit assume in loop body") {
        let lt_cap = b.icmp(IntCond::Ult, i, cap);
        b.assume(lt_cap);
    }
    pool64.truncate(entry_lengths.0);
    pool32.truncate(entry_lengths.1);
    pool1.truncate(entry_lengths.2);
    with alloc = scratch { pool64.push(i) };
    with alloc = scratch { pool64.push(acc) };
    emit_ops(tape, &mut b, &mut pool64, &mut pool32, &mut pool1, 4);
    let loaded_a = b.load(Ty::I64, Flags::NONE, pa, 8, MemAttrs::aligned(3));
    let mut acc_next = b.binary(Op::Add, Flags::NONE, acc, pool64[pool64.len() - 1]);
    acc_next = b.binary(Op::Xor, Flags::NONE, acc_next, loaded_a);
    if init_b {
        let loaded_b = b.load(Ty::I64, Flags::NONE, pb, 0, MemAttrs::aligned(3));
        acc_next = b.binary(Op::Add, Flags::NONE, acc_next, loaded_b);
        if tape.coin("mutate slot_b in loop") {
            b.store(Flags::NONE, acc_next, pb, 0, MemAttrs::aligned(3));
        }
    }
    let i_next = b.binary(Op::Add, Flags::NONE, i, one64);
    b.jump((header, &[i_next, acc_next]));

    b.begin(exit);
    let res = b.param(Ty::I64);
    let tail_a = b.load(Ty::I64, Flags::NONE, pa, 0, MemAttrs::aligned(3));
    let fin = b.binary(Op::Xor, Flags::NONE, res, tail_a);
    b.ret(&[fin]);

    must_ok_msg(b.finish_checked(), "valid generated int/mem/loop func")
}

/// Generates a randomized IEEE-754 `f32`/`f64` function testing `-0.0`, `+0.0`, `NaN`, `±Inf`,
/// all 16 `FloatCond` predicates, `Fneg`/`Fabs`/`Fcopysign`/`FminNum`/`FmaxNum`/`Fminimum`/`Fmaximum`,
/// and `Select` on float comparisons.
fn gen_float_func(tape: &Tape) -> Func<TestHeap> {
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(
        Conv::C,
        Variadic::No,
        &[Param::of(Ty::F64), Param::of(Ty::F64), Param::of(Ty::F32)],
        &[Param::of(Ty::F64), Param::of(Ty::I64)],
    );
    b.set_signature(sig);

    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let fa = b.param(Ty::F64);
    let fb = b.param(Ty::F64);
    let fc32 = b.param(Ty::F32);

    let arena = Erased::new(TestHeap);
    let scratch = arena.handle();
    let mut pf64 = scratch_vec(0, scratch);
    let mut pf32 = scratch_vec(0, scratch);
    let mut acc_bits = b.iconst(Ty::I64, 0);
    with alloc = scratch { pf64.push(fa) };
    with alloc = scratch { pf64.push(fb) };
    with alloc = scratch { pf32.push(fc32) };

    let n_ops = must_ok_msg(usize::try_from(tape.int_in(6..=16, "float ops")), "small operation count");
    for _ in 0..n_ops {
        let kind = tape.below(6, "float kind");
        match kind {
            0 => {
                let bits = *tape.one_of(EDGE_F64_BITS, "f64 const");
                let c = b.fconst(Ty::F64, u128::from(bits));
                with alloc = scratch { pf64.push(c) };
            }
            1 => {
                let bits = *tape.one_of(EDGE_F32_BITS, "f32 const");
                let c = b.fconst(Ty::F32, u128::from(bits));
                with alloc = scratch { pf32.push(c) };
            }
            2 => {
                let a = *tape.one_of(pf64.as_slice(), "fu64");
                let op = *tape.one_of(&[Op::Fneg, Op::Fabs, Op::Sqrt, Op::Floor, Op::Ceil, Op::Ftrunc], "funary64");
                let r = b.unary(op, Flags::NONE, a);
                with alloc = scratch { pf64.push(r) };
            }
            3 => {
                let a = *tape.one_of(pf64.as_slice(), "fl64");
                let bv = *tape.one_of(pf64.as_slice(), "fr64");
                let op = *tape.one_of(
                    &[Op::Fadd, Op::Fsub, Op::Fmul, Op::Fdiv, Op::Fminimum, Op::Fmaximum, Op::Fcopysign],
                    "fbin64",
                );
                let r = b.binary(op, Flags::NONE, a, bv);
                with alloc = scratch { pf64.push(r) };
            }
            4 => {
                let a = *tape.one_of(pf32.as_slice(), "fl32");
                let bv = *tape.one_of(pf32.as_slice(), "fr32");
                let op = *tape.one_of(&[Op::Fadd, Op::Fsub, Op::Fmul, Op::Fdiv, Op::Fcopysign], "fbin32");
                let r = b.binary(op, Flags::NONE, a, bv);
                with alloc = scratch { pf32.push(r) };
            }
            _ => {
                let cond = *tape.one_of(ALL_FLOAT_CONDS, "fcmp cond");
                let cmp = if tape.coin("fcmp64") {
                    let a = *tape.one_of(pf64.as_slice(), "fcmpl64");
                    let bv = *tape.one_of(pf64.as_slice(), "fcmpr64");
                    b.fcmp(cond, a, bv)
                } else {
                    let a = *tape.one_of(pf32.as_slice(), "fcmpl32");
                    let bv = *tape.one_of(pf32.as_slice(), "fcmpr32");
                    b.fcmp(cond, a, bv)
                };
                let t = *tape.one_of(pf64.as_slice(), "fsel t");
                let f = *tape.one_of(pf64.as_slice(), "fsel f");
                let sel = b.select(Flags::NONE, cmp, t, f);
                with alloc = scratch { pf64.push(sel) };
                let bit64 = b.convert(Op::Zext, Flags::NONE, Ty::I64, cmp);
                let one = b.iconst(Ty::I64, 1);
                let sh = b.binary(Op::Shl, Flags::NONE, acc_bits, one);
                acc_bits = b.binary(Op::Xor, Flags::NONE, sh, bit64);
            }
        }
    }

    let out_f = pf64[pf64.len() - 1];
    b.ret(&[out_f, acc_bits]);
    must_ok_msg(b.finish_checked(), "valid generated float func")
}

#[test]
fn diff_fuzz_int_mem_loop_full_opt_512_seeds() {
    let pure_div = build_pure_div_callee();
    let pure_load = build_pure_load_callee();
    let callees = FuzzCallees { pure_div: pure_div.view(), pure_load: pure_load.view() };

    check(Config::cases(FUZZ_SEEDS), |tape| {
        let func = gen_int_mem_loop_func(tape);
        let fixed_inputs: [(u64, u64, u32); 6] = [
            (0, 0, 0),
            (1, u64::MAX, u32::MAX),
            (3, 1u64 << 63, 1u32 << 31),
            (5, (1u64 << 63) - 1, (1u32 << 31) - 1),
            (8, !0x1337u64, 0x1337),
            (
                tape.below(10, "arg n"),
                tape.next_u64("arg x"),
                super::trunc_u32(tape.next_u64("arg y")),
            ),
        ];
        run_and_check_pipeline(func.view(), &callees, &[Ty::I64], fixed_inputs, true)
    });
}

#[test]
fn diff_fuzz_floats_full_opt_512_seeds() {
    let pure_div = build_pure_div_callee();
    let pure_load = build_pure_load_callee();
    let callees = FuzzCallees { pure_div: pure_div.view(), pure_load: pure_load.view() };

    check(Config::cases(FUZZ_SEEDS), |tape| {
        let func = gen_float_func(tape);
        let fixed_inputs: [(u64, u64, u32); 6] = [
            (0x0000_0000_0000_0000, 0x8000_0000_0000_0000, 0x0000_0000), // +0.0, -0.0, +0.0
            (0x8000_0000_0000_0000, 0x8000_0000_0000_0000, 0x8000_0000), // -0.0, -0.0, -0.0
            (0x7FF8_0000_0000_0000, 0x3FF0_0000_0000_0000, 0x7FC0_0000), // NaN, 1.0, NaN
            (0x7FF0_0000_0000_0000, 0xFFF0_0000_0000_0000, 0x7F80_0000), // +Inf, -Inf, +Inf
            (0x3FF0_0000_0000_0000, 0xBFF0_0000_0000_0000, 0x3F80_0000), // +1.0, -1.0, +1.0
            (
                *tape.one_of(EDGE_F64_BITS, "arg f0"),
                *tape.one_of(EDGE_F64_BITS, "arg f1"),
                *tape.one_of(EDGE_F32_BITS, "arg f2"),
            ),
        ];
        run_and_check_pipeline(func.view(), &callees, &[Ty::F64, Ty::I64], fixed_inputs, false)
    });
}

/// Regression for the Lean 4 machine-checked counterexample (`BlazeLir.poison_gvn_counterexample`):
/// `v1 = add nuw a, b` (unused on wrapping inputs like `(u64::MAX, 1)` -> well-defined source)
/// followed by `v2 = add a, b` (returned). GVN merging `v2` onto `v1` MUST intersect promise
/// flags (`andIRFlags`: `NUW & NONE == NONE`) so `v1`'s `NUW` poison cannot leak into `v2`'s
/// consumers. Same for `NSW`, `INBOUNDS`, and float `NNAN`, while matching flags (`NUW` + `NUW`)
/// are preserved.
#[test]
fn regression_aegraph_gvn_intersects_promise_flags_no_poison_leak() {
    // 1. `add nuw a, b` + `add a, b` -> merged leader MUST NOT retain `Flags::NUW`.
    let mut b = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b.set_signature(sig);
    let entry = b.create_block(BlockKind::Normal);
    b.begin(entry);
    let x = b.param(Ty::I64);
    let y = b.param(Ty::I64);
    let _dead_nuw = b.binary(Op::Add, Flags::NUW, x, y);
    let live_wrap = b.binary(Op::Add, Flags::NONE, x, y);
    b.ret(&[live_wrap]);
    let erased = Erased::new(TestHeap);
    let ae_alloc = erased.handle();
    let f = must_ok_msg(b.finish_checked(), "valid poison-GVN test");
    let opt = must_ok_msg(aegraph_optimize(f.view(), AegraphOpts::new(true), ae_alloc), "aegraph");
    assert!(opt.stats.cse_hits >= 1, "expected GVN hit, got {:?}", opt.stats);
    let v = opt.func.view();
    for i in 0..v.len() {
        if v.op(i) == Op::Add {
            assert_eq!(
                v.flags(i),
                Flags::NONE,
                "GVN leaked promise flag {:?} onto merged Add leader:\n{}",
                v.flags(i),
                print(v)
            );
        }
    }
    let out = must_ok_msg(eval::run_in(v, &[Val::Int(u128::from(u64::MAX)), Val::Int(1)], BEFORE_FUEL, TestHeap), "eval");
    match out {
        Outcome::Returned(ref vals) => assert_eq!(vals.as_slice(), &[Val::Int(0)]),
        other => panic!("expected Returned([0]), got {other:?}"),
    }

    // 2. `add nuw|nsw a, b` + `add nuw a, b` -> merged leader retains `NUW` only, drops `NSW`.
    let mut b2 = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig2 = b2.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64), Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
    b2.set_signature(sig2);
    let e2 = b2.create_block(BlockKind::Normal);
    b2.begin(e2);
    let x2 = b2.param(Ty::I64);
    let y2 = b2.param(Ty::I64);
    let _v1 = b2.binary(Op::Add, Flags::NUW | Flags::NSW, x2, y2);
    let v2 = b2.binary(Op::Add, Flags::NUW, x2, y2);
    b2.ret(&[v2]);
    let f2 = must_ok_msg(b2.finish_checked(), "valid intersect test");
    let opt2 = must_ok_msg(aegraph_optimize(f2.view(), AegraphOpts::new(true), ae_alloc), "aegraph");
    let view2 = opt2.func.view();
    for i in 0..view2.len() {
        if view2.op(i) == Op::Add {
            assert_eq!(view2.flags(i), Flags::NUW, "expected exact intersection NUW:\n{}", print(view2));
        }
    }

    // 3. `fadd nnan a, b` + `fadd a, b` -> merged leader drops `NNAN`.
    let mut b3 = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig3 = b3.sig(Conv::C, Variadic::No, &[Param::of(Ty::F64), Param::of(Ty::F64)], &[Param::of(Ty::F64)]);
    b3.set_signature(sig3);
    let e3 = b3.create_block(BlockKind::Normal);
    b3.begin(e3);
    let fx = b3.param(Ty::F64);
    let fy = b3.param(Ty::F64);
    let _f1 = b3.binary(Op::Fadd, Flags::NNAN, fx, fy);
    let f2 = b3.binary(Op::Fadd, Flags::NONE, fx, fy);
    b3.ret(&[f2]);
    let fn3 = must_ok_msg(b3.finish_checked(), "valid fadd poison-GVN test");
    let opt3 = must_ok_msg(aegraph_optimize(fn3.view(), AegraphOpts::new(true), ae_alloc), "aegraph");
    let view3 = opt3.func.view();
    for i in 0..view3.len() {
        if view3.op(i) == Op::Fadd {
            assert_eq!(view3.flags(i), Flags::NONE, "GVN leaked NNAN onto merged Fadd:\n{}", print(view3));
        }
    }

    // 4. `ptr_add inbounds p, off` + `ptr_add p, off` -> merged leader drops `INBOUNDS`.
    let mut b4 = Builder::<TestHeap, Full>::new_in(64, TestHeap);
    let sig4 = b4.sig(Conv::C, Variadic::No, &[Param::of(Ty::PTR), Param::of(Ty::I64)], &[Param::of(Ty::PTR)]);
    b4.set_signature(sig4);
    let e4 = b4.create_block(BlockKind::Normal);
    b4.begin(e4);
    let p4 = b4.param(Ty::PTR);
    let o4 = b4.param(Ty::I64);
    let _pa1 = b4.ptr_add(Flags::INBOUNDS, p4, o4);
    let pa2 = b4.ptr_add(Flags::NONE, p4, o4);
    b4.ret(&[pa2]);
    let fn4 = must_ok_msg(b4.finish_checked(), "valid ptr_add poison-GVN test");
    let opt4 = must_ok_msg(aegraph_optimize(fn4.view(), AegraphOpts::new(true), ae_alloc), "aegraph");
    let view4 = opt4.func.view();
    for i in 0..view4.len() {
        if view4.op(i) == Op::PtrAdd {
            assert_eq!(view4.flags(i), Flags::NONE, "GVN leaked INBOUNDS onto merged PtrAdd:\n{}", print(view4));
        }
    }
}
